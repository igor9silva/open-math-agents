"""Replay the three empty-quartic catalogues through a bounded streaming pipeline.

Run inside the Lean environment with LivroDeCoberturaQuartica101 built.
The working directory is temporary. Do not retain the full binary forest.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import sleep

HERE = Path(__file__).resolve().parent
CATALOGUE = '6833839185380c81166c2136d36e3f643b5f923ebaa8480720f15d5f31d02011'


def run_stream(checker, producer, words, folder):
    pipes = [folder / f'anchor-{j}.pipe' for j in range(3)]
    for pipe in pipes:
        os.mkfifo(pipe)
    children = []
    try:
        reader = subprocess.Popen([*checker, '--all', *pipes])
        children.append(reader)
        writers = []
        for j, pipe in enumerate(pipes):
            worker = subprocess.Popen([producer, str(j), '0', '1', words, pipe])
            writers.append(worker)
            children.append(worker)
        while True:
            for writer in writers:
                status = writer.poll()
                if status is not None and status != 0:
                    raise RuntimeError(f'certificate producer exited with {status}')
            status = reader.poll()
            if status is not None:
                if status:
                    raise RuntimeError(f'Lean certificate reader exited with {status}')
                for writer in writers:
                    if writer.wait(timeout=30):
                        raise RuntimeError('certificate producer returned a failure')
                return
            sleep(1)
    finally:
        for process in children:
            if process.poll() is None:
                process.terminate()
        for process in children:
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core-dir', type=Path, default=HERE)
    parser.add_argument('--words', type=Path, help='optional existing output of necklaces list')
    parser.add_argument('--lean', default='lean')
    options = parser.parse_args()
    core = options.core_dir.resolve()
    lean = shutil.which(options.lean)
    if not lean:
        parser.error('Lean is missing from PATH')
    with TemporaryDirectory(prefix='quartic101-stream-') as name:
        folder = Path(name)
        producer = folder / 'make-certificates'
        subprocess.run(['c++', '-O3', '-std=c++17', '-I', core,
                        HERE / 'produce_empty_forest.cpp', '-o', producer], check=True)
        words = options.words
        if words is None:
            executable = folder / 'necklaces'
            subprocess.run(['c++', '-O3', '-std=c++17', core / 'necklaces.cpp', '-o', executable], check=True)
            words = folder / 'all-words.txt'
            with words.open('w') as stream:
                subprocess.run([executable, 'list'], stdout=stream, check=True)
        lines = [line for line in words.read_bytes().splitlines(keepends=True)
                 if int(line.split()[0]) >= 10]
        if len(lines) != 97741 or sha256(b''.join(lines)).hexdigest() != CATALOGUE:
            raise ValueError('incomplete or different starting catalogue')
        run_stream([lean, '-j', '1', '--run', HERE / 'CheckEmptyQuartic101.lean'],
                   producer, words.resolve(), folder)


if __name__ == '__main__':
    main()

