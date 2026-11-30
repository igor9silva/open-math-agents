"""Run the same binary proof-backed Lean checker on regenerated square certificates."""
from pathlib import Path
import struct
import subprocess
import sys


def split_records(source, paths):
    from contextlib import ExitStack
    with ExitStack() as files:
        streams = [files.enter_context(p.open("wb")) for p in paths]
        with source.open("rb") as records:
            index = 0
            while header := records.read(20):
                if len(header) != 20:
                    raise ValueError("truncated header")
                magic, word, n, scope, colors = struct.unpack("<5I",header)
                if magic != 0x31435041 or n == 0 or n>250000 or scope>2 or colors>6:
                    raise ValueError("invalid packed dimensions")
                size = 2*n-1+16*n*(colors+(2 if scope==0 else 1))
                data = records.read(size)
                if len(data) != size:
                    raise ValueError("truncated packed record")
                streams[index%len(streams)].write(header+data)
                index += 1


def run_search(root, build, project, lean, env, study, lanes):
    output = build/"certificates"
    subprocess.run([sys.executable,root/"reproduce.py",study,"--keep",output], check=True)
    paths = [output/f"lane-{i}.bin" for i in range(lanes)]
    split_records(output/f"study-{study}.bin",paths)
    subprocess.run([lean,"-j","1","--run",root/"CheckDenseSquares.lean",study,*paths],
                   cwd=project,env=env,check=True)
