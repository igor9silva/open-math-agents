"""Reproduce the certificate examples or stream all canonical roots without storing the full forest."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def replay(package, project, lean, env, mode):
    with tempfile.TemporaryDirectory(prefix='cyclic101-classification-') as tmp:
        build=Path(tmp);producer=build/'produce';enumerator=build/'necklaces'
        for src,dest in [('producer.cpp',producer),('necklaces.cpp',enumerator)]:
            subprocess.run(['c++','-O3','-std=c++17',package/src,'-o',dest],check=True)
        catalogue=build/'roots';pages=build/'pages'
        with catalogue.open('w') as file:
            subprocess.run([enumerator,'list'],stdout=file,check=True)
        subprocess.run([sys.executable,package/'pack_starting_words.py',catalogue,pages],check=True)
        subprocess.run([lean,'-j','1','--run',package/'CheckStartingWords101.lean',pages],cwd=project,env=env,check=True)
        checker=[lean,'-j','1','--run',package/'CheckClassified101.lean']
        if mode=='all':
            stream=build/'forest';os.mkfifo(stream)
            reader=subprocess.Popen(checker+['--all',stream],cwd=project,env=env)
            try:
                with subprocess.Popen([producer,'31','18','9',catalogue,stream,'packed-classification']) as gen:
                    while gen.poll() is None:
                        try:code=reader.wait(timeout=1)
                        except subprocess.TimeoutExpired:continue
                        if code!=0:
                            gen.terminate();raise RuntimeError(f'Lean reader exited with {code}')
                    if gen.returncode:raise RuntimeError(f'producer exited with {gen.returncode}')
                if reader.wait():raise RuntimeError('full coverage failed')
            finally:
                if reader.poll() is None:reader.terminate();reader.wait()
            return
        first=build/'examples'; trees=build/'examples.bin'; bad=build/'bad.bin'
        first.write_text('13 3758931\n13 1702345\n9 447249\n')
        subprocess.run([producer,'31','18','9',first,trees,'packed-classification'],check=True)
        data=trees.read_bytes()
        if sha256(data).hexdigest()!='9eae0b9e872efc0ef857bcdea319a475f495e8b8990b066c5b167c7675fafcd7':
            raise ValueError('reproduced forest differs from reference')
        subprocess.run(checker+['--part',trees],cwd=project,env=env,check=True)
        corrupt=bytearray(data); leaves=int.from_bytes(corrupt[8:12],'little')
        index=corrupt.index(254,20,20+2*leaves-1);corrupt[index]=255;bad.write_bytes(corrupt)
        for args,expected in [(['--part',bad],'invalid search certificate'),(['--all',trees],'missing required canonical roots')]:
            test=subprocess.run(checker+args,cwd=project,env=env,capture_output=True,text=True)
            if test.returncode==0 or expected not in test.stdout+test.stderr:
                raise RuntimeError(f'negative control failed, expected {expected}')
        print('Three real roots passed. The missing exception and incomplete full catalogue were rejected.')
