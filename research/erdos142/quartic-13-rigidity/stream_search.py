"""Generate the finite search from the field geometry and check its binary records in Lean."""
from collections import Counter
from pathlib import Path
from struct import unpack
import json
import os
import re
import subprocess
import time


def words_from_geometry(root, build):
    compiler=os.environ.get("CXX","c++")
    for name in ("necklaces","producer"):
        subprocess.run([compiler,"-O3","-std=c++17",root/(name+".cpp"),"-o",build/name],check=True)
    rows = subprocess.check_output([build/"necklaces","--list"],text=True)
    words = [(int(k),int(w)) for k,w in (row.split() for row in rows.splitlines()) if int(k)>=10]
    if Counter(k for k,w in words)!={10:47907,11:33134,12:13644,13:2818,14:232,15:6} or len({w for _,w in words})!=97741:
        raise RuntimeError("starting word catalogue mismatch")
    return words


def run_search(root,build,project,lean,env,mode,lanes):
    words=words_from_geometry(root,build)
    known={int(w) for w in json.loads((root/"witnesses.json").read_text())["cores"]}
    checker=[lean,"-j","1","--run",root/"CheckPacked101.lean"]

    def check(args,status,message):
        result=subprocess.run([*checker,*args],cwd=project,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode!=status or message not in result.stdout:
            raise RuntimeError(f"wanted ({status}, {message}), got {result.returncode}\n"+result.stdout[-2000:])
        print(message,flush=True)

    def produce(rows,path,cap,square,quarter,fmt="packed"):
        seeds=build/(path.name+".txt")
        seeds.write_text("".join(f"{k} {w}\n" for k,w in rows))
        return subprocess.check_output([build/"producer",str(cap),str(square),str(quarter),seeds,path,fmt],text=True)

    if mode=="controls":
        # A kernel-checked page of four-term cases contains a mixture of search leaves.
        selected=[(k,w) for k,w in words if w//2**18 in (22,25)]
        stream=build/"two-pages.bin"
        if "roots 16 leaves 8213 " not in produce(selected,stream,32,19,10):
            raise RuntimeError("unexpected page size")
        check(["partial","31","18",stream],0,"accepted 16 roots, 8213 leaves")
        single=build/"one.bin"
        produce([selected[0]],single,32,19,10)
        payload=single.read_bytes()
        magic,w,n,scope,count=unpack("<5I",payload[:20])
        assert magic==0x31435041 and n>=1 and scope<=2
        damaged=build/"damaged.bin"
        copy=bytearray(payload)
        start=20+2*n-1+(16*n if scope==0 else 0)
        copy[start:start+16]=bytes(16)
        damaged.write_bytes(copy)
        check(["partial","31","18",damaged],1,"certificate rejected for word")
        damaged.write_bytes(payload[:-1])
        check(["partial","31","18",damaged],1,"truncated certificate")
        damaged.write_bytes(payload[:20]+bytes([200])+payload[21:])
        check(["partial","31","18",damaged],1,"invalid branching tree")
        damaged.write_bytes(payload+payload)
        check(["partial","31","18",damaged],1,"duplicate word")
        check(["partial","31","18",single,single],1,"overlapping streams")
        check(["full",single],1,"incomplete normalized catalogue")
        check(["unlisted",single],1,"certificate rejected for word")
        # This true cap-30 certificate covers one word; the other-word catalogue is larger.
        other=build/"one-other.bin"
        produce([next((k,w) for k,w in words if k==13 and w not in known)],other,31,1,13)
        check(["unlisted",other],1,"incomplete other-word catalogue")
        return

    if mode=="unlisted":
        chosen=[(k,w) for k,w in words if k>=13 and w not in known]
        target,square,quarter=31,1,13
        if len(known)!=13 or len(chosen)!=3043: raise ValueError("wrong number of unlisted words")
    elif mode=="full":
        chosen=words
        target,square,quarter=32,19,10
    else:
        raise ValueError("unknown search")
    pipes=[]
    commands=[]
    for i in range(lanes):
        pipe=build/f"lane{i}.fifo"
        os.mkfifo(pipe,0o600)
        pipes.append(pipe)
        seeds=build/f"start{i}.txt"
        seeds.write_text("".join(f"{k} {w}\n" for k,w in chosen[i::lanes]))
        commands.append([build/"producer",str(target),str(square),str(quarter),seeds,pipe,"packed"])
    children=[]
    logs=[]
    log=build/"consumer.log"
    try:
        for i,cmd in enumerate([[*checker,mode,*pipes],*commands]):
            out=(log if i==0 else build/f"producer{i-1}.log").open("w")
            logs.append(out)
            children.append(subprocess.Popen(cmd,cwd=project,env=env,stdout=out,stderr=subprocess.STDOUT))
        with log.open() as reader:
            while True:
                print(reader.read(),end="",flush=True)
                states=[p.poll() for p in children]
                if any(s not in (None,0) for s in states):
                    raise RuntimeError(f"one or more processes failed: {states}\n"+log.read_text()[-1800:])
                if all(s==0 for s in states):
                    print(reader.read(),end="",flush=True)
                    break
                time.sleep(1)
    finally:
        for p in children:
            if p.poll() is None: p.terminate()
        for p in children: p.wait()
        for out in logs: out.close()
    output=log.read_text()
    message="all remaining normalized quartic words covered" if mode=="unlisted" else "all normalized 32-point starting words covered"
    if message not in output: raise RuntimeError("missing coverage confirmation")
    total=0
    for i,pipe in enumerate(pipes):
        stats=(build/f"producer{i}.log").read_text()
        match=re.fullmatch(r"roots (\d+) leaves (\d+) square (\d+) global (\d+) maximum per root (\d+)\s*",stats)
        if not match: raise RuntimeError(stats)
        roots,leaves,sl,gl,_=map(int,match.groups())
        if roots!=len(chosen[i::lanes]) or leaves!=sl+gl or f"{pipe.name}: accepted {roots} roots, {leaves} leaves" not in output:
            raise RuntimeError("producer and verifier disagree on counts")
        total+=leaves
    if mode=="unlisted" and total!=7879385:
        raise RuntimeError("unlisted search count mismatch")
    print(f"Verified {len(chosen)} distinct roots and {total} terminal certificates.",flush=True)
