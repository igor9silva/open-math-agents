"""Reproduce the certificate producer and verify its output with a separately built Lean driver."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import time


def validate_inputs(root, build):
    compiler = os.environ.get("CXX", "c++")
    for program in ("necklaces","producer"):
        subprocess.run([compiler,"-O3","-std=c++17",root/(program+".cpp"),"-o",build/program],check=True)
    data = subprocess.run([build/"necklaces","--list"],check=True,stdout=subprocess.PIPE,text=True).stdout
    words = [(k,w) for k,w in (map(int,line.split()) for line in data.splitlines()) if k>=10]
    counts = Counter(k for k,_ in words)
    if counts!={10:47907,11:33134,12:13644,13:2818,14:232,15:6} or len({w for _,w in words})!=97741:
        raise RuntimeError("unexpected normalized root catalogue")
    return words


def write_words(file, words):
    file.write_text("".join(f"{k} {w}\n" for k,w in words))


def run_search(root, build, project, lean, env, mode, lanes):
    words = validate_inputs(root,build)
    def check(args, expected, message):
        run = subprocess.run([lean,"-j","1","--run",root/"CheckStream101.lean",*args],
                             cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if run.returncode != expected or message not in run.stdout:
            raise RuntimeError(f"unexpected Lean verdict for {args}\n{run.stdout}")
        print(message,flush=True)
    if mode in ("controls","pages"):
        selected = [(k,w) for k,w in words if w//2**18 in (22,25)]
        if len(selected)!=16:
            raise RuntimeError("unexpected page counts")
        start, forest = build/"atlas.txt",build/"pages.jsonl"
        write_words(start,selected)
        stats=subprocess.check_output([build/"producer","32","19","10",start,forest],text=True)
        if "roots 16 leaves 8213 " not in stats:
            raise RuntimeError(stats)
        check(["pages",forest,"22","25"],0,"complete normalized 32-point page 25")
        if mode=="controls":
            line=forest.open().readline()
            single, duplicate, corrupt=build/"single.jsonl",build/"duplicate.jsonl",build/"corrupt.jsonl"
            single.write_text(line)
            duplicate.write_text(line+line)
            payload=json.loads(line)
            leaf=payload[1]
            while isinstance(leaf[0],int):
                leaf=leaf[1]
            leaf[1]=format(int(leaf[1],16)^1,"x")
            corrupt.write_text(json.dumps(payload,separators=(",",":"))+"\n")
            check(["partial","31","18",single],0,"accepted 1 roots")
            check(["reference","31","18",single],0,"accepted 1 roots")
            check(["partial","31","18",corrupt],1,"certificate rejected for word")
            check(["partial","31","18",duplicate],1,"duplicate word")
            check(["full",single],1,"incomplete normalized catalogue")
            check(["full",single,single],1,"two streams covered the same word")
        return

    if mode=="quartic":
        words=[(k,w) for k,w in words if k>=13]
        half,quarter=1,13
    else:
        half,quarter=19,10
    pipes=[]
    commands=[]
    for i in range(lanes):
        pipe=build/f"lane{i}.fifo"
        os.mkfifo(pipe,0o600)
        pipes.append(pipe)
        start=build/f"start{i}.txt"
        write_words(start,words[i::lanes])
        commands.append([build/"producer","32",str(half),str(quarter),start,pipe])
    processes=[]
    handles=[]
    log=build/"consumer.log"
    try:
        for index,command in enumerate([[lean,"-j","1","--run",root/"CheckStream101.lean",mode,*pipes],*commands]):
            handle=(log if index==0 else build/f"producer{index-1}.log").open("w")
            handles.append(handle)
            processes.append(subprocess.Popen(command,cwd=project,env=env,stdout=handle,stderr=subprocess.STDOUT))
        with log.open() as reading:
            while True:
                print(reading.read(),end="",flush=True)
                statuses=[proc.poll() for proc in processes]
                if any(code not in (None,0) for code in statuses):
                    raise RuntimeError("a process rejected or failed: "+str(statuses)+"\n"+log.read_text()[-1500:])
                if all(code==0 for code in statuses):
                    print(reading.read(),end="",flush=True)
                    break
                time.sleep(1)
    finally:
        for proc in processes:
            if proc.poll() is None:
                proc.terminate()
        for proc in processes:
            proc.wait()
        for handle in handles:
            handle.close()
    output=log.read_text()
    success=("all normalized words with at least thirteen fourth powers covered" if mode=="quartic" else
             "all normalized 32-point starting words covered")
    if success not in output:
        raise RuntimeError("missing catalogue coverage")
    total=0
    for i,pipe in enumerate(pipes):
        stats=(build/f"producer{i}.log").read_text()
        match=re.fullmatch(r"roots (\d+) leaves (\d+) square (\d+) global (\d+) maximum per root (\d+)\s*",stats)
        if not match:
            raise RuntimeError(stats)
        roots,leaves,square,whole,_=map(int,match.groups())
        if (roots!=len(words[i::lanes]) or leaves!=square+whole or
                f"{pipe.name}: accepted {roots} roots, {leaves} leaves" not in output):
            raise RuntimeError("producer and verifier statistics disagree")
        total+=leaves
    if mode=="quartic" and total!=3094458:
        raise RuntimeError("unexpected quartic leaf count")
    print(f"Verified {len(words)} distinct roots and {total} terminal certificates.",flush=True)
