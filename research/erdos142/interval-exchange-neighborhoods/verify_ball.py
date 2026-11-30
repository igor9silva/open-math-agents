"""Regenerate a full radius-eight instance and check a fresh or supplied LRAT proof."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from exchange_cnf import CNF, near_misses, neg

HERE = Path(__file__).resolve().parent
CASES = {
    5: (119, 70, (6, 25), 1015, 6056,
        "5031daad7f6a36106e2dc7e40ec3730e9f46a53c30e1c6c2890d50556d6316c4"),
    6: (149, 96, (37, 15), 1285, 7661,
        "aad13fd633b71eb32f0a3809846a255a6d12927bc5f918afc30366f31f72dcfc"),
}

def edges(k,n):
    for d in range(1,(n-1)//(k-1)+1):
        for a in range(1,n-(k-1)*d+1):
            yield a,d,tuple(a+i*d for i in range(k))

def formula(k,n,seed,radius):
    cnf=CNF(n)
    for _,_,edge in edges(k,n):
        cnf.clause(*(-x for x in edge))
    old=sorted(seed)
    new=[x for x in range(1,n+1) if x not in seed]
    losses=cnf.counter([-x for x in old],[(0,min(i,radius)) for i in range(len(old)+1)])
    gains=cnf.counter(new,[(0,min(i,radius)) for i in range(len(new)+1)])
    for t in range(1,radius+1):
        lost,gained=losses(len(old),t),gains(len(new),t)
        cnf.clause(neg(lost),gained)
        cnf.clause(neg(gained),lost)
    return cnf

def check_model(k,n,seed,radius):
    # Assign each auxiliary variable its actual threshold truth value.
    cnf=formula(k,n,seed,radius)
    all_edges=[set(e) for _,_,e in edges(k,n)]
    old,new=sorted(seed),sorted(set(range(1,n+1))-seed)
    for bits in range(1<<n):
        A={x for x in range(1,n+1) if (bits>>(x-1))&1}
        model=[False]+[x in A for x in range(1,n+1)]
        for xs,chosen in [(old,lambda x:x not in A),(new,lambda x:x in A)]:
            count=0
            for i,x in enumerate(xs,1):
                count+=chosen(x)
                model.extend(count>=t for t in range(1,min(i,radius)+1))
        assert len(model)==cnf.top+1
        accepted=all(any(model[abs(v)]==(v>0) for v in clause) for clause in cnf.clauses)
        expected=(len(A)==len(seed) and len(A-seed)<=radius and all(not e<=A for e in all_edges))
        assert accepted==expected,(k,n,radius,bits)
    return 1<<n

def controls():
    total=0
    for n in (8,10):
        for k in (3,4,5):
            for seed in (set(range(1,n+1,2)),set(range(1,1+n//2))):
                for radius in (0,1,3):
                    total+=check_model(k,n,seed,radius)
    print(total,"explicit assignments agreed with direct set enumeration.",flush=True)

def run(args,folder):
    n,size,conflict,variables,clauses,digest=CASES[args.k]
    seed={x for x in range(1,n+1) if (near_misses[args.k,n]>>x)&1}
    assert len(seed)==size and [(a,d) for a,d,e in edges(args.k,n) if set(e)<=seed]==[conflict]
    cnf=formula(args.k,n,seed,8)
    content=cnf.dimacs().encode("ascii")
    assert (cnf.top,len(cnf.clauses),sha256(content).hexdigest())==(variables,clauses,digest)
    folder.mkdir(parents=True,exist_ok=True)
    path=folder/f"ball-{args.k}-{n}-r8.cnf"
    path.write_bytes(content)
    print(path.name,variables,"variables,",clauses,"clauses, SHA256",digest,flush=True)
    if args.encode_only:
        return
    proof=args.proof or path.with_suffix(".lrat")
    if args.proof is None:
        proc=subprocess.run([args.cadical,"-q","--lrat","-t",str(args.seconds),str(path),str(proof)],
                            stdout=subprocess.PIPE,text=True)
        if proc.returncode!=20:
            raise SystemExit(f"No UNSAT verdict: exit {proc.returncode}, {proc.stdout[-240:]}")
    if not proof.is_file():
        raise FileNotFoundError(proof)
    subprocess.run([args.lean,"--run",str(HERE/"CheckLRAT.lean"),str(path),str(proof)],check=True)
    checksum=sha256()
    with proof.open("rb") as data:
        for block in iter(lambda:data.read(1<<20),b""):
            checksum.update(block)
    print(proof.name,proof.stat().st_size,"bytes, SHA256",checksum.hexdigest(),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int,choices=(0,5,6),help="0 runs exhaustive encoding controls")
    parser.add_argument("--cadical",default="cadical")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--seconds",type=int,default=600)
    parser.add_argument("--work-dir",type=Path)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--proof",type=Path,help="check an existing certificate against the regenerated CNF")
    group.add_argument("--encode-only",action="store_true")
    args=parser.parse_args()
    if args.k==0:
        controls()
    elif args.work_dir is not None:
        run(args,args.work_dir)
    else:
        with tempfile.TemporaryDirectory(prefix="erdos-exchange-") as folder:
            run(args,Path(folder))

if __name__=="__main__":
    main()
