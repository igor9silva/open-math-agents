"""Build interval upper-bound trees using compatible pairs of prospective starts."""
import json
from pathlib import Path


def build(width,s,target,*,endpoints=False):
    n=width-2*s
    runs=[(1 | (1<<s) | (1<<(2*s))) << x for x in range(n)]
    def safe(w):
        for d in range(1,(width-1)//3+1):
            neighbors=w & (w>>d)
            if neighbors & (neighbors>>(2*d)):
                return False
        return True
    def walk(p,z,selected,candidate):
        options=[x for x in candidate if safe(selected|runs[x])]
        adj={x:0 for x in options}
        for j,x in enumerate(options):
            add=selected|runs[x]
            for y in options[j+1:]:
                if safe(add|runs[y]):
                    adj[x]|=1<<y
                    adj[y]|=1<<x
        order=sorted(options,key=lambda x:(-adj[x].bit_count(),x))
        colors=[]
        for x in order:
            for i,c in enumerate(colors):
                if c & adj[x]==0:
                    colors[i]=c | (1<<x)
                    break
            else:
                colors.append(1<<x)
        if endpoints and p.bit_count() >= target:
            return {"model":p}
        if p.bit_count()+len(colors)<target:
            return colors
        x=order[0]
        rest=[y for y in options if y!=x]
        return {"x":x,"yes":walk(p|(1<<x),z,selected|runs[x],rest),
                "no":walk(p,z|(1<<x),selected,rest)}
    if endpoints:
        last=n-1
        forced=runs[0] | runs[last]
        if not safe(forced):
            return []
        return walk(1 | (1<<last),0,forced,list(range(1,last)))
    return walk(0,0,0,list(range(n)))


def count(t):
    return 1 if isinstance(t,list) or "model" in t else count(t["yes"])+count(t["no"])


if __name__=="__main__":
    directory=Path(__file__).resolve().parent
    for k,w in [(8,45),(9,54)]:
        rows={}
        for s in range(1,(w+1)//2):
            t=build(w,s,k)
            rows[s]=t
            print(k,w,s,count(t),flush=True)
        (directory/f"interval-colors-{w}.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")
