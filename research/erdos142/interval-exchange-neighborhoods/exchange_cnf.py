"""Boolean prefix-count constraints for the exchange ball."""

near_misses={(5,119):1286348455206290918068438501522635742,
             (6,149):1404227383535053699527719348398816073529290620}
def neg(x): return not x if type(x) is bool else -x

class CNF:
    def __init__(self,n):
        self.n=n
        self.top=n
        self.clauses=[]
    def new(self):
        self.top+=1
        return self.top
    def clause(self,*xs):
        if any(x is True for x in xs):return
        self.clauses.append([x for x in xs if x is not False])
    def counter(self,variables,bounds):
        rows=[]
        for i,(lo,hi) in enumerate(bounds):
            if lo>hi:
                self.clause()
                return None
            rows.append([self.new() for _ in range(lo+1,hi+1)])
        def value(i,k):
            lo,hi=bounds[i]
            if k<=lo:return True
            if hi<k:return False
            return rows[i][k-lo-1]
        for i,x in enumerate(variables,1):
            lo,hi=bounds[i]
            for k in range(max(1,lo),min(i,hi+1)+1):
                curr=value(i,k)
                before=value(i-1,k)
                prev=value(i-1,k-1)
                self.clause(neg(before),curr)
                self.clause(neg(x),neg(prev),curr)
                self.clause(neg(curr),before,x)
                self.clause(neg(curr),before,prev)
                self.clause(neg(curr),value(i,k-1))
        return value
    def dimacs(self):
        return f'p cnf {self.top} {len(self.clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in self.clauses)
