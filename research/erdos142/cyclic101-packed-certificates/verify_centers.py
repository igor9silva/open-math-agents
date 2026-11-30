"""Check the witness and character counts independently in Python integers."""
from random import Random

p=101
Q={x*x%p for x in range(1,p)}
N=set(range(1,p))-Q
chi=[int(i in Q)-int(i in N) for i in range(p)]
example={1,10,13,16,17,23,25,27,28,29,32,33,42,45,46,48,53,55,56,59,68,69,72,73,74,76,78,84,85,88,91,100}
for d in range(p):
    assert sum(a*chi[(t+d)%p] for t,a in enumerate(chi))==(100 if d==0 else -1)
def counts(A):
    peaks=[]
    energy=0
    for t in range(p):
        positive=sum((t-x)%p in Q for x in A)
        negative=sum((t-x)%p in N for x in A)
        assert positive+negative==len(A)-(t in A)
        energy+=(positive-negative)**2
        peaks.append(max(positive,negative))
    assert energy==len(A)*(p-len(A))
    return peaks

peaks=counts(example)
C={t for t,s in enumerate(peaks) if s>=19}
assert (len(example),max(peaks),len(C),len(C&example))==(32,19,36,20)
assert all((1+i*58)%p in example for i in range(4))
rng=Random(101142)
for i in range(510):
    A=set(rng.sample(range(p),32 if i%2 else i%102))
    peaks=counts(A)
    if len(A)==32:
        C={t for t,s in enumerate(peaks) if s>=19}
        K=max(peaks)
        assert 304<=((2*K-32)**2-16)*len(C)+(4*K-72)*len(C&A)
print("All 101 character shifts, the 32-site witness and 510 reference sets passed.")
print("Witness peak 19, dense centers 36, dense centers inside the witness 20.")
