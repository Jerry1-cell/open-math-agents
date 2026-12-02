"""Finite D_b=2 instance. Outside indices are shifted by 12 in the lines."""
from itertools import combinations

b = set(range(12))
U = set(range(12, 24))
relative = [(7,10),(5,11),(5,9),(6,7),(9,11),(6,8),(6,10),(5,8),
            (5,10),(8,11),(6,11),(8,9),(8,10),(5,7),(7,11),(6,9),(10,11),(7,9)]
edges = [(a+12,z+12) for a,z in relative]
large = [b] + [{i//2, *e} for i,e in enumerate(edges)]
L = large + [set(e) for e in combinations(range(24), 2) if not any(set(e)<=a for a in large)]
LU = [e for e in L if len(e & U)>=2]
LU0 = [e for e in LU if not e & b]
G = [(x,y-12) for x in sorted(b) for y in sorted(U) if {x,y} in L]
d = [sum(y in e and bool(e&b) for e in LU) for y in sorted(U)]
assert d == [0]*5+[5]*6+[6]
assert all(sum(set(p)<=e for e in L)==1 for p in combinations(range(24),2))
assert max(sum(x in e for e in LU) for x in b)==2
assert len(L)>=25 and min(sum(e!=f and bool(e&f) for f in L) for e in L)>=24
assert [e for e in L if len(e)>=12]==[b] and len(LU)>=13
assert max(len(e&U) for e in LU)+3<=12 and 13<36//2
# W is exactly the five low vertices. Use three disjoint ordinary pairs in I0.
I0 = [set(e) for e in [(12,13),(14,15),(16,17)]]
assert all(e in LU0 for e in I0)
assert {y for y in U if sum(y in e for e in LU0)==11}==set(range(12,17))
def list_bound(x,y):
    return 23-sum(x in e for e in LU)-sum(y+12 in e for e in LU if e not in I0)
