"""Check the one-row recoloring on the previously audited C+2 control only."""
from itertools import combinations
from c2_flow_pilot import G, I, L, LU, U, Z, attached, b, d, regular, round_robin
from tier_family import konig_labels

first = [attached[0],frozenset((12,18)),frozenset((13,20))]
second = [attached[1],frozenset((13,18))]
fixed = {e:round_robin(e) for e in LU if e not in I}
for gamma,group in [(18,first),(19,second)]:
    assert set(group)<=set(fixed) and all(not e&f for e,f in combinations(group,2))
    fixed.update({e:gamma for e in group})
assert all(not e&f or c!=v for (e,c),(f,v) in combinations(fixed.items(),2))
special = {(0,12):2,(0,13):3}
R = G - set(regular) - set(special)
chunks = {}
for y in sorted(U):
    for i,x in enumerate(sorted(x for x,v in R if y==v)):
        chunks[x,(y,i//10)] = (x,y)
labels = konig_labels(list(chunks),sorted(b),sorted({t for _,t in chunks}))
miss = sorted(set(range(10)) - {c for (x,_),c in labels.items() if x==0})
order = miss[:2] + sorted(set(range(10)) - set(miss[:2]))
phi = regular | special | {e:2+order.index(labels[s]) for s,e in chunks.items()}
psi = phi | {e:1 for e in special}
for x in b:
    v = [n for (a,_),n in phi.items() if a==x]
    assert len(v)==len(set(v))
sizes = {}
for y in U:
    fiber = sorted((e for e in G if e[1]==y),key=lambda e:-psi[e])
    for j in range(1,13):
        assert sum(psi[e]<j for e in fiber)+d(y)+(y in Z)>=j
    for rank,(x,v) in enumerate(fiber):
        sizes[x,v]=23-len({c for e,c in fixed.items() if x in e or y in e})
        assert phi[x,v]-d(x)+rank<sizes[x,v]
assert sizes[0,12]>=12 and sizes[0,13]>=13
print(f"one-row special lists {sizes[0,12]}, {sizes[0,13]}; "
      f"row misses {len(miss)} tail colors; all {len(G)} lists and 144 prefixes pass")
