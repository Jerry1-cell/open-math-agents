"""Deficit-one seed with two forced critical partners (locally numbered U)."""
from itertools import combinations, product
from random import Random

k=u=10
B=set(range(k)); U=set(range(10,20))
traces=list(combinations(range(14,20),2))+[(12,14),(13,15)]
rng=Random(19)
while True:
    rng.shuffle(traces)
    if all(set(traces[i]).isdisjoint(traces[i+1]) for i in range(1,17,2)):
        break
large=[B,{1,*traces[0]}]+[{2+i//2,*t} for i,t in enumerate(traces[1:])]
L=large+[set(t) for t in combinations(B|U,2) if not any(set(t)<=a for a in large)]
LU=[f for f in L if len(f&U)>=2]
attached=[f for f in LU if f&B]
assert all(sum(set(t)<=f for f in L)==1 for t in combinations(B|U,2))
assert len(L)>=21 and min(sum(f!=e and bool(f&e) for f in L) for e in L)>=20
assert [f for f in L if 2*len(f)>=20]==[B] and len(LU)>=k+1 and k+1<3*u//2
assert max(len(f&U) for f in LU)+3<=u and u>=7
d=lambda v:sum(v in f for f in attached)
T={y for y in U if d(y)<=1}
W={y for y in U if sum(y in f for f in LU if not f&B)==u-1}
assert T=={10,11,12,13} and W=={10,11}
assert [d(x) for x in range(k)]==[0,1]+[2]*8
assert len(T)==1+2*sum(d(x)==0 for x in B)+sum(d(x)==1 for x in B)
assert sum(d(x)>=2 and {x,10} in L for x in B)>k-u+1
assert u//2+2+2*len(T)>k+1
for I in ([{10,12},{11,16}],[{10,12},{11,13}]):
    assert all(e in LU and not e&B for e in I) and I[0].isdisjoint(I[1])
    assert W<=set.union(*I)
    cU={}
    for f in LU:
        if f in I: continue
        i,j=sorted(y-k for y in f&U)
        color=i if j==9 else 5*(i+j)%9
        if any(color==c and bool(e&f&B) for e,c in cU.items()):
            x,=f&B
            color=9+x-2
        cU[frozenset(f)]=color
    assert all(c!=v or not f&e for (f,c),(e,v) in combinations(cU.items(),2))
    bonus={y:u-1-sum(y in e for e in cU) for y in U}
    needy={y for y in U if d(y)+bonus[y]<2}
    assert needy==({10,11,13} if 13 not in set.union(*I) else {10,11})
    for x,y in product(B,U):
        if {x,y} not in L:continue
        forbidden={c for e,c in cU.items() if x in e or y in e}
        assert k+bonus[y]<=19-len(forbidden)+d(x)
    print(len(L),'lines;',len(needy),'needy with 3 slots; reserved',I)
