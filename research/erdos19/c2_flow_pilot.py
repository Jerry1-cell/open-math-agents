"""One C+2 incidence and color-zero flow. The older small-outside theorem covers it."""
from itertools import combinations
from half_seed import relative
from tier_family import konig_labels

k = u = 12
b, U = frozenset(range(k)), frozenset(range(12,24))
traces = relative + [(5,6),(7,8),(9,10)]
attached = [frozenset((i//2,12+y,12+z)) for i,(y,z) in enumerate(traces)]
L = [b] + attached
L += [frozenset(e) for e in combinations(sorted(b|U),2) if not any(set(e)<=f for f in L)]
LU = [e for e in L if len(e&U)>=2]
assert all(sum(set(e)<=f for f in L)==1 for e in combinations(b|U,2))
assert len(L)>=25 and min(sum(e!=f and bool(e&f) for f in L) for e in L)>=24
assert all(len(e)+6<24 for e in L) and [e for e in L if 24<=2*len(e)]==[b]
assert 13<3*u//2 and all(len(e&U)+3<=u for e in LU) and len(LU)>=13
d = lambda v: sum(v in e for e in attached)
Z = {y for y in U if d(y)==0}
assert Z=={12,13,14,15,16} and all(d(y)==6 for y in U-Z)
assert [d(x) for x in sorted(b)]==[2]*10+[1,0]
C = sum(2-d(x) for x in b)
assert len(Z)==C+2 and C==3
assert u//2+2+2*len(Z)>k+1 and sum(d(x)==2 for x in b)>k-u+1
G = {(x,y) for x in b for y in U if {x,y} in L}

# All LU traces are outside pairs. A round-robin factorization already meets
# the extra conflicts at the degree-two rows; this triggers the older closure.
def round_robin(e):
    i,j = sorted(y-12 for y in e&U)
    return i if j==11 else 6*(i+j)%11

full = {e:round_robin(e) for e in LU}
assert len(set(full.values()))==11
assert all(not e&f or c!=v for (e,c),(f,v) in combinations(full.items(),2))
I = {frozenset(t) for t in [(12,14),(13,15),(16,17)]}
assert I<=set(LU) and all(not e&f for e,f in combinations(I,2))
assert Z<=set().union(*I)
full = {e:c for e,c in full.items() if e not in I}
for i,(p,z) in enumerate([(12,18),(13,19)]):
    a,e = attached[2*i],frozenset((p,z))
    assert not e&a and a in full and e in full
    full[a]=full[e]=18+i
assert all(not e&f or c!=v for (e,c),(f,v) in combinations(full.items(),2))

regular = {(11,14):0,(11,15):1,(10,16):1}
special = {(0,12),(1,13)}
R = G - set(regular) - special
D = u-2
zero = {(11,12),(10,13),(2,14),(3,15),(4,16)}
assert zero<=R and all(x not in {0,1} for x,y in zero)
for x in b:
    n = sum(a==x for a,y in R)
    f = sum(a==x for a,y in zero)
    assert f<=1 and (n<D or f==1)
for y in U:
    n = sum(v==y for x,v in R)
    f = sum(v==y for x,v in zero)
    assert n//D<=f<=(n+D-1)//D

# Equitably color the D−1 complement, then check the original bounds.
split = {}
for y in sorted(U):
    for i,x in enumerate(sorted(x for x,v in R-zero if v==y)):
        split[x,(y,i//(D-1))] = (x,y)
c = konig_labels(list(split),sorted(b),sorted({s for _,s in split}))
tail = {e:0 for e in zero} | {e:1+c[f] for f,e in split.items()}
assert all(0<=v<D for v in tail.values())
for y in U:
    n = sum(v==y for x,v in R)
    for j in range(D):
        t=sum(v==y and tail[x,v]==j for x,v in R)
        assert n//D<=t<=(n+D-1)//D
phi = regular | {e:2 for e in special} | {e:2+i for e,i in tail.items()}
for x in b:
    ranks=[phi[e] for e in G if e[0]==x]
    assert len(ranks)==len(set(ranks))
for y in U:
    fiber=sorted((e for e in G if e[1]==y),key=lambda e:-(phi[e]-(e in special)))
    for j in range(1,u+1):
        assert sum(phi[e]-(e in special)<j for e in fiber)+d(y)+(y in Z)>=j
    for rank,(x,v) in enumerate(fiber):
        available=23-len({c for f,c in full.items() if x in f or v in f})
        assert phi[x,v]-d(x)+rank<available
print(f"{len(L)} lines, C={C}, zeros={len(Z)}, residual edges={len(R)}, "
      f"flow={sorted(zero)}; previous LU coloring uses 11 colors")
