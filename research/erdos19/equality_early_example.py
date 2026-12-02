"""A tight nonexceptional k=u=10 instance beyond notes #965297, #961687 and #969890."""
from itertools import combinations

k=u=10
B=set(range(k))
U=set(range(k,k+u))
p=lambda i:13+i%7
# Modify the k=10 boundary example by freeing outside vertex 12.
attached=[{1,10,11}]
for i in range(7):
    attached.extend([{2+i,p(i),p(i+1)}, {2+i,p(i+3),p(i+5)}])
attached.extend([{9,p(0),p(3)}, {9,p(1),p(4)}])
large=[B]+attached
L=large+[set(pair) for pair in combinations(range(20),2)
         if not any(set(pair)<=a for a in large)]
assert all(sum(set(pair)<=a for a in L)==1 for pair in combinations(range(20),2))
LU=[e for e in L if len(e&U)>=2]
assert len(L)>=21 and min(sum(e!=f and bool(e&f) for f in L) for e in L)>=20
assert [e for e in L if 20<=2*len(e)]==[B] and max(len(e) for e in L)+6<20
assert k+1<3*u//2 and len(LU)>=k+1 and max(len(e&U) for e in LU)+3<=u
d=lambda v:sum(v in a for a in attached)
T={y for y in U if d(y)<=1}
assert [d(x) for x in range(k)]==[0,1]+[2]*8
assert T=={10,11,12} and d(12)==0
assert len(T)==3>2 and {1,12} in L
# The former degree-gap and star-peeling criteria both fail.
assert sum({x,12} in L for x in B if d(x)>=2)>k-u+1
assert u//2+2+2*len(T)>k+1
# Give LU outside I0 a proper <=15-color precoloring. Vertex 12 is the only
# one with nine unattached LU lines. Use its ordinary pair with 10 for I0.
W={y for y in U if sum(y in e and not e&B for e in LU)==u-1}
I0={10,12}
assert W=={12} and I0 in LU and not I0&B
used={}
for a in LU:
    if a==I0:
        continue
    i,j=sorted(y-k for y in a&U)
    c=i if j==9 else 5*(i+j)%9
    if any(c==v and a&e&B for e,v in used.items()):
        x,=a&B
        c=9+x-2
    used[frozenset(a)]=c
assert all(c!=v or not e&f for (e,c),(f,v) in combinations(used.items(),2))
assert len(set(used.values()))<=3*u//2
E01={(0,10):0,(0,11):1,(1,12):1}
assert all(set(e) in L and d(e[0])<=c<2 for e,c in E01.items())
assert {y for x,y in E01}==T
res=max(sum({x,y} in L and (x,y) not in E01 for y in U) for x in B)
assert res<=u-2
print(len(L),"lines;",len(set(used.values())),"LU colors; residual max left degree",res)
