"""A single all-critical deficit-one incidence, adapted from Worker 1's half_seed."""
from itertools import combinations

from half_seed import relative
from tier_family import konig_labels


def check():
    k = u = 12
    rows, cols = set(range(k)), set(range(k,k+u))
    missing = sorted(set(combinations(range(5,12), 2)) - {tuple(sorted(e)) for e in relative})
    traces = relative + missing[:2]
    assert set(missing[0]).isdisjoint(missing[1])
    attached = [frozenset((i//2,y+k,z+k)) for i,(y,z) in enumerate(traces)]
    b = frozenset(rows)
    lines = [b] + attached
    lines += [frozenset(e) for e in combinations(sorted(rows|cols),2)
              if not any(set(e) <= f for f in lines)]
    assert all(sum(set(e)<=f for f in lines)==1 for e in combinations(rows|cols,2))
    assert min(sum(e!=f and bool(e&f) for f in lines) for e in lines)>=24
    LU = [e for e in lines if len(e&cols)>=2]
    d = lambda v: sum(v in f for f in attached)
    W = {y for y in cols if sum(y in f and not f&b for f in LU)==u-1}
    assert W == {y for y in cols if d(y)<=1} == set(range(12,17))
    assert len(W)==1+sum(max(0,2-d(x)) for x in rows)
    I = {frozenset(t) for t in [(12,13),(14,15),(16,17)]}
    a, other = attached[:2]
    p, xstar = 12, 0
    z = min(other & cols)
    paired = frozenset((p,z))
    assert not a&paired and paired in LU and paired not in I
    fixed = {}
    for f in sorted(LU, key=lambda e:(-len(e),sorted(e))):
        available = set(range(18)) - {c for e,c in fixed.items() if e&f}
        fixed[f] = min(available)
    gamma = 18
    fixed[a] = fixed[paired] = gamma
    assert all(c!=v or not e&f for (e,c),(f,v) in combinations(fixed.items(),2))
    for e in I:
        del fixed[e]
    G = {(x,y) for x in rows for y in cols if {x,y} in lines}
    lists = {(x,y):set(range(23))-{c for e,c in fixed.items() if x in e or y in e}
             for x,y in G}
    special = (xstar,p)
    early = {(10,13):0,(10,14):1,(11,15):0,(11,16):1,special:2}
    split = {}
    for y in sorted(cols):
        tail_rows = sorted(x for x in rows if (x,y) in G and (x,y) not in early)
        for i,x in enumerate(tail_rows):
            split[x,(y,i//10)] = (x,y)
    raw = konig_labels(list(split),sorted(rows),sorted({block for _,block in split}))
    missing_color = min(set(range(10))-{v for (x,_),v in raw.items() if x==xstar})
    perm = lambda c: 0 if c==missing_color else missing_color if c==0 else c
    phi = dict(early)
    phi.update({e:2+perm(raw[s]) for s,e in split.items()})
    assert all(len({phi[e] for e in G if e[0]==x}) == sum(e[0]==x for e in G)
               for x in rows)
    effective = {e: phi[e] - (e==special) for e in G}
    left = {e:phi[e]-d(e[0]) for e in G}
    right = {}
    for y in cols:
        fiber = sorted((e for e in G if e[1]==y),key=lambda e:(-effective[e],e))
        for j in range(1,u+1):
            assert sum(effective[e]<j for e in fiber)+d(y)+(y in W)>=j
        right.update({e:i for i,e in enumerate(fiber)})
    assert left[special]==0 and right[special]==k-1
    assert all(left[e]+right[e]<len(lists[e]) for e in G)
    # Gale-Shapley per color, following Worker 1's half_extension construction.
    answer = {}
    for c in range(23):
        choices = {x:sorted((e for e in G if e[0]==x and e not in answer and c in lists[e]),
                            key=left.get,reverse=True) for x in rows}
        waiting, held = list(rows), {}
        while waiting:
            x = waiting.pop()
            if not choices[x]:
                continue
            e = choices[x].pop()
            old = held.get(e[1])
            if old is None or right[e]<right[old]:
                held[e[1]] = e
                if old is not None:
                    waiting.append(old[0])
            else:
                waiting.append(x)
        answer.update({e:c for e in held.values()})
    coloring = {**fixed, **{e:23 for e in I|{b}},
                **{frozenset(e):v for e,v in answer.items()}}
    assert set(coloring)==set(lines)
    assert all(c!=v or not e&f for (e,c),(f,v) in combinations(coloring.items(),2))
    print(f"{len(lines)} lines colored; {len(G)} lists checked; special list {len(lists[special])}, "
          f"rank sum {left[special]+right[special]}; all {u*u} prefix tests passed")


if __name__ == "__main__":
    check()
