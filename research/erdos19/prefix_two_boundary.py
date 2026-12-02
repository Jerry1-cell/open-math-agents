"""Two explicit equality obstructions for the j=2 condition of note #967462."""
from itertools import combinations


def boundary(k):
    # u=k. The seven high vertices are indexed cyclically; z low vertices remain.
    assert k in (9, 10)
    z = k - 7
    b, U = set(range(k)), set(range(k, 2*k))
    low = set(range(k, k+z))
    p = lambda i: k+z+i%7
    low_row = 0 if k == 9 else 1
    attached = [low | {low_row}]
    for i in range(7):
        x = i+2
        attached += [{x,p(i),p(i+1)}, {x,p(i+3),p(i+5)}]
    if k == 9:
        attached.append({1,p(0),p(3)})
    else:
        attached += [{9,p(0),p(3)}, {9,p(1),p(4)}]
    initial = [b] + attached
    lines = initial + [set(pair) for pair in combinations(range(2*k),2)
                       if not any(set(pair) <= line for line in initial)]
    assert all(sum(set(pair) <= line for line in lines) == 1
               for pair in combinations(range(2*k),2))
    n = 2*k
    assert n >= 14 and all(len(line) >= 2 for line in lines)
    assert all(len(line)+6 < n for line in lines)
    assert [line for line in lines if n <= 2*len(line)] == [b]
    minimum = min(sum(m != l and bool(m & l) for m in lines) for l in lines)
    assert minimum >= n and len(lines) >= n+1
    LU = [l for l in lines if l != b and len(l & U) >= 2]
    assert len(LU) >= k+1 and max(len(l & U) for l in LU)+3 <= k
    assert k+1 < 3*k//2
    d = lambda x: sum(x in l for l in attached)
    assert max(d(x) for x in b) == 2
    assert {y for y in U if d(y) <= 1} == low
    assert all(d(y) == 1 for y in low)
    assert not any(sum(y in l and not (l & b) for l in LU)==k-1 for y in U)
    # Give the ordinary two-point traces a proper edge coloring. If two such
    # traces at a B2 row have the same color, give the second a fresh row color.
    cmap = {}
    for line in LU:
        trace = sorted(y-k for y in line & U)
        if len(trace) == 3:
            color = 17
        elif k == 9:
            color = sum(trace) % 9
        else:
            a, c = trace
            color = a if c == 9 else (5*(a+c)) % 9
        if any(color == used and bool(line & other & b) for other, used in cmap.items()):
            x, = line & b
            color = 9+(x-2)
        cmap[frozenset(line)] = color
    assert all(0 <= c < n-1 for c in cmap.values())
    assert all(c != v or not line & other for (line,c),(other,v) in combinations(cmap.items(),2))
    # In phi = rank + d_x only these slots have value < 2.
    slots = [(x,j) for x in sorted(b) for j in range(max(0,2-d(x)))]
    G = {frozenset(l) for l in lines if len(l)==2 and l & U and l & b}
    neighbors = {s for s in slots if any(frozenset({s[0],y}) in G for y in low)}
    assert len(low) == len(slots) and len(neighbors) == len(low)-1
    print(f"k=u={k}: {len(lines)} lines, minimum core degree {minimum}, "
          f"{len(cmap)} LU lines; {len(low)} lows, {len(slots)} slots, "
          f"{len(neighbors)} adjacent slots")


if __name__ == "__main__":
    boundary(9)
    boundary(10)
