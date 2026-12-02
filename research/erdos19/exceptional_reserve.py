"""Check the earlier criteria and the reserved-line construction on both boundaries."""
from itertools import combinations

from prefix_two_boundary import boundary
from tier_family import konig_labels


def check(k):
    b, U, lines, colors, G, low, degree = boundary(k)
    p = min(low)
    m1 = k if any(degree(x) == 0 for x in b) else k-1
    b2_at_p = sum(degree(x) == 2 and {x, p} in G for x in b)
    assert b2_at_p > k-m1
    peeling = [s for s in range(k+1)
               if sum(degree(y) < 2+s for y in U) <= s
               and (s == 0 or k//2 + 2 + 2*s <= k+1)]
    assert peeling == ([2] if k == 9 else [])

    # Keep one LU0 line through the distinguished low point in b's color.
    reserved = next(e for e in colors if p in e and not e & b)
    palette = set(range(2*k-1))
    fixed = {e: c for e, c in colors.items() if e != reserved}
    vertices = [(x,y) for x in sorted(b) for y in sorted(U) if {x,y} in G]
    lists = {(x,y): palette - {c for e,c in fixed.items() if x in e or y in e}
             for x,y in vertices}
    early = {}
    for y in sorted(low-{p}):
        row = next(x for x in sorted(b) if (x,y) in vertices and
                   sum(a == x for a,v in early) < 2-degree(x))
        early[row,y] = degree(row) + sum(a == row for a,v in early)
    for x in sorted(b):
        if degree(x) == 0:
            while sum(a == x for a,v in early) < 2:
                y = next(y for y in sorted(U) if (x,y) not in early)
                early[x,y] = sum(a == x for a,v in early)

    # Split each remaining column into groups of u−2, then edge-color properly.
    split = {}
    for y in sorted(U):
        rows = [x for x in sorted(b) if (x,y) in vertices and (x,y) not in early]
        for i,x in enumerate(rows):
            split[x,(y,i//(k-2))] = (x,y)
    labels = konig_labels(list(split), sorted(b), sorted({block for _,block in split}))
    phi = dict(early)
    phi.update({v: 2+labels[e] for e,v in split.items()})
    assert all(degree(x) <= phi[x,y] < k for x,y in vertices)
    for x in b:
        values = [phi[a,y] for a,y in vertices if a == x]
        assert len(set(values)) == len(values)
    for y in U:
        incident = [e for e in vertices if e[1] == y]
        for j in range(1,k+1):
            assert sum(phi[e] < j for e in incident) + degree(y) + (y==p) >= j
        for rank,e in enumerate(sorted(incident, key=lambda e:-phi[e])):
            assert phi[e] - degree(e[0]) + rank < len(lists[e])
    print(f"  degree gap at low vertex {b2_at_p}>{k-m1}; peeling sizes {peeling}; "
          f"reserved {sorted(reserved)}, all prefixes and {len(vertices)} list budgets pass")


if __name__ == "__main__":
    check(9)
    check(10)
