"""Uniform preference orders for the 12 by 12, five-zero Erdős 19 family."""
from collections import Counter
from itertools import combinations

from half_seed import G, relative


def konig_labels(edges, left, right):
    """Pad to a regular bipartite multigraph and peel perfect matchings."""
    n = max(len(left), len(right))
    real = {(left.index(x), right.index(y)) for x, y in edges}
    multiplicity = Counter(real)
    delta = max(max(sum(i == x for x, _ in real), sum(i == y for _, y in real))
                for i in range(n))
    deficits_left = [i for i in range(n)
                     for _ in range(delta - sum(x == i for x, _ in real))]
    deficits_right = [i for i in range(n)
                      for _ in range(delta - sum(y == i for _, y in real))]
    multiplicity.update(zip(deficits_left, deficits_right))
    label = {}
    for color in range(delta):
        held = {}

        def augment(x, seen):
            for y in range(n):
                if not multiplicity[x, y] or y in seen:
                    continue
                seen.add(y)
                if y not in held or augment(held[y], seen):
                    held[y] = x
                    return True
            return False

        assert all(augment(x, set()) for x in range(n))
        for y, x in held.items():
            if (x, y) in real:
                label.setdefault((left[x], right[y]), color)
            multiplicity[x, y] -= 1
    assert set(label) == set(edges)
    return label


def check_orders(graph):
    A, B = list(range(9)), list(range(9, 12))
    Z, P = list(range(5)), list(range(5, 12))
    axes = {(x, y) for x, y in graph if x in A and y in P}
    assert set(graph) == axes | {(x,y) for x in A for y in Z} | {
        (x,y) for x in B for y in Z + P}
    assert all(sum(a == x for a, _ in axes) <= 4 for x in A)
    assert all(sum(b == y for _, b in axes) <= 4 for y in P)
    az = konig_labels([(x,y) for x in A for y in Z], A, Z)
    ap = konig_labels(axes, A, P)
    bottom = [9, 9, 10, 10, 11]
    rows, cols = {}, {}
    for x in A:
        rows[x] = sorted(Z, key=lambda y: az[x,y]) + sorted(
            (y for y in P if (x,y) in axes), key=lambda y: ap[x,y])
    for i, x in enumerate(B):
        first = [y for y in Z if bottom[y] == x]
        points = sorted(P, key=lambda y: (y-5 + 2*i) % 7)
        rows[x] = first + points + [y for y in Z if bottom[y] != x]
    for y in Z:
        cols[y] = [x for x in B if x != bottom[y]] + sorted(
            A, key=lambda x: -az[x,y]) + [bottom[y]]
    for y in P:
        pref = sorted(B, key=lambda x: -rows[x].index(y))
        cols[y] = pref[:1] + sorted(
            (x for x in A if (x,y) in axes), key=lambda x: -ap[x,y]) + pref[1:]
    maxima = {}
    for x,y in graph:
        rank_sum = rows[x].index(y) + cols[y].index(x)
        bound = 23 - (2 if x in A else 0) - (10 if y in Z else 11)
        assert rank_sum < bound
        cell = ('A' if x in A else 'B') + ('Z' if y in Z else 'P')
        maxima[cell] = max(maxima.get(cell, 0), rank_sum)
    return maxima


def graph_from_blocks(traces):
    assert len(set(traces)) == len(traces)
    for i in range(0, len(traces), 2):
        assert set(traces[i]).isdisjoint(traces[i+1])
    base = list(range(12))
    large = [set(base)] + [{i//2, a+12, b+12} for i,(a,b) in enumerate(traces)]
    lines = large + [set(pair) for pair in combinations(range(24), 2)
                     if not any(set(pair) <= line for line in large)]
    assert all(sum(set(pair) <= l for l in lines) == 1 for pair in combinations(range(24),2))
    assert len(lines) == 175
    assert min(sum(l != m and bool(l & m) for m in lines) for l in lines) >= 24
    assert [l for l in lines if len(l)>=12] == [set(base)]
    return {(x,y) for x in base for y in range(12) if {x,y+12} in lines}


if __name__ == "__main__":
    assert graph_from_blocks(relative) == set(G)
    switched = list(relative)
    switched[0], switched[3] = switched[3], switched[0]
    second = graph_from_blocks(switched)
    assert set(G) != second
    assert Counter(x for x,y in G) == Counter(x for x,y in second)
    assert Counter(y for x,y in G) == Counter(y for x,y in second)
    print("Seed", len(G), check_orders(G))
    print("One valid switch", len(second), check_orders(second))
