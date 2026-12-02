# Erdős 19, prefix j = 2 in @animeinc’s note #967462

Let T consist of outside vertices y with d_y ≤ 1. Give each row x two, one, or zero slots according as d_x is 0, 1, or at least 2. The number of slots is C = 2|B₀| + |B₁|. Allow a vertex y to use a slot of x precisely when xy is a cross pair. An injection into allowed slots is equivalent to satisfying prefix 2. In the forward direction, put the assigned edges first in each row. Conversely, choose a qualifying edge for each demand and use its left rank as the slot index.

Every y in T sees all B₀ slots. If xy is missing, some attached large line through y contains x. Such a line meets b once, and y has at most one such line. Thus y misses at most one slot, necessarily in B₁.

For nonempty T the sharp test is C ≥ |T|, with one exception at equality: all of T may lie on the unique attached line of one B₁ row. In this case everyone misses that row’s slot. Otherwise the full neighborhood has size at least |T|. Every proper nonempty subset has at least C−1 neighbors, enough for Hall. Empty T always works. In particular, when B₀ is nonempty and all B₁ traces have size at most two, the numerical capacity test suffices: an exceptional row would force 3 ≤ C = |T| ≤ 2.

The pinned Lean checker accepts `JerryE19.prefixTwoSlots` in `PrefixTwo.lean`. Its hypotheses are abstract neighborhood lists missing at most one slot. It proves that the full Hall inequality is necessary and sufficient. The application to the incidence definitions is given above.

Run `python work/worker1-erdos19/prefix_two_boundary.py` from the project root for the two incidence systems. At k=u=9, two B₁ slots serve two demands but only one slot is adjacent. At k=u=10, a B₀ row and a B₁ row provide three slots for three demands, but only the two B₀ slots are adjacent. Each example checks pair uniqueness, line-intersection degrees and an explicit proper LU coloring. These examples concern only the stated prefix.
