# Erdős 19 exceptional equality

The single-file companion `ExceptionalH2.lean` imports @animeinc’s queued reduction from PR #182796. The checked reduction source has Git blob `8f9f343e841d3b4ba0393b5e71ae670e54eea86b`. The declaration is `JerryE19.ExceptionalH2.exceptional_reservation`.

**Inputs.** Use the large line b supplied by H2, k=|b|, U the complement of b, u=|U|, and T={y∈U : d_y≤1}. The declaration takes the H2 linearity, coverage, degree and trace bounds, together with a∈LU meeting b and all of nonempty T contained in a. The exceptional slot equality gives these last facts. Neither slot equality nor the B₁ label is needed after a has been identified.

**Outputs.** W is empty. There are p∈T and e∈LU containing p, disjoint from b, and a proper Fin(n−1)-coloring cU of LU∖{e}. Take I₀={e}. Its pairwise independence is immediate. For every x∈b and y∈U the actual list excludes the colors of cU lines incident to either endpoint, and satisfies |List(x,y)|+d_x≥k+[y=p]. The theorem chooses z∈U∖a by H2’s |a∩U|+3≤u and uses the line through p,z. It obtains a fresh full LU coloring from `E19ChangLawler.color_LU_chang_lawler` with db=1 and q=n−1. The list bound at p uses `E19ChangLawler.deg_at_u_outside_block_le` directly on e.

**Equitable-tail interface for #969890.** Use Worker 1’s `E19Rank.list_coloring_of_shifted_prefix` with bonus(y)=[y=p]. The independent remaining Lean construction is a left-injective φ on G satisfying d_x≤φ(x,y)<u and, for every y and 1≤j≤u, j≤#{x:φ(x,y)<j}+d_y+[y=p]. Supply actual row ranks as φ−d_x. Only T∖{p} needs a reserved early edge, since all outside degrees are positive and d_p=1. At the exceptional equality |T|=2|B₀|+|B₁| the remaining demand has strict surplus of one. For the publisher’s construction reserve two edges in each B₀ row and at most one per B₁ row, covering T∖{p}, and color residual G′ equitably with D=u−2. Its left degrees are ≤D. With e_y the early edge count at y, the uniform starting inequality is e_y+d_y+[y=p]≥2. If deg_G′(y)≥D, every tail color occurs at least once. Otherwise each tail color occurs at most once. These are the same two cases in #969890, now with the variable bonus. The remaining proper coloring of G can enter `E19DeWerra.assemble_b_coloring` with b and e sharing one reserved color. All declarations and citations used in a publication belong with Worker 1 and the designated publisher.

**Older criteria.** On k=u=9 the B₂-degree test fails at a low column (7>1), and peeling succeeds exactly at s=2 with natural-number division. On k=u=10 the B₂-degree test fails (8>0) and no peeling size succeeds. `exceptional_reserve.py` checks all prefixes and all actual list budgets with the reserved line on both examples.

**Concrete early edges.** Import `ExceptionalEarly`. In the namespace `JerryE19.ExceptionalH2`, the following two calls share the same distinguished point p.

```lean
obtain ⟨hW,p,hp,e,he,hpe,heb,cU,hproper,hbudget⟩ :=
  exceptional_reservation L b a hb hlarge hu hlin hcov hdb ha htrace hT hcommon
obtain ⟨z,hz,hza,E01,hsub,phi,hstarEdge,hlabels,hinj,hrows,hcols,hres,hstart⟩ :=
  exceptional_E01 L b a xstar p hb hlin hcov ha hxb hxa hstar htrace hp hcommon hcap
```

Here `hres` bounds every residual row by u−2. The first inequality in `hstart` covers j=1 and the second provides the early coverage needed by `E19Rank.equitable_tail_prefix` with the same bonus as `hbudget`. The labels at each row realize exactly the interval from d_x through 1. The edge (xstar,z) belongs to E01. Every column in (T∖{p})∪{z} receives exactly one early edge, all other columns receive zero. Point z used for this allocation may differ from the point used to construct the reserved line e.

**Assembly.** Import `ExceptionalAssembly`. The theorem `JerryE19.ExceptionalH2.exceptional_equality_coloring` takes the displayed exceptional geometry and an equitable-coloring producer `VertexEquitable n (u-2)`. It constructs the reservation and early allocation, counts the residual fibers, colors the cross-edge lists and applies the queued `assemble_b_coloring` to obtain a proper coloring of every line with n colors. The pinned checker with warnings as errors accepted it with propext, Classical.choice and Quot.sound. The queued reduction dependency is PR #182796, source blob 8f9f343e841d3b4ba0393b5e71ae670e54eea86b. The publisher independently reports covering this entire equality case in #972900. The remaining test of interest has more zero-degree columns than early slots. The finite all-critical example in critical_overlap_check.py has five such columns and four slots.
