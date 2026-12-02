import FiveZeroRanks
import RankList
import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1

/-! List edge coloring of the five-zero family using the local rank bounds. -/

namespace E19FiveZero

/-- List-edge-color the 12-by-12 family from degree bounds on the 9-by-7
active block alone. The other three blocks may be arbitrary subgraphs.
The lower bounds are respectively 11 (AZ), 10 (AP), 13 (BZ), and 12 (BP).
Uses the upstream König theorem and Worker 1's rank-sum list coloring. -/
theorem color_of_active_degree_four {C : Type*} [Nonempty C]
    (G : Finset Pair) (lists : ↥G → Finset C)
    (left_degree : ∀ x : V, ((G.filter (fun p => active p = true)).filter (fun p => p.1 = x)).card ≤ 4)
    (right_degree : ∀ y : V, ((G.filter (fun p => active p = true)).filter (fun p => p.2 = y)).card ≤ 4)
    (sizes : ∀ e, lower e.val ≤ (lists e).card) :
    ∃ g : ↥G → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f : ↥G, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f := by
  classical
  let H := G.filter (fun p => active p = true)
  obtain ⟨labels, hrow, hcol⟩ :=
    E19AsympBlock.bipartite_edge_coloring H 4 left_degree right_degree
  let color (e : ↥G) : Fin 4 := if h : e.val ∈ H then labels ⟨e.val, h⟩ else 0
  have proper (e f : ↥G) (he : active e.val = true) (hf : active f.val = true)
      (incident : e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) (same : color e = color f) :
      e = f := by
    have em : e.val ∈ H := Finset.mem_filter.mpr ⟨e.property, he⟩
    have fm : f.val ∈ H := Finset.mem_filter.mpr ⟨f.property, hf⟩
    have same' : labels ⟨e.val, em⟩ = labels ⟨f.val, fm⟩ := by
      simpa [color, em, fm] using same
    by_contra hne
    have ne : (⟨e.val, em⟩ : ↥H) ≠ ⟨f.val, fm⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun a : ↥H => a.val) h))
    rcases incident with h | h
    · exact hrow _ _ ne h same'
    · exact hcol _ _ ne h same'
  obtain ⟨r, c, rs, cs, rc⟩ := exists_ranks_of_four_coloring G color proper
  obtain ⟨g, hg, hp⟩ := E19Rank.rank_sum_list_coloring Finset.univ
    (fun e : ↥G => e.val.1) (fun e : ↥G => e.val.2) r c rs cs lists
    (fun e _ => (rc e).trans_le (sizes e))
  exact ⟨g, fun e => hg e (Finset.mem_univ _),
    fun e f => hp e (Finset.mem_univ _) f (Finset.mem_univ _)⟩

#print axioms color_of_active_degree_four
end E19FiveZero
