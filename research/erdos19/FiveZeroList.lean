import RankList
import FiveZeroRanks

namespace E19FiveZero

theorem list_coloring_of_four_coloring {C : Type*} [Nonempty C]
    (G : Finset Pair) (color : ↥G → Fin 4)
    (proper : ∀ e f : ↥G, active e.val = true → active f.val = true →
      (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → color e = color f → e = f)
    (lists : ↥G → Finset C) (hsize : ∀ e, lower e.val ≤ (lists e).card) :
    ∃ g : ↥G → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f := by
  obtain ⟨r,c,hr,hc,h⟩ := exists_ranks_of_four_coloring G color proper
  obtain ⟨g,hg,hp⟩ := E19Rank.rank_sum_list_coloring Finset.univ
    (fun e : ↥G => e.val.1) (fun e => e.val.2) r c hr hc lists
    (fun e _ => (h e).trans_le (hsize e))
  exact ⟨g, fun e => hg e (Finset.mem_univ _),
    fun e f => hp e (Finset.mem_univ _) f (Finset.mem_univ _)⟩

#print axioms list_coloring_of_four_coloring
end E19FiveZero
