import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace JerryE19
open Finset

/-- Through a low point on a unique attached line, choose an outside line
that can receive the large line's reserved color. -/
theorem exists_reservable_line {V : Type*} [DecidableEq V]
    (L : Finset (Finset V)) (b U a : Finset V) (p z : V)
    (hp : p ∈ U) (hp' : p ∈ a) (hz : z ∈ U) (hz' : z ∉ a) (hpb : p ∉ b)
    (cover : ∀ i j : V, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (unique_attached : ∀ e ∈ L, p ∈ e → 2 ≤ (e ∩ U).card →
      (e ∩ b).Nonempty → e = a) :
    ∃ e ∈ (L.erase b).filter (fun line => 2 ≤ (line ∩ U).card),
      p ∈ e ∧ Disjoint e b := by
  have hpz : p ≠ z := fun eq => hz' (eq ▸ hp')
  obtain ⟨e, he, hep, hez⟩ := cover p z hpz
  have htwo : 2 ≤ (e ∩ U).card :=
    one_lt_card.mpr ⟨p, mem_inter.mpr ⟨hep, hp⟩, z, mem_inter.mpr ⟨hez, hz⟩, hpz⟩
  refine ⟨e, mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => hpb (eq ▸ hep), he⟩,
    htwo⟩, hep, disjoint_left.mpr ?_⟩
  intro x hxe hxb
  have eq := unique_attached e he hep htwo ⟨x, mem_inter.mpr ⟨hxe,hxb⟩⟩
  exact hz' (eq ▸ hez)

/-- Erasing an incident reserved line buys one unit in the outside forbidden-color count. -/
theorem erased_incidence_bonus {V : Type*} [DecidableEq V] (LU : Finset (Finset V))
    {e : Finset V} {p : V} (he : e ∈ LU) (hp : p ∈ e) (u : ℕ)
    (hdegree : (LU.filter (fun l => p ∈ l)).card + 1 ≤ u) :
    ((LU.erase e).filter (fun l => p ∈ l)).card + 2 ≤ u := by
  have eq : (LU.erase e).filter (fun l => p ∈ l) = (LU.filter (fun l => p ∈ l)).erase e := by
    ext l
    simp only [mem_filter, mem_erase]
    tauto
  rw [eq]
  have hmem : e ∈ LU.filter (fun l => p ∈ l) := mem_filter.mpr ⟨he, hp⟩
  have hcount := card_erase_add_one hmem
  omega

/-- The improvement at p transfers to every cross-edge list incident to p. -/
theorem reserved_list_bonus {C : Type*} [Fintype C] [DecidableEq C]
    (rowForbidden colForbidden : Finset C) (k u dx : ℕ)
    (hpalette : Fintype.card C + 1 = k + u)
    (hrow : rowForbidden.card ≤ dx) (hcol : colForbidden.card + 2 ≤ u) :
    k + 1 ≤ (Finset.univ \ (rowForbidden ∪ colForbidden)).card + dx := by
  have hsum := card_sdiff_add_card_eq_card (subset_univ (rowForbidden ∪ colForbidden))
  have hle := card_union_le rowForbidden colForbidden
  simp only [card_univ] at hsum
  omega

end JerryE19

#print axioms JerryE19.exists_reservable_line
#print axioms JerryE19.erased_incidence_bonus
#print axioms JerryE19.reserved_list_bonus
