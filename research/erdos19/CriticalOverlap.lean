import EquitableTail

/-! Edge-dependent right-sorting budgets for the single-overlap construction. -/
namespace JerryE19
open Finset E19Rank

/-- Effective labels need no left injectivity. Actual row ranks are injective,
and the local list budget transports each effective deadline to its actual edge. -/
theorem list_coloring_of_effective_prefix {E X Y C : Type*} [Fintype E]
    [DecidableEq Y] [Nonempty C]
    (left : E → X) (right : E → Y) (row effective : E → ℕ) (lists : E → Finset C)
    (k u : ℕ) (dy bonus : Y → ℕ) (hku : u ≤ k)
    (hrow : ∀ e f, left e = left f → row e = row f → e = f)
    (hdegree : ∀ y, Fintype.card (Fiber right y) + dy y = k)
    (hbound : ∀ e, effective e < u)
    (hlist : ∀ e, row e + (k + bonus (right e)) ≤ (lists e).card + effective e)
    (hprefix : ∀ y j, 1 ≤ j → j ≤ u → j - (dy y + bonus y) ≤
      (univ.filter fun e : Fiber right y => effective e.val < j).card) :
    ∃ g : E → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  classical
  apply list_coloring_of_deadlines left right row (fun e => (lists e).card) lists hrow
    (fun _ => le_rfl)
  intro y
  obtain ⟨r,hi,hr⟩ := (shifted_prefix_iff (fun e : Fiber right y => effective e.val)
    k u (dy y) (bonus y) hku (hdegree y) (fun e => hbound e.val)).mp (hprefix y)
  apply (deadline_iff _).mpr
  refine ⟨r,hi,?_⟩
  intro e
  have hl := hlist e.val
  rw [e.property] at hl
  have he := hr e
  change effective e.val + r e < k + bonus y at he
  change r e < (lists e.val).card - row e.val
  omega

/-- The shared recoloring gives the special edge at least k available colors. -/
theorem overlap_list_at_special {C : Type*} [Fintype C] [DecidableEq C]
    (row col : Finset C) (k u : ℕ) (gamma : C)
    (size : Fintype.card C + 1 = k+u) (hrow : row.card ≤ 2)
    (hcol : col.card + 2 ≤ u) (hr : gamma ∈ row) (hc : gamma ∈ col) :
    k ≤ (univ \ (row ∪ col)).card := by
  have hover := card_pos.mpr (show (row ∩ col).Nonempty from ⟨gamma,mem_inter.mpr ⟨hr,hc⟩⟩)
  have hsum := card_union_add_card_inter row col
  have hall := card_sdiff_add_card_eq_card (subset_univ (row ∪ col))
  rw [card_univ] at hall
  omega

/-- Relabel the entire tail palette so its zero is absent at the special row. -/
theorem permute_tail_away_from_zero {A : Type*} [DecidableEq A] {D : ℕ} (hD : 0 < D)
    (row : Finset A) (color : A → Fin D) (hrow : row.card < D) :
    ∃ perm : Equiv.Perm (Fin D), ∀ e ∈ row, perm (color e) ≠ ⟨0,hD⟩ := by
  classical
  let used := row.image color
  have hlt : used.card < (univ : Finset (Fin D)).card := by
    simpa only [card_univ,Fintype.card_fin] using card_image_le.trans_lt hrow
  obtain ⟨m,hm⟩ := sdiff_nonempty_of_card_lt_card hlt
  let zero : Fin D := ⟨0,hD⟩
  let perm := Equiv.swap m zero
  have hm0 : perm m = zero := Equiv.swap_apply_left ..
  refine ⟨perm,?_⟩
  intro e he eq
  have hmcol := perm.injective (eq.trans hm0.symm)
  exact (mem_sdiff.mp hm).2 (hmcol ▸ mem_image.mpr ⟨e,he,rfl⟩ : m ∈ used)

theorem spare_recolor_palette (u k : ℕ) (hu : 7 ≤ u) (hk : u ≤ k) :
    (3*u)/2 < k+u-1 := by omega

end JerryE19

#print axioms JerryE19.list_coloring_of_effective_prefix
#print axioms JerryE19.overlap_list_at_special
#print axioms JerryE19.permute_tail_away_from_zero
#print axioms JerryE19.spare_recolor_palette
