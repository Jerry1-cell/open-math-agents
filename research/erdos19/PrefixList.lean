import RankList
import Mathlib.Combinatorics.Hall.Finite

namespace E19Rank

/-- An exclusive deadline D allows ranks 0 through D-1. Equal deadlines
are counted together, including at threshold zero. -/
theorem deadline_iff {A : Type*} [Fintype A] (D : A → ℕ) :
    (∀ t, (Finset.univ.filter fun e => D e ≤ t).card ≤ t) ↔
    ∃ r : A → ℕ, Function.Injective r ∧ ∀ e, r e < D e := by
  classical
  constructor
  · intro h
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun e => Finset.range (D e))).mp (by
      intro s
      by_cases hs : s.Nonempty
      · obtain ⟨a,ha,hm⟩ := s.exists_max_image D hs
        have hsub : s ⊆ Finset.univ.filter (fun e => D e ≤ D a) :=
          fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm e he⟩
        have hslots : Finset.range (D a) ⊆ s.biUnion (fun e => Finset.range (D e)) :=
          fun i hi => Finset.mem_biUnion.mpr ⟨a,ha,hi⟩
        exact (Finset.card_le_card hsub).trans ((h (D a)).trans (by
          simpa using Finset.card_le_card hslots))
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs])
    |> fun ⟨r,hi,hr⟩ => ⟨r,hi,fun e => Finset.mem_range.mp (hr e)⟩
  · rintro ⟨r,hi,hr⟩ t
    have hmap : Set.MapsTo r (↑(Finset.univ.filter fun e => D e ≤ t) : Set A)
        (↑(Finset.range t) : Set ℕ) :=
      fun e he => Finset.mem_range.mpr ((hr e).trans_le (Finset.mem_filter.mp he).2)
    simpa using Finset.card_le_card_of_injOn r hmap hi.injOn

/-- The assignment may use exactly the consecutive ranks of the fiber. -/
theorem consecutive_ranks {A : Type*} [Fintype A] (D : A → ℕ)
    (h : ∀ t, (Finset.univ.filter fun e => D e ≤ t).card ≤ t) :
    ∃ r : A ≃ Fin (Fintype.card A), ∀ e, (r e).val < D e := by
  classical
  let m := Fintype.card A
  have hc (t : ℕ) : (Finset.univ.filter fun e => min (D e) m ≤ t).card ≤ t := by
    by_cases hm : m ≤ t
    · exact (Finset.card_le_univ _).trans hm
    · simpa [min_le_iff,hm] using h t
  obtain ⟨f,hi,hf⟩ := (deadline_iff (fun e => min (D e) m)).mp hc
  let r (e : A) : Fin m := ⟨f e,(hf e).trans_le (min_le_right _ _)⟩
  have hb : Function.Bijective r := (Fintype.bijective_iff_injective_and_card r).mpr
    ⟨fun _ _ he => hi (congrArg Fin.val he),by simp [m]⟩
  exact ⟨Equiv.ofBijective r hb,fun e => (hf e).trans_le (min_le_left _ _)⟩

/-- @animeinc's shifted prefix condition, board note #967462.
The fiber has k-d edges, and phi = rowRank + left deficiency is below u.
For the EFL application delta is 1 if d=0 and 0 otherwise. -/
theorem shifted_prefix_iff {A : Type*} [Fintype A] (phi : A → ℕ) (k u d delta : ℕ)
    (hu : u ≤ k) (hcard : Fintype.card A + d = k) (hphi : ∀ e, phi e < u) :
    (∀ j, 1 ≤ j → j ≤ u →
      j - (d + delta) ≤ (Finset.univ.filter fun e => phi e < j).card) ↔
    ∃ r : A → ℕ, Function.Injective r ∧ ∀ e, phi e + r e < k + delta := by
  classical
  let D (e : A) := k + delta - phi e
  have part (j : ℕ) : (Finset.univ.filter fun e => phi e < j).card +
      (Finset.univ.filter fun e => j ≤ phi e).card = Fintype.card A := by
    simpa using (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun e => phi e < j))
  have threshold (t : ℕ) : (Finset.univ.filter fun e => D e ≤ t) =
      (Finset.univ.filter fun e => k + delta - t ≤ phi e) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,D]
    omega
  constructor
  · intro hp
    have hd (t : ℕ) : (Finset.univ.filter fun e => D e ≤ t).card ≤ t := by
      rw [threshold]
      let j := k + delta - t
      change (Finset.univ.filter fun e => j ≤ phi e).card ≤ t
      have hpart := part j
      by_cases hzero : j = 0
      · dsimp [j] at hzero
        omega
      by_cases hj : j ≤ u
      · have h := hp j (by omega) hj
        dsimp [j] at h hpart ⊢
        omega
      · have hem : (Finset.univ.filter fun e => j ≤ phi e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          have := (Finset.mem_filter.mp he).2
          have := hphi e
          omega
        simp [hem]
    obtain ⟨r,hr⟩ := consecutive_ranks D hd
    exact ⟨fun e => (r e).val, Fin.val_injective.comp r.injective,
      fun e => by
        change phi e + (r e).val < k + delta
        have := hr e
        dsimp [D] at this
        omega⟩
  · rintro ⟨r,hi,hr⟩ j hj hju
    have hd := (deadline_iff D).mpr ⟨r,hi,fun e => by have := hr e; dsimp [D]; omega⟩
    have h := hd (k + delta - j)
    rw [threshold,show k + delta - (k + delta - j) = j by omega] at h
    have := part j
    omega

abbrev Fiber {E Y : Type*} (right : E → Y) (y : Y) := {e : E // right e = y}

private theorem color_of_fiber_ranks {E X Y C : Type*} [Fintype E] [Nonempty C]
    (left : E → X) (right : E → Y) (row : E → ℕ) (lists : E → Finset C)
    (hrow : ∀ e f, left e = left f → row e = row f → e = f)
    (h : ∀ y, ∃ r : Fiber right y → ℕ, Function.Injective r ∧
      ∀ e, row e.val + r e < (lists e.val).card) :
    ∃ g : E → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  classical
  choose r hi hr using h
  let col (e : E) := r (right e) ⟨e,rfl⟩
  have transport (e : E) (y : Y) (he : right e = y) : col e = r y ⟨e,he⟩ := by
    subst y
    rfl
  have hcol e f (hy : right e = right f) (hc : col e = col f) : e = f := by
    rw [transport e _ hy,transport f _ rfl] at hc
    exact congrArg Subtype.val (hi _ hc)
  obtain ⟨g,hg,hp⟩ := rank_sum_list_coloring Finset.univ left right row col hrow hcol lists
    (fun e _ => hr (right e) ⟨e,rfl⟩)
  exact ⟨g,fun e => hg e (Finset.mem_univ _),
    fun e f => hp e (Finset.mem_univ _) f (Finset.mem_univ _)⟩

/-- Generic plugin for any list-size lower bound. The right orders are constructed
from the exclusive deadlines lower(e)-row(e), even when several deadlines coincide. -/
theorem list_coloring_of_deadlines {E X Y C : Type*} [Fintype E] [DecidableEq Y] [Nonempty C]
    (left : E → X) (right : E → Y) (row lower : E → ℕ) (lists : E → Finset C)
    (hrow : ∀ e f, left e = left f → row e = row f → e = f)
    (hsizes : ∀ e, lower e ≤ (lists e).card)
    (hdead : ∀ y t, (Finset.univ.filter fun e : Fiber right y =>
        lower e.val - row e.val ≤ t).card ≤ t) :
    ∃ g : E → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  apply color_of_fiber_ranks left right row lists hrow
  intro y
  obtain ⟨r,hi,hr⟩ := (deadline_iff (fun e : Fiber right y => lower e.val-row e.val)).mp (hdead y)
  exact ⟨r,hi,fun e => by have := hr e; have := hsizes e.val; omega⟩

/-- Direct interface for @animeinc's prefix inequalities. In EFL set dx(x)=d_x,
dy(y)=d_y and bonus(y)=1 if d_y=0, otherwise 0. Only left ranks are supplied. -/
theorem list_coloring_of_shifted_prefix {E X Y C : Type*} [Fintype E] [DecidableEq Y] [Nonempty C]
    (left : E → X) (right : E → Y) (row : E → ℕ) (lists : E → Finset C)
    (k u : ℕ) (dx : X → ℕ) (dy bonus : Y → ℕ) (hu : u ≤ k)
    (hrow : ∀ e f, left e = left f → row e = row f → e = f)
    (hdegree : ∀ y, Fintype.card (Fiber right y) + dy y = k)
    (hphi : ∀ e, row e + dx (left e) < u)
    (hsizes : ∀ e, k + bonus (right e) ≤ (lists e).card + dx (left e))
    (hp : ∀ y j, 1 ≤ j → j ≤ u → j - (dy y + bonus y) ≤
      (Finset.univ.filter fun e : Fiber right y => row e.val + dx (left e.val) < j).card) :
    ∃ g : E → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  apply color_of_fiber_ranks left right row lists hrow
  intro y
  obtain ⟨r,hi,hr⟩ := (shifted_prefix_iff (fun e : Fiber right y => row e.val + dx (left e.val))
    k u (dy y) (bonus y) hu (hdegree y) (fun e => hphi e.val)).mp (hp y)
  refine ⟨r,hi,fun e => ?_⟩
  have h := hr e
  have hs := hsizes e.val
  rw [e.property] at hs
  omega

#print axioms list_coloring_of_shifted_prefix
end E19Rank
