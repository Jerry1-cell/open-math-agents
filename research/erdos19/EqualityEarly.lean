import PrefixTwo
import Mathlib

namespace JerryE19

variable {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]

def earlySlots (dx : X → ℕ) : Finset (X × ℕ) :=
  ((Finset.univ.filter fun x => dx x = 0).product {0,1}) ∪
  ((Finset.univ.filter fun x => dx x = 1).product {1})

private theorem slot_spec (dx : X → ℕ) (x : X) (j : ℕ) :
    (x,j) ∈ earlySlots dx ↔ dx x ≤ j ∧ j < 2 := by
  simp [earlySlots]
  omega

private theorem slot_count (dx : X → ℕ) : (earlySlots dx).card =
    2 * (Finset.univ.filter fun x => dx x = 0).card +
      (Finset.univ.filter fun x => dx x = 1).card := by
  unfold earlySlots
  rw [Finset.card_union_of_disjoint]
  · simp [Nat.mul_comm]
  · apply Finset.disjoint_left.mpr
    rintro ⟨x,j⟩ h k
    simp at h k
    omega

/-- Equality-case early allocation for @animeinc's De Werra step (note #969890).
T can be any prescribed set of needy columns. Every member misses at most one
B1 row, and every B1 row sees some member. Ranks are the shifted phi. -/
theorem equality_early_edges (G : Finset (X × Y)) (dx : X → ℕ) (T : Finset Y) (u : ℕ)
    (hu : 2 ≤ u)
    (cap : T.card =
      2 * (Finset.univ.filter fun x => dx x = 0).card +
        (Finset.univ.filter fun x => dx x = 1).card)
    (zero : ∀ x y, dx x = 0 → (x,y) ∈ G)
    (miss : ∀ y, y ∈ T → ∀ x z, dx x = 1 → dx z = 1 →
      (x,y) ∉ G → (z,y) ∉ G → x = z)
    (seen : ∀ x, dx x = 1 → ∃ y, y ∈ T ∧ (x,y) ∈ G)
    (degrees : ∀ x, (G.filter (fun e => e.1 = x)).card + dx x ≤ u) :
    ∃ E01 ⊆ G, ∃ phi : X × Y → ℕ,
      (∀ e ∈ E01, dx e.1 ≤ phi e ∧ phi e < 2) ∧
      (∀ e ∈ E01, ∀ f ∈ E01, e.1 = f.1 → phi e = phi f → e = f) ∧
      (∀ x, ((E01.filter fun e => e.1 = x).image phi) = Finset.Ico (dx x) 2) ∧
      (∀ y, (E01.filter fun e => e.2 = y).card = if y ∈ T then 1 else 0) ∧
      (∀ x, ((G \ E01).filter fun e => e.1 = x).card ≤ u-2) := by
  classical
  let S := earlySlots dx
  have eqcard : Fintype.card ↥T = Fintype.card ↥S := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact cap.trans (slot_count dx).symm
  let allowed (y : ↥T) := Finset.univ.filter fun s : ↥S => (s.val.1,y.val) ∈ G
  have one {d i : ℕ} (h : d ≤ i ∧ i < 2) (hn : d ≠ 0) : d = 1 ∧ i = 1 := by omega
  have bad {s : ↥S} {y : ↥T} (h : s ∈ Finset.univ \ allowed y) :
      dx s.val.1 = 1 ∧ s.val.2 = 1 ∧ (s.val.1,y.val) ∉ G := by
    have hn : (s.val.1,y.val) ∉ G := fun hg =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
    have hs := (slot_spec dx _ _).mp s.property
    have hh : dx s.val.1 ≠ 0 := fun hh => hn (zero _ _ hh)
    exact ⟨(one hs hh).1,(one hs hh).2,hn⟩
  have hm (y : ↥T) : (Finset.univ \ allowed y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs z hz
    obtain ⟨ha,hb,hc⟩ := bad hs
    obtain ⟨hd,he,hf⟩ := bad hz
    exact Subtype.ext (Prod.ext (miss _ y.property _ _ ha hd hc hf)
      (hb.trans he.symm))
  have hall : Fintype.card ↥T ≤ (Finset.univ.biUnion allowed).card := by
    have hun : Finset.univ.biUnion allowed = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro s
      have hs := (slot_spec dx _ _).mp s.property
      have adjacent : ∃ y : ↥T, (s.val.1,y.val) ∈ G := by
        by_cases h0 : dx s.val.1 = 0
        · have hpos : 0 < Fintype.card ↥T := eqcard ▸ Fintype.card_pos_iff.mpr ⟨s⟩
          obtain ⟨y⟩ := Fintype.card_pos_iff.mp hpos
          exact ⟨y,zero _ _ h0⟩
        · obtain ⟨y,hy,hg⟩ := seen s.val.1 (one hs h0).1
          exact ⟨⟨y,hy⟩,hg⟩
      obtain ⟨y,hy⟩ := adjacent
      exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
    rw [hun,Finset.card_univ,eqcard]
  obtain ⟨f,hf,hadj⟩ := (prefixTwoSlots allowed hm).mpr hall
  let m : ↥T ≃ ↥S := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,eqcard⟩)
  let edge (y : ↥T) : X × Y := ((m y).val.1,y.val)
  let E01 := Finset.univ.image edge
  let phi (e : X × Y) := if h : e.2 ∈ T then (m ⟨e.2,h⟩).val.2 else 2
  have he (y : ↥T) : edge y ∈ E01 := Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  have rank (y : ↥T) : phi (edge y) = (m y).val.2 := by simp [phi,edge,y.property]
  have sub : E01 ⊆ G := by
    rintro e h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp (hadj y)).2
  have unique : ∀ e ∈ E01, ∀ g ∈ E01, e.1 = g.1 → phi e = phi g → e = g := by
    intro e h g hg hr hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hg
    rw [rank,rank] at hp
    exact congrArg edge (m.injective (Subtype.ext (Prod.ext hr hp)))
  have exactRows (x : X) : ((E01.filter fun e => e.1 = x).image phi) = Finset.Ico (dx x) 2 := by
    ext j
    constructor
    · intro h
      obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hE,hx⟩ := Finset.mem_filter.mp he'
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hE
      rw [rank,←hx]
      exact Finset.mem_Ico.mpr ((slot_spec dx _ _).mp (m y).property)
    · intro h
      let s : ↥S := ⟨(x,j),(slot_spec dx _ _).mpr (Finset.mem_Ico.mp h)⟩
      let y := m.symm s
      have hs : m y = s := m.apply_symm_apply s
      exact Finset.mem_image.mpr ⟨edge y,Finset.mem_filter.mpr ⟨he y,congrArg (fun z : ↥S => z.val.1) hs⟩,
        (rank y).trans (congrArg (fun z : ↥S => z.val.2) hs)⟩
  refine ⟨E01,sub,phi,?_,unique,exactRows,?_,?_⟩
  · intro e h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    rw [rank]
    exact (slot_spec dx _ _).mp (m y).property
  · intro y
    by_cases h : y ∈ T
    · let a : ↥T := ⟨y,h⟩
      have eq : (E01.filter fun e => e.2 = y) = {edge a} := by
        ext e
        constructor
        · intro hh
          obtain ⟨hh,hy⟩ := Finset.mem_filter.mp hh
          obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hh
          exact Finset.mem_singleton.mpr (congrArg edge (Subtype.ext hy : z = a))
        · intro hh
          obtain rfl := Finset.mem_singleton.mp hh
          exact Finset.mem_filter.mpr ⟨he a,rfl⟩
      simp [eq,h]
    · have eq : (E01.filter fun e => e.2 = y) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e hh
        obtain ⟨hh,hy⟩ := Finset.mem_filter.mp hh
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hh
        exact h (hy ▸ z.property)
      simp [eq,h]
  · intro x
    let p (e : X × Y) := e.1 = x
    have hi : Set.InjOn phi ↑(E01.filter p) := by
      intro e h f hf hh
      obtain ⟨he,hx⟩ := Finset.mem_filter.mp h
      obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
      exact unique e he f hf (hx.trans hz.symm) hh
    have count := congrArg Finset.card (exactRows x)
    rw [Finset.card_image_of_injOn hi,Nat.card_Ico] at count
    have heq : (G \ E01).filter p = (G.filter p) \ (E01.filter p) := by ext; simp; tauto
    change ((G \ E01).filter p).card ≤ _
    rw [heq,Finset.card_sdiff_of_subset (Finset.filter_subset_filter p sub)]
    have := degrees x
    dsimp [p] at *
    omega

/-- At j=1 the deficiency and the bonus already cover the whole prefix. -/
theorem prefix_one (d count : ℕ) : 1 ≤ count + d + (if d = 0 then 1 else 0) := by
  split_ifs <;> omega

/-- A column may have a larger individual budget if its old coloring permits
one. Only columns with deficit-plus-bonus below two need an early incidence. -/
theorem prefix_two_of_coverage (d bonus early : ℕ) (base : 1 ≤ d + bonus)
    (need : d + bonus < 2 → 0 < early) : 2 ≤ early + d + bonus := by omega

#print axioms equality_early_edges
end JerryE19
