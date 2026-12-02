import ZeroEarly

/-! The high-column premise in @animeinc's matching signature, note #974249. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

/-- One more zero than early slots forces at least two columns lying on two
or more b-attached lines. The conclusion is the publisher's literal filter. -/
theorem two_high_of_excess_zeros (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (large : n ≤ 2*b.card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cap :
      2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card < (zeros L b).card) :
    2 ≤ ((outside b).filter fun y =>
      2 ≤ ((LU L b).filter fun a => y ∈ a ∧ (a ∩ b).Nonempty).card).card := by
  classical
  let dy := fun y => (incident (attached L b) y).card
  let high := (outside b).filter fun y => 2 ≤ dy y
  have heq (y : Fin n) : (LU L b).filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) =
      incident (attached L b) y := by ext; simp [attached,incident,and_comm,and_assoc,and_left_comm]
  simp_rw [heq]
  change 2 ≤ high.card
  by_contra! h
  have hone : high.card ≤ 1 := by omega
  let P := b.filter fun x => ¬ (incident (LU L b) x).card = 0
  let Q := outside b \ zeros L b
  have witness (x : ↥P) : ∃ f ∈ attached L b, x.val ∈ f ∧
      ∃ y ∈ Q, y ∈ f ∧ dy y ≤ 1 := by
    obtain ⟨hx,hpos⟩ := mem_filter.mp x.property
    obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨hf,hxf⟩ := mem_filter.mp hf
    have hatt : f ∈ attached L b := mem_filter.mpr ⟨hf,⟨x.val,mem_inter.mpr ⟨hxf,hx⟩⟩⟩
    have htwo := (mem_filter.mp hf).2
    have hn : ¬ f ∩ outside b ⊆ high := fun hs => by
      have hc := card_le_card hs; omega
    obtain ⟨y,hy,hny⟩ := not_subset.mp hn
    obtain ⟨hyf,hyU⟩ := mem_inter.mp hy
    have hdy : 0 < dy y := card_pos.mpr ⟨f,mem_filter.mpr ⟨hatt,hyf⟩⟩
    exact ⟨f,hatt,hxf,y,mem_sdiff.mpr ⟨hyU,fun hz => hdy.ne' (mem_filter.mp hz).2⟩,hyf,
      by by_contra! hh; exact hny (mem_filter.mpr ⟨hyU,hh⟩)⟩
  choose f hf hxf y hy hyf hdy using witness
  let chooseCol (x : ↥P) : ↥Q := ⟨y x,hy x⟩
  have inj : Function.Injective chooseCol := by
    intro x z he
    have eqy : y x = y z := congrArg Subtype.val he
    have eqf := card_le_one.mp (hdy (x := x)) (f x) (mem_filter.mpr ⟨hf x,hyf x⟩)
      (f z) (mem_filter.mpr ⟨hf z,eqy ▸ hyf z⟩)
    have hLU := (mem_filter.mp (hf x)).1
    have hlin := lin (f x) (mem_erase.mp (mem_filter.mp hLU).1).2 b hb
      (mem_erase.mp (mem_filter.mp hLU).1).1
    apply Subtype.ext
    exact card_le_one.mp hlin x.val (mem_inter.mpr ⟨hxf x,(mem_filter.mp x.property).1⟩)
      z.val (mem_inter.mpr ⟨eqf ▸ hxf z,(mem_filter.mp z.property).1⟩)
  have hcount := Fintype.card_le_of_injective chooseCol inj
  simp only [Fintype.card_coe] at hcount
  have hrows := card_filter_add_card_filter_not (s := b) (fun x => (incident (LU L b) x).card = 0)
  change _ + P.card = b.card at hrows
  have hcols := card_sdiff_add_card_eq_card (filter_subset _ (outside b) :
    zeros L b ⊆ outside b)
  change Q.card + (zeros L b).card = (outside b).card at hcols
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hsum
  simp only [card_univ,Fintype.card_fin] at hsum
  omega

theorem two_high_of_zero_deficit (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (large : n ≤ 2*b.card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cap : (zeros L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card + 1) :
    2 ≤ ((outside b).filter fun y =>
      2 ≤ ((LU L b).filter fun a => y ∈ a ∧ (a ∩ b).Nonempty).card).card := by
  apply two_high_of_excess_zeros L b hb large lin; omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.two_high_of_zero_deficit
