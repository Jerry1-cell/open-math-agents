import ExceptionalEarly
import CriticalOverlap

/-! A fresh common forbidden color for a zero column in queued Erdős 19 H2.
The matching I₀ may be the one supplied by @animeinc's #972900. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}
/-- Recolor two disjoint lines with one color outside the previous palette. -/
theorem fresh_recolor {F : Finset (Line n)} {q K : ℕ} (hq : q < K)
    (c : ↥F → Fin q) (proper : ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B)
    {a g : Line n} (ha : a ∈ F) (hg : g ∈ F) (dis : Disjoint a g)
    {x p : Fin n} (hx : x ∈ a) (hp : p ∈ g) :
    ∃ cU : ↥F → Fin K, (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → cU A ≠ cU B) ∧
      (⟨q,hq⟩ : Fin K) ∈ forbidden F cU x ∧ (⟨q,hq⟩ : Fin K) ∈ forbidden F cU p := by
  classical
  let marked (A : ↥F) := A.val = a ∨ A.val = g
  let cU (A : ↥F) : Fin K := if marked A then ⟨q,hq⟩ else ⟨(c A).val,(c A).isLt.trans hq⟩
  have bad {A B : ↥F} (hne : A ≠ B) (meet : (A.val ∩ B.val).Nonempty) :
      ¬ (marked A ∧ marked B) := by
    obtain ⟨v,hv⟩ := meet
    obtain ⟨hA,hB⟩ := mem_inter.mp hv
    rintro ⟨ha | ha,hb | hb⟩
    · exact hne (Subtype.ext (ha.trans hb.symm))
    · exact disjoint_left.mp dis (ha ▸ hA) (hb ▸ hB)
    · exact disjoint_left.mp dis (hb ▸ hB) (ha ▸ hA)
    · exact hne (Subtype.ext (ha.trans hb.symm))
  refine ⟨cU,?_,?_,?_⟩
  · intro A B hne meet heq
    have hval := congrArg Fin.val heq
    by_cases hm : marked A <;> by_cases hm' : marked B
    · exact bad hne meet ⟨hm,hm'⟩
    · simp [cU,hm,hm'] at hval; exact (c B).isLt.ne hval.symm
    · simp [cU,hm,hm'] at hval; exact (c A).isLt.ne hval
    · simp [cU,hm,hm'] at hval; exact proper A B hne meet (Fin.ext hval)
  · exact mem_image.mpr ⟨⟨a,ha⟩,mem_filter.mpr ⟨mem_attach ..,hx⟩,if_pos (Or.inl rfl)⟩
  · exact mem_image.mpr ⟨⟨g,hg⟩,mem_filter.mpr ⟨mem_attach ..,hp⟩,if_pos (Or.inr rfl)⟩

/-- Two distinct attached lines at one row have disjoint outside traces. -/
theorem exists_small_trace_at_two (L : Finset (Line n)) (b : Line n)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    {x : Fin n} (hx : x ∈ b) (hdeg : (incident (LU L b) x).card = 2) :
    ∃ a ∈ LU L b, x ∈ a ∧ (a ∩ outside b).card ≤ (outside b).card/2 := by
  classical
  obtain ⟨a,ha,g,hg,hag⟩ := one_lt_card.mp (show 1 < (incident (LU L b) x).card by omega)
  obtain ⟨ha,hxa⟩ := mem_filter.mp ha
  obtain ⟨hg,hxg⟩ := mem_filter.mp hg
  have hd : Disjoint (a ∩ outside b) (g ∩ outside b) := by
    refine disjoint_left.mpr fun z hza hzg => ?_
    have hz := card_le_one.mp (lin a (mem_erase.mp (mem_filter.mp ha).1).2
      g (mem_erase.mp (mem_filter.mp hg).1).2 hag)
      z (mem_inter.mpr ⟨(mem_inter.mp hza).1,(mem_inter.mp hzg).1⟩)
      x (mem_inter.mpr ⟨hxa,hxg⟩)
    exact (mem_sdiff.mp (mem_inter.mp hza).2).2 (hz ▸ hx)
  have hle := card_le_card (union_subset (inter_subset_right (s₁ := a) (s₂ := outside b))
    (inter_subset_right (s₁ := g) (s₂ := outside b)))
  rw [card_union_of_disjoint hd] at hle
  by_cases h : (a ∩ outside b).card ≤ (outside b).card/2
  · exact ⟨a,ha,hxa,h⟩
  · exact ⟨g,hg,hxg,by omega⟩

/-- A line with t outside points can meet at most t of the residual lines
through a zero p, whenever the line meets b. -/
theorem zero_pencil_disjoint (L : Finset (Line n)) (b : Line n) (I : Finset (Line n))
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    {p : Fin n} (zero : (incident (attached L b) p).card = 0)
    {a : Line n} (ha : a ∈ attached L b)
    (big : (a ∩ outside b).card < (incident (LU L b \ I) p).card) :
    ∃ e ∈ LU L b \ I, p ∈ e ∧ Disjoint e b ∧ Disjoint a e := by
  classical
  let S := incident (LU L b \ I) p
  have noMeet {f : Line n} (hf : f ∈ attached L b) (hpf : p ∈ f) : False := by
    have pos := card_pos.mpr (show (incident (attached L b) p).Nonempty from
      ⟨f,mem_filter.mpr ⟨hf,hpf⟩⟩)
    omega
  have dis_b (e : ↥S) : Disjoint e.val b := by
    refine disjoint_left.mpr fun x hxe hxb => ?_
    obtain ⟨he,hp⟩ := mem_filter.mp e.property
    exact noMeet (mem_filter.mpr ⟨(mem_sdiff.mp he).1,⟨x,mem_inter.mpr ⟨hxe,hxb⟩⟩⟩) hp
  by_contra! fail
  have meeting (e : ↥S) : ∃ v : ↥(a ∩ outside b), v.val ∈ e.val := by
    obtain ⟨he,hpe⟩ := mem_filter.mp e.property
    have hn := fail e.val he hpe (dis_b e)
    rw [disjoint_left] at hn
    push Not at hn
    obtain ⟨v,hva,hve⟩ := hn
    have hvU : v ∈ outside b := mem_sdiff.mpr ⟨mem_univ _,fun hv => disjoint_left.mp (dis_b e) hve hv⟩
    exact ⟨⟨v,mem_inter.mpr ⟨hva,hvU⟩⟩,hve⟩
  choose point hpoint using meeting
  have hL (e : ↥S) : e.val ∈ L :=
    (mem_erase.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp e.property).1).1).1).2
  have inj : Function.Injective point := by
    intro e f heq
    by_contra hn
    have hlin := lin _ (hL e) _ (hL f) (fun h => hn (Subtype.ext h))
    have hf : (point e).val ∈ f.val := heq ▸ hpoint f
    have heqp := card_le_one.mp hlin (point e).val (mem_inter.mpr ⟨hpoint e,hf⟩) p
      (mem_inter.mpr ⟨(mem_filter.mp e.property).2,(mem_filter.mp f.property).2⟩)
    exact noMeet ha (heqp ▸ (mem_inter.mp (point e).property).1)
  have count := Fintype.card_le_of_injective point inj
  simp only [Fintype.card_coe] at count
  exact (Nat.not_le_of_lt big) count

private theorem forbidden_bound (F : Finset (Line n)) {k : ℕ} (c : F → Fin k) (v : Fin n) :
    (forbidden F c v).card ≤ (incident F v).card := by
  refine card_image_le.trans ?_
  exact card_le_card_of_injOn Subtype.val
    (fun e he => mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩) Subtype.val_injective.injOn

/-- Fresh recoloring for any matching supplied by #972900. Pairwise disjointness
of I is needed for assembly, but this local construction only needs its lines
to miss b. The two marked lines survive deletion of I. -/
theorem zero_overlap_recolor (L : Finset (Line n)) (b : Line n) (I : Finset (Line n))
    (xstar p : Fin n) (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (disI : ∀ f ∈ I, Disjoint f b) (hx : xstar ∈ b)
    (star : (incident (LU L b) xstar).card = 2) (zero : (incident (attached L b) p).card = 0)
    (res : (incident (LU L b \ I) p).card = (outside b).card - 2) :
    ∃ a ∈ LU L b \ I, xstar ∈ a ∧ (a ∩ outside b).card ≤ (outside b).card/2 ∧
      ∃ e ∈ LU L b \ I, p ∈ e ∧ Disjoint e b ∧ Disjoint a e ∧
        ∃ cU : ↥(LU L b \ I) → Fin (n-1),
          (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → cU A ≠ cU B) ∧
          (∃ gamma ∈ forbidden _ cU xstar, gamma ∈ forbidden _ cU p) ∧
          b.card ≤ (univ \ (forbidden _ cU xstar ∪ forbidden _ cU p)).card := by
  classical
  obtain ⟨a,ha,hxa,hsm⟩ := exists_small_trace_at_two L b lin hx star
  have haI : a ∉ I := fun hi => disjoint_left.mp (disI a hi) hxa hx
  let F := LU L b \ I
  have haF : a ∈ F := mem_sdiff.mpr ⟨ha,haI⟩
  obtain ⟨e,he,hpe,heb,hae⟩ := zero_pencil_disjoint L b I lin zero
    (mem_filter.mpr ⟨ha,⟨xstar,mem_inter.mpr ⟨hxa,hx⟩⟩⟩) (by omega)
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hsum
  simp only [card_univ,Fintype.card_fin] at hsum
  let q := (3*(outside b).card)/2
  have hq : q < n-1 := by dsimp [q]; omega
  obtain ⟨initial,proper⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := q) L b hb lin
    db (show 2 ≤ (outside b).card by omega)
    (show 3*(((outside b).card-3)/2)+min 1 (((outside b).card-3)/3)+1 ≤ q by dsimp [q]; omega)
    (show 3*(outside b).card-5+3*min 1 (((outside b).card-2)/2) < 2*q by dsimp [q]; omega)
  let lift (A : F) : LU L b := ⟨A.val,(mem_sdiff.mp A.property).1⟩
  obtain ⟨cU,hproper,hr,hc⟩ := fresh_recolor (F := F) hq (fun A => initial (lift A))
    (fun A B hn hh => proper _ _ (fun h => hn (Subtype.ext (congrArg (fun t : LU L b => t.val) h))) hh)
    haF he hae hxa hpe
  refine ⟨a,haF,hxa,hsm,e,he,hpe,heb,hae,cU,hproper,⟨⟨q,hq⟩,hr,hc⟩,?_⟩
  apply JerryE19.overlap_list_at_special (forbidden F cU xstar) (forbidden F cU p)
    b.card (outside b).card ⟨q,hq⟩ _ _ _ hr hc
  · simp only [Fintype.card_fin]; omega
  · refine (forbidden_bound F cU xstar).trans (le_trans (card_le_card ?_) (db xstar hx))
    exact fun f hf => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩
  · have h := forbidden_bound F cU p
    change (incident F p).card = (outside b).card-2 at res
    omega

/-- With one more zero column than early slots, there is a degree-two row. -/
theorem exists_two_row_of_deficit (b Z : Line n) (dx : Fin n → ℕ)
    (bound : ∀ x ∈ b, dx x ≤ 2) (size : Z.card ≤ b.card)
    (deficit : Z.card = 2*(b.filter fun x => dx x = 0).card +
      (b.filter fun x => dx x = 1).card + 1) :
    ∃ x ∈ b, dx x = 2 := by
  classical
  by_contra! h
  have eq : (b.filter fun x => ¬ dx x = 0) = b.filter fun x => dx x = 1 := by
    ext x
    by_cases hx : x ∈ b
    · have hb := bound x hx
      have hn := h x hx
      simp only [mem_filter,hx,true_and]
      omega
    · simp [hx]
  have hc := card_filter_add_card_filter_not (s := b) (fun x => dx x = 0)
  rw [eq] at hc
  omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.zero_overlap_recolor
#print axioms JerryE19.ExceptionalH2.exists_two_row_of_deficit
