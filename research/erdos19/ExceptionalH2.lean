import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2

/-! Companion to @animeinc's queued R2, PR #182796, and equitable tail in note #969890. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical

abbrev Line (n : ℕ) := Finset (Fin n)
variable {n : ℕ}
abbrev outside (b : Line n) := univ \ b
abbrev LU (L : Finset (Line n)) (b : Line n) :=
  (L.erase b).filter fun e => 2 ≤ (e ∩ outside b).card
abbrev incident (F : Finset (Line n)) (v : Fin n) := F.filter fun e => v ∈ e
abbrev attached (L : Finset (Line n)) (b : Line n) :=
  (LU L b).filter fun e => (e ∩ b).Nonempty
abbrev low (L : Finset (Line n)) (b : Line n) :=
  (outside b).filter fun y => (incident (attached L b) y).card ≤ 1
abbrev W (L : Finset (Line n)) (b : Line n) :=
  (outside b).filter fun y =>
    (incident ((LU L b).filter fun e => Disjoint e b) y).card = (outside b).card - 1

abbrev forbidden (F : Finset (Line n)) {q : ℕ} (c : F → Fin q) (v : Fin n) :=
  (F.attach.filter fun e => v ∈ e.val).image c

private theorem filter_card_le {F H : Finset (Line n)} {y : Fin n} (h : F ⊆ H) :
    (incident F y).card ≤ (incident H y).card :=
  card_le_card (fun _ he => mem_filter.mpr ⟨h (mem_filter.mp he).1, (mem_filter.mp he).2⟩)

private theorem forbidden_le (F : Finset (Line n)) {q : ℕ} (c : F → Fin q) (v : Fin n) :
    (forbidden F c v).card ≤ (incident F v).card := by
  refine card_image_le.trans ?_
  apply card_le_card_of_injOn Subtype.val
  · intro e he
    exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · exact Subtype.val_injective.injOn

/-- The exceptional low columns share an attached line. The construction works
independently of the numerical equality. Set I₀ = {e} in the returned data. -/
theorem exceptional_reservation (L : Finset (Line n)) (b a : Line n)
    (hb : b ∈ L) (hlarge : n ≤ 2 * b.card) (hu : 7 ≤ (outside b).card)
    (hlin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (hdb : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (ha : a ∈ attached L b) (htrace : (a ∩ outside b).card + 3 ≤ n - b.card)
    (hnonempty : (low L b).Nonempty) (hcommon : ∀ y ∈ low L b, y ∈ a) :
    W L b = ∅ ∧ ∃ p ∈ low L b, ∃ e ∈ LU L b, p ∈ e ∧ Disjoint e b ∧
      ∃ cU : ↥(LU L b \ {e}) → Fin (n-1),
        (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → cU A ≠ cU B) ∧
        ∀ x ∈ b, ∀ y ∈ outside b,
          b.card + (if y = p then 1 else 0) ≤
            (univ \ (forbidden _ cU x ∪ forbidden _ cU y)).card +
            (incident (LU L b) x).card := by
  classical
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hsum
  simp only [card_univ, Fintype.card_fin] at hsum
  have hsub : LU L b ⊆ L := fun e he => (mem_erase.mp (mem_filter.mp he).1).2
  have hmin : ∀ e ∈ LU L b, 2 ≤ (e ∩ outside b).card := fun _ he => (mem_filter.mp he).2
  have hpos (y : Fin n) (hy : y ∈ outside b) : (incident (attached L b) y).Nonempty := by
    by_cases hl : (incident (attached L b) y).card ≤ 1
    · exact ⟨a,mem_filter.mpr ⟨ha,hcommon y (mem_filter.mpr ⟨hy,hl⟩)⟩⟩
    · exact card_pos.mp (by omega)
  have bound {f : Line n} (hf : f ∈ LU L b) {y : Fin n} (hy : y ∈ outside b) (hyf : y ∈ f) :
      (incident ((LU L b).erase f) y).card + 2 ≤ (outside b).card := by
    have h := E19ChangLawler.deg_at_u_outside_block_le L b hlin hsub (hsub hf)
      (s := 2) (by decide) hmin (mem_inter.mpr ⟨hyf, hy⟩)
    change (incident ((LU L b).erase f) y).card ≤
      ((outside b).card - (f ∩ outside b).card) / (2-1) at h
    simp only [Nat.reduceSub, Nat.div_one] at h
    have hfc := hmin f hf
    omega
  have base (y : Fin n) (hy : y ∈ outside b) :
      (incident (LU L b) y).card + 1 ≤ (outside b).card := by
    obtain ⟨f,hf⟩ := hpos y hy
    obtain ⟨hf,hyf⟩ := mem_filter.mp hf
    have hfLU := (mem_filter.mp hf).1
    have h := bound hfLU hy hyf
    have heq : incident ((LU L b).erase f) y = (incident (LU L b) y).erase f := by
      ext g; simp [incident, and_assoc, and_left_comm, and_comm]
    rw [heq] at h
    have hc := card_erase_add_one (mem_filter.mpr ⟨hfLU,hyf⟩ : f ∈ incident (LU L b) y)
    change ((incident (LU L b) y).erase f).card + 1 = (incident (LU L b) y).card at hc
    omega
  constructor
  · apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hy,hdegree⟩ := mem_filter.mp hy
    obtain ⟨f,hf⟩ := hpos y hy
    obtain ⟨hf,hyf⟩ := mem_filter.mp hf
    obtain ⟨hfLU,hbmeet⟩ := mem_filter.mp hf
    have hs : ((LU L b).filter fun g => Disjoint g b) ⊆ (LU L b).erase f := by
      intro g hg
      obtain ⟨hLU,hd⟩ := mem_filter.mp hg
      refine mem_erase.mpr ⟨?_,hLU⟩
      rintro rfl
      obtain ⟨v,hv⟩ := hbmeet
      exact disjoint_left.mp hd (mem_inter.mp hv).1 (mem_inter.mp hv).2
    have hle := filter_card_le (y := y) hs
    have h := bound hfLU hy hyf
    omega
  obtain ⟨p,hp⟩ := hnonempty
  obtain ⟨hpU,hpd⟩ := mem_filter.mp hp
  have hpa := hcommon p hp
  have hnsub : ¬ outside b ⊆ a := by
    intro h
    rw [inter_eq_right.mpr h] at htrace
    omega
  obtain ⟨z,hz,hza⟩ := not_subset.mp hnsub
  have huniq (f : Line n) (hf : f ∈ L) (hpf : p ∈ f)
      (hfu : 2 ≤ (f ∩ outside b).card) (hfb : (f ∩ b).Nonempty) : f = a := by
    have hne : f ≠ b := fun h => (mem_sdiff.mp hpU).2 (h ▸ hpf)
    have hf' : f ∈ incident (attached L b) p :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hf⟩,hfu⟩,hfb⟩,hpf⟩
    exact card_le_one.mp hpd f hf' a (mem_filter.mpr ⟨ha,hpa⟩)
  have hpz : p ≠ z := fun eq => hza (eq ▸ hpa)
  obtain ⟨e,heL,hpe,hze⟩ := hcov p z hpz
  have htwo : 2 ≤ (e ∩ outside b).card := one_lt_card.mpr
    ⟨p, mem_inter.mpr ⟨hpe,hpU⟩, z, mem_inter.mpr ⟨hze,hz⟩, hpz⟩
  have heb : e ≠ b := fun eq => (mem_sdiff.mp hpU).2 (eq ▸ hpe)
  have he : e ∈ LU L b := mem_filter.mpr ⟨mem_erase.mpr ⟨heb,heL⟩, htwo⟩
  have hed : Disjoint e b := by
    refine disjoint_left.mpr fun x hxe hxb => ?_
    have eq := huniq e heL hpe htwo ⟨x,mem_inter.mpr ⟨hxe,hxb⟩⟩
    exact hza (eq ▸ hze)
  obtain ⟨c,hc⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := n-1) L b hb hlin
    hdb (show 2 ≤ (outside b).card by omega)
    (show 3 * (((outside b).card - 3) / 2) + min 1 (((outside b).card - 3) / 3) + 1 ≤ n-1 by omega)
    (show 3 * (outside b).card - 5 + 3 * min 1 (((outside b).card - 2) / 2) < 2 * (n-1) by omega)
  let F := LU L b \ {e}
  have subF : F ⊆ LU L b := sdiff_subset
  let lift (A : F) : LU L b := ⟨A.val,subF A.property⟩
  let cU := fun A : F => c (lift A)
  refine ⟨p,hp,e,he,hpe,hed,cU,?_,?_⟩
  · intro A B hne hmeet
    exact hc _ _ (fun h => hne (Subtype.ext (congrArg (fun v : LU L b => v.val) h))) hmeet
  · intro x hx y hy
    change b.card + (if y = p then 1 else 0) ≤
      (univ \ (forbidden F cU x ∪ forbidden F cU y)).card + (incident (LU L b) x).card
    have hrow := (forbidden_le F cU x).trans (filter_card_le subF)
    have hcol := forbidden_le F cU y
    have hsize : Fintype.card (Fin (n-1)) + 1 = b.card + (outside b).card := by
      simp only [Fintype.card_fin]; omega
    have hcards := card_sdiff_add_card_eq_card
      (subset_univ (forbidden F cU x ∪ forbidden F cU y))
    have hUnion := card_union_le (forbidden F cU x) (forbidden F cU y)
    simp only [card_univ] at hcards
    by_cases h : y = p
    · subst y
      have eq : F = (LU L b).erase e := by ext g; simp [F, and_comm]
      have hbnd := bound he hpU hpe
      rw [← eq] at hbnd
      rw [if_pos rfl]
      omega
    · simp only [if_neg h, Nat.add_zero]
      have hbase := base y hy
      have hle := filter_card_le (y := y) subF
      omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.exceptional_reservation
