import TwoTightPencil

/-! A one-row, two-column overlap certificate for queued Erdős 19 H2. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

theorem repaint_two {F : Finset (Line n)} {x p q : Fin n} (marks : TwoMarks F x p q)
    {N K : ℕ} (room : N+1 < K) (c : ↥F → Fin N)
    (proper : ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ u : ↥F → Fin K, (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → u A ≠ u B) ∧
      1 ≤ (forbidden F u x ∩ forbidden F u p).card ∧
      2 ≤ (forbidden F u x ∩ forbidden F u q).card := by
  classical
  let c₁ : Fin K := ⟨N,by omega⟩
  let c₂ : Fin K := ⟨N+1,room⟩
  let u (A : ↥F) : Fin K := if A.val ∈ marks.first then c₁ else
    if A.val ∈ marks.second then c₂ else ⟨(c A).val,by have h := (c A).isLt; omega⟩
  have first (A : ↥F) : u A = c₁ ↔ A.val ∈ marks.first := by
    by_cases h : A.val ∈ marks.first
    · simp [u,h]
    · simp only [u,h,if_false,iff_false]
      split_ifs <;> intro eq <;> have v := congrArg Fin.val eq <;>
        dsimp [c₁,c₂] at v <;> have hl := (c A).isLt <;> omega
  have second (A : ↥F) : u A = c₂ ↔ A.val ∈ marks.second := by
    by_cases h : A.val ∈ marks.first
    · have hn := disjoint_left.mp marks.different h
      simp only [u,h,if_true,hn,iff_false]
      intro eq; have v := congrArg Fin.val eq; dsimp [c₁,c₂] at v; omega
    · by_cases hs : A.val ∈ marks.second
      · simp [u,h,hs]
      · simp only [u,h,hs,if_false,iff_false]
        intro eq; have v := congrArg Fin.val eq; dsimp [c₂] at v; have hl := (c A).isLt; omega
  have mem {v : Fin n} {a : Line n} (ha : a ∈ F) (hv : v ∈ a) :
      u ⟨a,ha⟩ ∈ forbidden F u v :=
    mem_image.mpr ⟨⟨a,ha⟩,mem_filter.mpr ⟨mem_attach ..,hv⟩,rfl⟩
  have mem₁ {v : Fin n} (h : ∃ a ∈ marks.first, v ∈ a) : c₁ ∈ forbidden F u v := by
    obtain ⟨a,ha,hv⟩ := h
    exact (first ⟨a,marks.sub₁ ha⟩).mpr ha ▸ mem (marks.sub₁ ha) hv
  have mem₂ {v : Fin n} (h : ∃ a ∈ marks.second, v ∈ a) : c₂ ∈ forbidden F u v := by
    obtain ⟨a,ha,hv⟩ := h
    exact (second ⟨a,marks.sub₂ ha⟩).mpr ha ▸ mem (marks.sub₂ ha) hv
  refine ⟨u,?_,card_pos.mpr ⟨c₁,mem_inter.mpr ⟨mem₁ marks.first_x,mem₁ marks.first_p⟩⟩,
    one_lt_card.mpr ⟨c₁,mem_inter.mpr ⟨mem₁ marks.first_x,mem₁ marks.first_q⟩,
      c₂,mem_inter.mpr ⟨mem₂ marks.second_x,mem₂ marks.second_q⟩,?_⟩⟩
  · intro A B hn meet eq
    obtain ⟨v,hv⟩ := meet
    have neq : A.val ≠ B.val := fun h => hn (Subtype.ext h)
    by_cases ha : A.val ∈ marks.first
    · have hb := (first B).mp (eq.symm.trans ((first A).mpr ha))
      exact disjoint_left.mp (marks.independent₁ _ ha _ hb neq) (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · by_cases hs : A.val ∈ marks.second
      · have hb := (second B).mp (eq.symm.trans ((second A).mpr hs))
        exact disjoint_left.mp (marks.independent₂ _ hs _ hb neq) (mem_inter.mp hv).1 (mem_inter.mp hv).2
      · have hb : B.val ∉ marks.first := fun h => ha ((first A).mp (eq.trans ((first B).mpr h)))
        have ht : B.val ∉ marks.second := fun h => hs ((second A).mp (eq.trans ((second B).mpr h)))
        have val := congrArg Fin.val eq
        simp only [u,ha,hs,hb,ht,if_false] at val
        exact proper A B hn ⟨v,hv⟩ (Fin.ext val)
  · intro eq; have v := congrArg Fin.val eq; dsimp [c₁,c₂] at v; omega

/-- Two fresh colors improve two actual cross-edge lists by one and two at the
same degree-two row. I may be any family of lines disjoint from the base. -/
theorem two_tight_recolor (L : Finset (Line n)) (b : Line n) (I : Finset (Line n))
    (x p q : Fin n) (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (db : ∀ v ∈ b, (incident (LU L b) v).card ≤ 2)
    (disI : ∀ f ∈ I, Disjoint f b) (hx : x ∈ b) (hp : p ∈ outside b) (hq : q ∈ outside b)
    (hpq : p ≠ q) (star : (incident (LU L b) x).card = 2)
    (zp : (incident (attached L b) p).card = 0) (zq : (incident (attached L b) q).card = 0)
    (rp : (incident (LU L b \ I) p).card = (outside b).card - 2)
    (rq : (incident (LU L b \ I) q).card = (outside b).card - 2) :
    ∃ cU : ↥(LU L b \ I) → Fin (n-1),
      (∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → cU A ≠ cU B) ∧
      b.card ≤ (univ \ (forbidden _ cU x ∪ forbidden _ cU p)).card ∧
      b.card+1 ≤ (univ \ (forbidden _ cU x ∪ forbidden _ cU q)).card := by
  classical
  obtain ⟨marks⟩ := two_tight_marks L b I x p q hu lin disI hx hp hq hpq star zp zq rp rq
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hsum
  simp only [card_univ,Fintype.card_fin] at hsum
  let N := (3*(outside b).card)/2
  have room : N+1 < n-1 := by dsimp [N]; omega
  obtain ⟨initial,proper⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := N) L b hb lin
    db (show 2 ≤ (outside b).card by omega)
    (show 3*(((outside b).card-3)/2)+min 1 (((outside b).card-3)/3)+1 ≤ N by dsimp [N]; omega)
    (show 3*(outside b).card-5+3*min 1 (((outside b).card-2)/2) < 2*N by dsimp [N]; omega)
  let F := LU L b \ I
  let lift (A : F) : LU L b := ⟨A.val,(mem_sdiff.mp A.property).1⟩
  obtain ⟨c,hc,hp',hq'⟩ := repaint_two marks room (fun A => initial (lift A))
    (fun A B hn h => proper _ _ (fun eq => hn (Subtype.ext (congrArg (fun t : LU L b => t.val) eq))) h)
  have bound (v : Fin n) : (forbidden F c v).card ≤ (incident F v).card := by
    refine card_image_le.trans ?_
    exact card_le_card_of_injOn Subtype.val
      (fun e he => mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩) Subtype.val_injective.injOn
  have row : (forbidden F c x).card ≤ 2 := by
    refine (bound x).trans (le_trans (card_le_card ?_) (db x hx))
    exact fun t ht => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
  have budget (v : Fin n) (d : ℕ) (rv : (incident F v).card = (outside b).card-2)
      (overlap : d ≤ (forbidden F c x ∩ forbidden F c v).card) :
      b.card + d ≤ (univ \ (forbidden F c x ∪ forbidden F c v)).card + 1 := by
    have bv := bound v
    have total := card_sdiff_add_card_eq_card (subset_univ (forbidden F c x ∪ forbidden F c v))
    simp only [card_univ,Fintype.card_fin] at total
    have inter := card_union_add_card_inter (forbidden F c x) (forbidden F c v)
    omega
  have b₁ := budget p 1 rp hp'
  have b₂ := budget q 2 rq hq'
  refine ⟨c,hc,?_,?_⟩
  · change b.card ≤ (univ \ (forbidden F c x ∪ forbidden F c p)).card
    omega
  · change b.card+1 ≤ (univ \ (forbidden F c x ∪ forbidden F c q)).card
    omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.two_tight_recolor
