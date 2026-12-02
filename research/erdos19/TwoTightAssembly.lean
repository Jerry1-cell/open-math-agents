import SpecialIncidence

/-! At most two excess tight zero columns after a single admissible matching. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

abbrev earlyCapacity (L : Finset (Line n)) (b : Line n) :=
  2*(b.filter fun x => (incident (LU L b) x).card=0).card +
    (b.filter fun x => (incident (LU L b) x).card=1).card

abbrev tightZeros (L : Finset (Line n)) (b : Line n) (I : Finset (Line n)) :=
  (ZeroColumns L b).filter fun y => (incident (LU L b \ I) y).card = (outside b).card-2

def DoubleRecolor (L : Finset (Line n)) (b : Line n) (I : Finset (Line n)) : Prop :=
  ∀ x ∈ b, (incident (LU L b) x).card=2 → ∀ p ∈ tightZeros L b I,
    ∀ q ∈ tightZeros L b I, p ≠ q →
      ∃ c : ↥(LU L b \ I) → Fin (n-1),
        (∀ e f, e≠f → (e.val ∩ f.val).Nonempty → c e ≠ c f) ∧
        b.card ≤ (univ \ (forbidden _ c x ∪ forbidden _ c p)).card ∧
        b.card+1 ≤ (univ \ (forbidden _ c x ∪ forbidden _ c q)).card

theorem color_of_at_most_two_extra_tight (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (enough : earlyCapacity L b ≤ (ZeroColumns L b).card)
    (tight : (tightZeros L b I).card ≤ earlyCapacity L b+2)
    (double : DoubleRecolor L b I) (engine : PublishedEquitable n) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let Z := ZeroColumns L b
  let Q := tightZeros L b I
  let C := earlyCapacity L b
  have qz : Q ⊆ Z := filter_subset _ _
  have notTight {y} (yz : y∈Z) (yn : y∉Q) :
      (incident (LU L b \ I) y).card ≤ (outside b).card-3 := by
    obtain ⟨hy,z⟩ := mem_filter.mp yz
    have bnd := lowres y hy (by omega)
    have ne : (incident (LU L b \ I) y).card ≠ (outside b).card-2 :=
      fun h => yn (mem_filter.mpr ⟨yz,h⟩)
    omega
  by_cases small : Q.card ≤ C
  · obtain ⟨T,ht,ts,hc⟩ := exists_subsuperset_card_eq qz small enough
    let S := Z \ T
    have sum := card_sdiff_add_card_eq_card ts
    apply color_of_slack_zeros L b hb large hu sizes lin cov db I subI disI indI lowres S sdiff_subset
    · intro y hy
      exact notTight (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (ht h))
    · change Z.card = C + (Z \ T).card
      omega
    · exact engine
  obtain ⟨T,subT,ct⟩ := exists_subset_card_eq (show C ≤ Q.card by omega)
  let P := Q \ T
  have cp := card_sdiff_add_card_eq_card subT
  change P.card+T.card=Q.card at cp
  have hP : P.card=1 ∨ P.card=2 := by change Q.card ≤ C+2 at tight; omega
  have sz := card_le_card (filter_subset (fun y => (incident (attached L b) y).card=0) (outside b))
  have tot := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card+b.card=_ at tot
  simp only [card_univ,Fintype.card_fin] at tot
  have zlarge : C < Z.card := lt_of_lt_of_le (by omega : C < Q.card) (card_le_card qz)
  obtain ⟨Z',subZ',ctZ'⟩ := exists_subset_card_eq (show C+1 ≤ Z.card by omega)
  obtain ⟨x,hx,sx⟩ := exists_two_row_of_deficit b Z' (fun w => (incident (LU L b) w).card) db
    ((card_le_card subZ').trans (show Z.card ≤ b.card from sz.trans (by omega))) ctZ'
  have pQ : P ⊆ Q := sdiff_subset
  have useRow (idx : Fin n → ℕ) (ib : ∀ y∈P, idx y<P.card)
      (ii : ∀ y∈P, ∀ z∈P, idx y=idx z → y=z)
      (c : ↥(LU L b \ I) → Fin (n-1))
      (proper : ∀ e f, e≠f → (e.val ∩ f.val).Nonempty → c e≠c f)
      (bud : ∀ y∈P, b.card+idx y ≤ (univ \ (forbidden _ c x ∪ forbidden _ c y)).card) :
      ∃ g : ↥L → Fin n, ∀ A B, A≠B → (A.val ∩ B.val).Nonempty → g A≠g B :=
    one_row_incidence L b hb large hu sizes lin cov db I subI disI indI lowres x hx sx T P
      (subT.trans qz) (pQ.trans qz) ct idx ib ii
      (fun _ yz nt np => notTight yz (fun yq => np (mem_sdiff.mpr ⟨yq,nt⟩))) c proper bud engine
  rcases hP with one|two
  · obtain ⟨p,hp⟩ := card_eq_one.mp one
    have hm : p∈P := hp ▸ mem_singleton_self _
    have z := (mem_filter.mp (qz (pQ hm))).2
    have res := (mem_filter.mp (pQ hm)).2
    obtain ⟨_,_,_,_,_,_,_,_,_,c,proper,_,sp⟩ :=
      zero_overlap_recolor L b I x p hb large hu lin db disI hx sx z res
    refine useRow (fun _ => 0) (fun _ _ => by omega) ?_ c proper ?_
    · intro y hy w hw _
      exact (mem_singleton.mp (hp ▸ hy)).trans (mem_singleton.mp (hp ▸ hw)).symm
    · intro y hy
      have yp : y=p := mem_singleton.mp (hp ▸ hy)
      simpa only [yp,Nat.add_zero] using sp
  · obtain ⟨p,q,ne,pair⟩ := card_eq_two.mp two
    have pm : p∈P := pair ▸ mem_insert_self ..
    have qm : q∈P := pair ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨c,proper,lb,ub⟩ := double x hx sx p (pQ pm) q (pQ qm) ne
    let idx (y : Fin n) : ℕ := if y=q then 1 else 0
    refine useRow idx (fun y _ => by dsimp [idx]; split <;> omega) ?_ c proper ?_
    · intro y hy w hw eq
      rw [pair] at hy hw
      simp only [mem_insert,mem_singleton] at hy hw
      rcases hy with yp|yq <;> rcases hw with wp|wq
      · exact yp.trans wp.symm
      · have bad : (0 : ℕ)=1 := by simpa only [yp,wq,idx,if_neg ne,if_pos rfl] using eq
        omega
      · have bad : (1 : ℕ)=0 := by simpa only [yq,wp,idx,if_neg ne,if_pos rfl] using eq
        omega
      · exact yq.trans wq.symm
    · intro y hy
      rw [pair] at hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa [idx,ne] using lb
      · have eq := mem_singleton.mp hy
        simpa [eq,idx] using ub

#print axioms color_of_at_most_two_extra_tight
end JerryE19.ExceptionalH2