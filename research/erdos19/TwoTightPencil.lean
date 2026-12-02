import ZeroOverlap

/-! Counting surviving pencil lines for two tight zeros in Erdős 19. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

theorem pencil_avoid {S : Finset (Line n)} {p : Fin n} (hp : ∀ e ∈ S, p ∈ e)
    (lin : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e ∩ f).card ≤ 1)
    (B : Line n) (hpB : p ∉ B) (extra : Finset (Line n))
    (room : B.card + extra.card < S.card) :
    ∃ e ∈ S, Disjoint B e ∧ e ∉ extra := by
  classical
  let bad := S.filter fun e => ¬ Disjoint B e
  have hit (e : ↥bad) : ∃ t : ↥B, t.val ∈ e.val := by
    have h := (mem_filter.mp e.property).2
    rw [disjoint_left] at h
    push Not at h
    obtain ⟨t,ht,hte⟩ := h
    exact ⟨⟨t,ht⟩,hte⟩
  choose t ht using hit
  have inj : Function.Injective t := by
    intro e f eq
    by_contra hn
    have el := (mem_filter.mp e.property).1
    have fl := (mem_filter.mp f.property).1
    have h := card_le_one.mp (lin _ el _ fl (fun h => hn (Subtype.ext h)))
      p (mem_inter.mpr ⟨hp _ el,hp _ fl⟩) (t e).val (mem_inter.mpr ⟨ht e,eq ▸ ht f⟩)
    exact hpB (h ▸ (t e).property)
  have hc := Fintype.card_le_of_injective t inj
  simp only [Fintype.card_coe] at hc
  have hle := card_union_le bad extra
  obtain ⟨e,he⟩ := sdiff_nonempty_of_card_lt_card (show (bad ∪ extra).card < S.card by omega)
  obtain ⟨heS,hebad⟩ := mem_sdiff.mp he
  refine ⟨e,heS,?_,fun hh => hebad (mem_union_right _ hh)⟩
  by_contra hh
  exact hebad (mem_union_left _ (mem_filter.mpr ⟨heS,hh⟩))

theorem at_most_one_large_pencil {S : Finset (Line n)} {U : Line n} {p : Fin n} (hpU : p ∈ U)
    (lines : ∀ e ∈ S, p ∈ e ∧ e ⊆ U ∧ 2 ≤ e.card)
    (lin : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (e ∩ f).card ≤ 1) (tight : S.card+2 = U.card) :
    (S.filter fun e => 2 < e.card).card ≤ 1 := by
  classical
  let tail (e : Line n) := e.erase p
  have pw : (S : Set (Line n)).PairwiseDisjoint tail := by
    intro e he f hf nef
    apply disjoint_left.mpr
    intro w hwe hwf
    exact (mem_erase.mp hwe).1 (card_le_one.mp (lin e he f hf nef)
      w (mem_inter.mpr ⟨(mem_erase.mp hwe).2,(mem_erase.mp hwf).2⟩)
      p (mem_inter.mpr ⟨(lines e he).1,(lines f hf).1⟩))
  have sub : S.biUnion tail ⊆ U.erase p := by
    intro v hv
    obtain ⟨e,he,ht⟩ := mem_biUnion.mp hv
    exact mem_erase.mpr ⟨(mem_erase.mp ht).1,(lines e he).2.1 (mem_erase.mp ht).2⟩
  have total := card_le_card sub
  rw [card_biUnion pw] at total
  have low : (∑ e ∈ S, (1 + if 2 < e.card then 1 else 0)) ≤ ∑ e ∈ S, (tail e).card := by
    apply sum_le_sum
    intro e he
    have h := card_erase_add_one (lines e he).1
    have hs := (lines e he).2.2
    change 1 + _ ≤ (e.erase p).card
    split_ifs <;> omega
  rw [sum_add_distrib] at low
  simp only [sum_const,smul_eq_mul,mul_one] at low
  simp only [sum_boole,Nat.cast_id] at low
  have hU := card_erase_add_one hpU
  omega

/-- Select the small p-line and two different q-lines with the required exclusions. -/
theorem select_two_tight {U A B : Line n} {P Q : Finset (Line n)} {p q : Fin n}
    (hu : 7 ≤ U.card) (hpU : p ∈ U) (hpq : p ≠ q)
    (pA : p ∉ A) (qA : q ∉ A) (qB : q ∉ B)
    (small : 2*A.card+2 ≤ U.card) (big : B.card+4 ≤ U.card)
    (pencilP : ∀ e ∈ P, p ∈ e ∧ e ⊆ U ∧ 2 ≤ e.card)
    (pencilQ : ∀ e ∈ Q, q ∈ e)
    (linP : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1)
    (linQ : ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → (e ∩ f).card ≤ 1)
    (tightP : P.card+2 = U.card) (tightQ : Q.card+2 = U.card) :
    ∃ e ∈ P, e.card = 2 ∧ q ∉ e ∧ Disjoint A e ∧
      ∃ f ∈ Q, Disjoint A f ∧ Disjoint e f ∧ ∃ g ∈ Q, Disjoint B g ∧ f ≠ g := by
  classical
  have hbad := at_most_one_large_pencil hpU pencilP linP tightP
  have hpBan : p ∉ insert q A := fun h => (mem_insert.mp h).elim hpq pA
  have hcard := card_insert_le q A
  obtain ⟨e,he,dis,esmall⟩ := pencil_avoid (fun t ht => (pencilP t ht).1) linP
    (insert q A) hpBan (P.filter fun t => 2 < t.card) (by omega)
  have e2 : e.card = 2 := by
    have hn : ¬ 2 < e.card := fun h => esmall (mem_filter.mpr ⟨he,h⟩)
    have hl := (pencilP e he).2.2
    omega
  have qe := disjoint_left.mp dis (mem_insert_self q A)
  have da : Disjoint A e := disjoint_left.mpr fun _ ha => disjoint_left.mp dis (mem_insert_of_mem ha)
  have qban : q ∉ A ∪ e := fun h => (mem_union.mp h).elim qA qe
  have hsize := card_union_le A e
  obtain ⟨f,hf,df,_⟩ := pencil_avoid pencilQ linQ (A ∪ e) qban ∅ (by simp only [card_empty]; omega)
  obtain ⟨g,hg,dg,hfg⟩ := pencil_avoid pencilQ linQ B qB {f} (by simp only [card_singleton]; omega)
  exact ⟨e,he,e2,qe,da,f,hf,disjoint_left.mpr (fun _ h => disjoint_left.mp df (mem_union_left _ h)),
    disjoint_left.mpr (fun _ h => disjoint_left.mp df (mem_union_right _ h)),g,hg,dg,
    fun eq => hfg (mem_singleton.mpr eq.symm)⟩

/-- The two disjoint color classes to repaint. -/
structure TwoMarks (F : Finset (Line n)) (x p q : Fin n) where
  first : Finset (Line n)
  second : Finset (Line n)
  sub₁ : first ⊆ F
  sub₂ : second ⊆ F
  different : Disjoint first second
  independent₁ : ∀ a ∈ first, ∀ e ∈ first, a ≠ e → Disjoint a e
  independent₂ : ∀ a ∈ second, ∀ e ∈ second, a ≠ e → Disjoint a e
  first_x : ∃ a ∈ first, x ∈ a
  first_p : ∃ e ∈ first, p ∈ e
  first_q : ∃ f ∈ first, q ∈ f
  second_x : ∃ b ∈ second, x ∈ b
  second_q : ∃ g ∈ second, q ∈ g

theorem two_tight_marks (L : Finset (Line n)) (b : Line n) (I : Finset (Line n))
    (x p q : Fin n) (hu : 7 ≤ (outside b).card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (disI : ∀ f ∈ I, Disjoint f b) (hx : x ∈ b) (hp : p ∈ outside b) (hq : q ∈ outside b)
    (hpq : p ≠ q) (star : (incident (LU L b) x).card = 2)
    (zp : (incident (attached L b) p).card = 0) (zq : (incident (attached L b) q).card = 0)
    (rp : (incident (LU L b \ I) p).card = (outside b).card - 2)
    (rq : (incident (LU L b \ I) q).card = (outside b).card - 2) :
    Nonempty (TwoMarks (LU L b \ I) x p q) := by
  classical
  let U := outside b
  let F := LU L b \ I
  have hL {s : Line n} (hs : s ∈ LU L b) := (mem_erase.mp (mem_filter.mp hs).1).2
  have no {s : Line n} (hs : s ∈ LU L b) {v : Fin n} (hv : (incident (attached L b) v).card = 0)
      (hvs : v ∈ s) : Disjoint s b := by
    apply disjoint_left.mpr
    intro t hts htb
    have hpos := card_pos.mpr (show (incident (attached L b) v).Nonempty from
      ⟨s,mem_filter.mpr ⟨mem_filter.mpr ⟨hs,⟨t,mem_inter.mpr ⟨hts,htb⟩⟩⟩,hvs⟩⟩)
    omega
  have pen (v : Fin n) (zero : (incident (attached L b) v).card = 0) {s : Line n}
      (hs : s ∈ incident F v) : v ∈ s ∧ s ⊆ U ∧ 2 ≤ s.card := by
    obtain ⟨hF,hvs⟩ := mem_filter.mp hs
    have hLU := (mem_sdiff.mp hF).1
    have hd := no hLU zero hvs
    exact ⟨hvs,fun t ht => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd ht⟩,
      (mem_filter.mp hLU).2.trans (card_le_card inter_subset_left)⟩
  have plin (v : Fin n) {s : Line n} (hs : s ∈ incident F v) : s ∈ L :=
    hL (mem_sdiff.mp (mem_filter.mp hs).1).1
  obtain ⟨s,hs,t,ht,hst⟩ := one_lt_card.mp (show 1 < (incident (LU L b) x).card by omega)
  wlog order : (s ∩ U).card ≤ (t ∩ U).card generalizing s t
  · exact this t ht s hs hst.symm (Nat.le_of_not_ge order)
  obtain ⟨hs,hxs⟩ := mem_filter.mp hs
  obtain ⟨ht,hxt⟩ := mem_filter.mp ht
  have avoid {v : Fin n} (zero : (incident (attached L b) v).card = 0)
      {r : Line n} (hr : r ∈ LU L b) (hxr : x ∈ r) : v ∉ r :=
    fun hvr => disjoint_left.mp (no hr zero hvr) hxr hx
  have ps := avoid zp hs hxs
  have qs := avoid zq hs hxs
  have pt := avoid zp ht hxt
  have qt := avoid zq ht hxt
  have sep : Disjoint (s ∩ U) (t ∩ U) := by
    refine disjoint_left.mpr fun v hvs hvt => ?_
    have eq := card_le_one.mp (lin s (hL hs) t (hL ht) hst) v
      (mem_inter.mpr ⟨(mem_inter.mp hvs).1,(mem_inter.mp hvt).1⟩) x (mem_inter.mpr ⟨hxs,hxt⟩)
    exact (mem_sdiff.mp (mem_inter.mp hvs).2).2 (eq ▸ hx)
  have sub : (s ∩ U) ∪ (t ∩ U) ⊆ U \ {p,q} := by
    intro v hv
    rcases mem_union.mp hv with hs | ht
    · exact mem_sdiff.mpr ⟨(mem_inter.mp hs).2,by
        simp only [mem_insert,mem_singleton]
        exact fun h => h.elim (fun eq => ps (eq ▸ (mem_inter.mp hs).1)) (fun eq => qs (eq ▸ (mem_inter.mp hs).1))⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp ht).2,by
        simp only [mem_insert,mem_singleton]
        exact fun h => h.elim (fun eq => pt (eq ▸ (mem_inter.mp ht).1)) (fun eq => qt (eq ▸ (mem_inter.mp ht).1))⟩
  have pairU : ({p,q} : Line n) ⊆ U := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · rw [h]; exact hp
    · rw [mem_singleton.mp h]; exact hq
  have count := card_le_card sub
  rw [card_union_of_disjoint sep] at count
  have hsum := card_sdiff_add_card_eq_card pairU
  rw [card_pair hpq] at hsum
  have s2 : 2 ≤ (s ∩ U).card := (mem_filter.mp hs).2
  have pcount : (incident F p).card + 2 = U.card := by change (incident F p).card = U.card-2 at rp; change 7 ≤ U.card at hu; omega
  have qcount : (incident F q).card + 2 = U.card := by change (incident F q).card = U.card-2 at rq; change 7 ≤ U.card at hu; omega
  obtain ⟨e,he,_,qe,se,f,hf,sf,ef,g,hg,tg,hfg⟩ :=
    select_two_tight (U := U) (A := s ∩ U) (B := t ∩ U) hu hp hpq
      (fun h => ps (mem_inter.mp h).1) (fun h => qs (mem_inter.mp h).1) (fun h => qt (mem_inter.mp h).1)
      (by omega) (by omega) (fun r h => pen p zp h) (fun r h => (pen q zq h).1)
      (fun r hr l hl => lin r (plin p hr) l (plin p hl))
      (fun r hr l hl => lin r (plin q hr) l (plin q hl)) pcount qcount
  have liftDis {a e : Line n} (subU : e ⊆ U) (hd : Disjoint (a ∩ U) e) : Disjoint a e :=
    disjoint_left.mpr fun v hva hve => disjoint_left.mp hd (mem_inter.mpr ⟨hva,subU hve⟩) hve
  have dse := liftDis (pen p zp he).2.1 se
  have dsf := liftDis (pen q zq hf).2.1 sf
  have dtg := liftDis (pen q zq hg).2.1 tg
  have hxe : x ∉ e := fun h => (mem_sdiff.mp ((pen p zp he).2.1 h)).2 hx
  have hxf : x ∉ f := fun h => (mem_sdiff.mp ((pen q zq hf).2.1 h)).2 hx
  have hxg : x ∉ g := fun h => (mem_sdiff.mp ((pen q zq hg).2.1 h)).2 hx
  have hsf : s ∈ F := mem_sdiff.mpr ⟨hs,fun h => disjoint_left.mp (disI s h) hxs hx⟩
  have htf : t ∈ F := mem_sdiff.mpr ⟨ht,fun h => disjoint_left.mp (disI t h) hxt hx⟩
  have hef := (mem_filter.mp he).1
  have hff := (mem_filter.mp hf).1
  have hgf := (mem_filter.mp hg).1
  have peg := (pen p zp he).1
  have qff := (pen q zq hf).1
  have qgg := (pen q zq hg).1
  refine ⟨⟨{s,e,f},{t,g},?_,?_,?_,?_,?_,
    ⟨s,by simp,hxs⟩,⟨e,by simp,peg⟩,⟨f,by simp,qff⟩,⟨t,by simp,hxt⟩,⟨g,by simp,qgg⟩⟩⟩
  · intro r hr; simp only [mem_insert,mem_singleton] at hr; rcases hr with rfl|rfl|rfl <;> assumption
  · intro r hr; simp only [mem_insert,mem_singleton] at hr; rcases hr with rfl|rfl <;> assumption
  · apply disjoint_left.mpr
    intro r hr hr'
    simp only [mem_insert,mem_singleton] at hr hr'
    rcases hr with rfl|rfl|rfl <;> rcases hr' with eq|eq <;> grind
  · intro r hr v hv ne
    simp only [mem_insert,mem_singleton] at hr hv
    rcases hr with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | contradiction | assumption | exact Disjoint.symm (by assumption)
  · intro r hr v hv ne
    simp only [mem_insert,mem_singleton] at hr hv
    rcases hr with rfl|rfl <;> rcases hv with rfl|rfl <;> first | contradiction | assumption | exact Disjoint.symm (by assumption)

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.two_tight_marks
