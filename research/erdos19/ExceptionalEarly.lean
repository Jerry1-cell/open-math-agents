import ExceptionalH2

/-! The early edges for @animeinc's exceptional equality case in Erdős 19. -/

namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

abbrev cross (L : Finset (Line n)) (b : Line n) :=
  (b ×ˢ outside b).filter fun q => ({q.1,q.2} : Line n) ∈ L

theorem meet_unique {L : Finset (Line n)}
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    {f g : Line n} (hf : f ∈ L) (hg : g ∈ L) (hne : f ≠ g) {x z : Fin n}
    (hxf : x ∈ f) (hxg : x ∈ g) (hzf : z ∈ f) (hzg : z ∈ g) : x = z :=
  card_le_one.mp (lin f hf g hg hne) x (mem_inter.mpr ⟨hxf,hxg⟩) z (mem_inter.mpr ⟨hzf,hzg⟩)

theorem pair_or_attached {L : Finset (Line n)} {b : Line n} (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    {x y : Fin n} (hx : x ∈ b) (hy : y ∈ outside b) :
    ({x,y} : Line n) ∈ L ∨ ∃ f ∈ attached L b, x ∈ f ∧ y ∈ f := by
  have hyb := (mem_sdiff.mp hy).2
  obtain ⟨f,hf,hxf,hyf⟩ := cov x y (fun eq => hyb (eq ▸ hx))
  have hne : f ≠ b := fun eq => hyb (eq ▸ hyf)
  by_cases h2 : 2 ≤ (f ∩ outside b).card
  · exact Or.inr ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hf⟩,h2⟩,
      ⟨x,mem_inter.mpr ⟨hxf,hx⟩⟩⟩,hxf,hyf⟩
  · have eq : f = {x,y} := by
      ext z
      constructor
      · intro hz
        by_cases hzb : z ∈ b
        · simp [meet_unique lin hf hb hne hz hzb hxf hx]
        · have hle : (f ∩ outside b).card ≤ 1 := by omega
          have hzy := card_le_one.mp hle z (mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨mem_univ _,hzb⟩⟩)
            y (mem_inter.mpr ⟨hyf,hy⟩)
          simp [hzy]
      · simp only [mem_insert,mem_singleton]
        rintro (rfl | rfl) <;> assumption
    exact Or.inl (eq ▸ hf)

abbrev slots (b : Line n) (d : Fin n → ℕ) : Finset (Fin n × ℕ) :=
  ((b.filter fun x => d x = 0) ×ˢ {0,1}) ∪ ((b.filter fun x => d x = 1) ×ˢ {1})

private theorem slot_iff (b : Line n) (d : Fin n → ℕ) (x : Fin n) (i : ℕ) :
    (x,i) ∈ slots b d ↔ x ∈ b ∧ d x ≤ i ∧ i < 2 := by
  by_cases hx : x ∈ b
  · simp [slots,hx]; omega
  · simp [slots,hx]

private theorem card_slots (b : Line n) (d : Fin n → ℕ) :
    (slots b d).card = 2*(b.filter fun x => d x = 0).card + (b.filter fun x => d x = 1).card := by
  unfold slots
  rw [card_union_of_disjoint]
  · simp [Nat.mul_comm]
  · apply disjoint_left.mpr
    rintro ⟨x,i⟩ h h'
    simp at h h'
    omega

/-- The bijection supplies one ordinary pair per early slot, including the
exceptional row's unique slot at z outside a. Its image is exactly the target
columns: all old low points except p, and z. -/
theorem exceptional_slot_bijection (L : Finset (Line n)) (b a : Line n)
    (xstar p : Fin n) (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (ha : a ∈ attached L b) (hxb : xstar ∈ b) (hxa : xstar ∈ a)
    (hstar : (incident (LU L b) xstar).card = 1)
    (htrace : (a ∩ outside b).card + 3 ≤ n - b.card)
    (hp : p ∈ low L b) (common : ∀ y ∈ low L b, y ∈ a)
    (cap : (low L b).card = 2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card) :
    ∃ z ∈ outside b, z ∉ a ∧
      ∃ m : ↥(insert z ((low L b).erase p)) ≃
        ↥(slots b fun x => (incident (LU L b) x).card),
        (∀ y, ((m y).val.1,y.val) ∈ cross L b) ∧
        (∀ y, y.val = z ↔ (m y).val.1 = xstar) := by
  classical
  let d := fun x => (incident (LU L b) x).card
  have haLU := (mem_filter.mp ha).1
  have haE := mem_erase.mp (mem_filter.mp haLU).1
  have hUcard := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hUcard
  simp only [card_univ,Fintype.card_fin] at hUcard
  have hn : ¬ outside b ⊆ a := by
    intro h
    rw [inter_eq_right.mpr h] at htrace
    omega
  obtain ⟨z,hz,hza⟩ := not_subset.mp hn
  have hzT : z ∉ low L b := fun h => hza (common z h)
  let D := insert z ((low L b).erase p)
  let S := slots b d
  have hzD : z ∈ D := mem_insert_self ..
  have hcap : Fintype.card ↥D = Fintype.card ↥S := by
    simp only [Fintype.card_coe]
    dsimp only [D,S]
    rw [card_insert_of_notMem (fun h => hzT (mem_erase.mp h).2),card_erase_add_one hp,card_slots]
    exact cap
  let m₀ : ↥D ≃ ↥S := Fintype.equivOfCardEq hcap
  let zD : ↥D := ⟨z,hzD⟩
  let star : ↥S := ⟨(xstar,1),(slot_iff ..).mpr ⟨hxb,hstar.le,by decide⟩⟩
  let m := m₀.trans (Equiv.swap (m₀ zD) star)
  have hm : m zD = star := Equiv.swap_apply_left ..
  have htarget (y : ↥D) : y.val = z ↔ (m y).val.1 = xstar := by
    constructor
    · intro h
      have h' : y = zD := Subtype.ext h
      exact congrArg (fun s : ↥S => s.val.1) (h' ▸ hm)
    · intro h
      have hj : d (m y).val.1 ≤ (m y).val.2 ∧ (m y).val.2 < 2 :=
        ((slot_iff b d _ _).mp (m y).property).2
      have hdx : d xstar = 1 := hstar
      rw [h,hdx] at hj
      have hindex : (m y).val.2 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hj.2) hj.1
      have he : m y = star := Subtype.ext (Prod.ext h hindex)
      exact congrArg Subtype.val (m.injective (he.trans hm.symm))
  refine ⟨z,hz,hza,m,?_,htarget⟩
  intro y
  let x := (m y).val.1
  have hx : x ∈ b := ((slot_iff ..).mp (m y).property).1
  have hlow : y.val ≠ z → y.val ∈ low L b := by
    intro h
    rcases mem_insert.mp y.property with hy | hy
    · exact False.elim (h hy)
    · exact (mem_erase.mp hy).2
  have hyU : y.val ∈ outside b := by
    by_cases hy : y.val = z
    · rw [hy]; exact hz
    · exact (mem_filter.mp (hlow hy)).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,hyU⟩,?_⟩
  apply (pair_or_attached hb lin cov hx hyU).resolve_right
  rintro ⟨f,hf,hxf,hyf⟩
  by_cases hy : y.val = z
  · have hsx : x = xstar := (htarget y).mp hy
    have hf' : f ∈ incident (LU L b) xstar :=
      mem_filter.mpr ⟨(mem_filter.mp hf).1,hsx ▸ hxf⟩
    have eq := card_le_one.mp hstar.le f hf' a (mem_filter.mpr ⟨haLU,hxa⟩)
    exact hza (hy ▸ eq ▸ hyf)
  · have ht := hlow hy
    have eq := card_le_one.mp (mem_filter.mp ht).2 f (mem_filter.mpr ⟨hf,hyf⟩)
      a (mem_filter.mpr ⟨ha,common _ ht⟩)
    have hxx := meet_unique lin haE.2 hb haE.1 (eq ▸ hxf) hx hxa hxb
    exact hy ((htarget y).mpr hxx)

/-- Turn the checked incidence bijection into the actual early edge set and labels.
The input is exactly the witness returned by exceptional_slot_bijection. -/
theorem early_edges_of_slot_bijection (L : Finset (Line n)) (b D : Line n) (d : Fin n → ℕ)
    (m : ↥D ≃ ↥(slots b d)) (adj : ∀ y, ((m y).val.1,y.val) ∈ cross L b) :
    ∃ E01 ⊆ cross L b, ∃ phi : Fin n × Fin n → ℕ,
      (∀ e ∈ E01, d e.1 ≤ phi e ∧ phi e < 2) ∧
      (∀ e ∈ E01, ∀ f ∈ E01, e.1 = f.1 → phi e = phi f → e = f) ∧
      (∀ x ∈ b, ((E01.filter fun e => e.1 = x).image phi) = Ico (d x) 2) ∧
      (∀ y, (E01.filter fun e => e.2 = y).card = if y ∈ D then 1 else 0) ∧
      (∀ y : ↥D, ((m y).val.1,y.val) ∈ E01) := by
  classical
  -- The edge and rank encoding follows Worker 1's equality_early_edges.
  let edge (y : ↥D) := ((m y).val.1,y.val)
  let E01 := univ.image edge
  let phi (e : Fin n × Fin n) := if h : e.2 ∈ D then (m ⟨e.2,h⟩).val.2 else 2
  have rank (y : ↥D) : phi (edge y) = (m y).val.2 := by simp [phi,edge,y.property]
  have he (y : ↥D) : edge y ∈ E01 := mem_image.mpr ⟨y,mem_univ _,rfl⟩
  refine ⟨E01,?_,phi,?_,?_,?_,?_,he⟩
  · rintro e h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact adj y
  · rintro e h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    rw [rank]
    exact ((slot_iff ..).mp (m y).property).2
  · intro e h f hf hr hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    obtain ⟨z,_,rfl⟩ := mem_image.mp hf
    rw [rank,rank] at hv
    exact congrArg edge (m.injective (Subtype.ext (Prod.ext hr hv)))
  · intro x hx
    ext i
    constructor
    · intro hi
      obtain ⟨e,hh,rfl⟩ := mem_image.mp hi
      obtain ⟨hE,hr⟩ := mem_filter.mp hh
      obtain ⟨y,_,rfl⟩ := mem_image.mp hE
      rw [rank,←hr]
      exact mem_Ico.mpr ((slot_iff ..).mp (m y).property).2
    · intro hi
      let s : ↥(slots b d) := ⟨(x,i),(slot_iff ..).mpr ⟨hx,mem_Ico.mp hi⟩⟩
      let y := m.symm s
      have hs : m y = s := m.apply_symm_apply s
      exact mem_image.mpr ⟨edge y,mem_filter.mpr
        ⟨he y,congrArg (fun t : ↥(slots b d) => t.val.1) hs⟩,
        (rank y).trans (congrArg (fun t : ↥(slots b d) => t.val.2) hs)⟩
  · intro y
    by_cases hy : y ∈ D
    · let a : ↥D := ⟨y,hy⟩
      have eq : (E01.filter fun e => e.2 = y) = {edge a} := by
        ext e
        constructor
        · intro hh
          obtain ⟨hE,hc⟩ := mem_filter.mp hh
          obtain ⟨z,_,rfl⟩ := mem_image.mp hE
          exact mem_singleton.mpr (congrArg edge (Subtype.ext hc : z = a))
        · intro hh
          obtain rfl := mem_singleton.mp hh
          exact mem_filter.mpr ⟨he a,rfl⟩
      simp [eq,hy]
    · have eq : (E01.filter fun e => e.2 = y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e hh
        obtain ⟨hh,hc⟩ := mem_filter.mp hh
        obtain ⟨z,_,rfl⟩ := mem_image.mp hh
        exact hy (hc ▸ z.property)
      simp [eq,hy]

/-- Complete row slot usage leaves at most u−2 residual edges at every row. -/
theorem residual_row_bound (L : Finset (Line n)) (b : Line n)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (E : Finset (Fin n × Fin n)) (sub : E ⊆ cross L b) (phi : Fin n × Fin n → ℕ)
    (rows : ∀ x ∈ b, ((E.filter fun e => e.1 = x).image phi) =
      Ico (incident (LU L b) x).card 2) :
    ∀ x ∈ b, (((cross L b \ E).filter fun e => e.1 = x)).card ≤ (outside b).card - 2 := by
  classical
  intro x hx
  let R := (cross L b \ E).filter fun e => e.1 = x
  let N := R.image Prod.snd
  have memN {y} : y ∈ N ↔ (x,y) ∈ cross L b \ E := by
    constructor
    · intro h
      obtain ⟨⟨v,w⟩,hr,rfl⟩ := mem_image.mp h
      change (v,w) ∈ (cross L b \ E).filter (fun e => e.1 = x) at hr
      have hv : v = x := (mem_filter.mp hr).2
      exact hv ▸ (mem_filter.mp hr).1
    · intro h
      exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have proj : Set.InjOn (fun e : Fin n × Fin n => e.2) (↑R : Set (Fin n × Fin n)) := by
    intro e he f hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h
  have hcard : N.card = R.card := card_image_of_injOn proj
  have hsub : N ⊆ outside b := fun _ h =>
    (mem_product.mp (mem_filter.mp (mem_sdiff.mp (memN.mp h)).1).1).2
  have ht := card_sdiff_add_card_eq_card hsub
  suffices h : 2 ≤ (outside b \ N).card by change R.card ≤ _; omega
  by_cases hzero : (incident (LU L b) x).card = 0
  · have pick (i : ℕ) (hi : i < 2) : ∃ y ∈ outside b \ N, phi (x,y) = i := by
      have hm : i ∈ (E.filter fun e => e.1 = x).image phi := by
        rw [rows x hx,hzero]
        exact mem_Ico.mpr ⟨Nat.zero_le _,hi⟩
      obtain ⟨⟨v,y⟩,he,hphi⟩ := mem_image.mp hm
      obtain ⟨he,eq⟩ := mem_filter.mp he
      change v = x at eq
      subst v
      have hy := (mem_product.mp (mem_filter.mp (sub he)).1).2
      exact ⟨y,mem_sdiff.mpr ⟨hy,fun hh => (mem_sdiff.mp (memN.mp hh)).2 he⟩,hphi⟩
    obtain ⟨s,hs,hs0⟩ := pick 0 (by decide)
    obtain ⟨t,ht',ht1⟩ := pick 1 (by decide)
    exact one_lt_card.mpr ⟨s,hs,t,ht',by rintro rfl; omega⟩
  · obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
    obtain ⟨hf,hxf⟩ := mem_filter.mp hf
    have hfL := (mem_erase.mp (mem_filter.mp hf).1).2
    have hmin := (mem_filter.mp hf).2
    refine hmin.trans (card_le_card ?_)
    intro y hyt
    obtain ⟨hyf,hy⟩ := mem_inter.mp hyt
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro hyN
    have hxy := (mem_filter.mp (mem_sdiff.mp (memN.mp hyN)).1).2
    have hxyn : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
    have hfy : f = {x,y} := by
      by_contra hne
      exact hxyn (meet_unique lin hfL hxy hne hxf (by simp) hyf (by simp))
    have hsmall : f ∩ outside b ⊆ {y} := by
      intro w hw
      obtain ⟨hwf,hwu⟩ := mem_inter.mp hw
      rw [hfy] at hwf
      rcases mem_insert.mp hwf with hw | hw
      · exact False.elim ((mem_sdiff.mp hwu).2 (hw ▸ hx))
      · exact hw
    have hc := card_le_card hsmall
    rw [card_singleton] at hc
    omega

/-- Drop-in E01 data for the column p chosen by exceptional_reservation.
It yields both initial prefix inequalities and the residual degree bound. -/
theorem exceptional_E01 (L : Finset (Line n)) (b a : Line n)
    (xstar p : Fin n) (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (ha : a ∈ attached L b) (hxb : xstar ∈ b) (hxa : xstar ∈ a)
    (hstar : (incident (LU L b) xstar).card = 1)
    (htrace : (a ∩ outside b).card + 3 ≤ n - b.card)
    (hp : p ∈ low L b) (common : ∀ y ∈ low L b, y ∈ a)
    (cap : (low L b).card = 2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card) :
    ∃ z ∈ outside b, z ∉ a ∧ ∃ E01 ⊆ cross L b, ∃ phi : Fin n × Fin n → ℕ,
      (xstar,z) ∈ E01 ∧
      (∀ e ∈ E01, (incident (LU L b) e.1).card ≤ phi e ∧ phi e < 2) ∧
      (∀ e ∈ E01, ∀ f ∈ E01, e.1 = f.1 → phi e = phi f → e = f) ∧
      (∀ x ∈ b, ((E01.filter fun e => e.1 = x).image phi) =
        Ico (incident (LU L b) x).card 2) ∧
      (∀ y, (E01.filter fun e => e.2 = y).card =
        if y ∈ insert z ((low L b).erase p) then 1 else 0) ∧
      (∀ x ∈ b, ((cross L b \ E01).filter fun e => e.1 = x).card ≤ (outside b).card - 2) ∧
      (∀ y ∈ outside b, 1 ≤ (incident (attached L b) y).card + (if y = p then 1 else 0) ∧
        2 ≤ (E01.filter fun e => e.2 = y).card + (incident (attached L b) y).card +
          (if y = p then 1 else 0)) := by
  classical
  obtain ⟨z,hz,hza,m,adj,star⟩ := exceptional_slot_bijection L b a xstar p hb lin cov ha hxb
    hxa hstar htrace hp common cap
  obtain ⟨E,hE,phi,lt,inj,rows,columns,edges⟩ := early_edges_of_slot_bijection L b _ _ m adj
  let v : ↥(insert z ((low L b).erase p)) := ⟨z,mem_insert_self ..⟩
  have hedge := edges v
  rw [(star v).mp rfl] at hedge
  refine ⟨z,hz,hza,E,hE,phi,hedge,lt,inj,rows,columns,residual_row_bound L b lin E hE phi rows,?_⟩
  intro y hy
  by_cases hlow : (incident (attached L b) y).card ≤ 1
  · have hyT : y ∈ low L b := mem_filter.mpr ⟨hy,hlow⟩
    have hpos := card_pos.mpr (show (incident (attached L b) y).Nonempty from
      ⟨a,mem_filter.mpr ⟨ha,common y hyT⟩⟩)
    by_cases hye : y = p
    · rw [if_pos hye]
      omega
    · have hyD : y ∈ insert z ((low L b).erase p) :=
        mem_insert_of_mem (mem_erase.mpr ⟨hye,hyT⟩)
      rw [columns,if_pos hyD,if_neg hye]
      omega
  · omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.exceptional_slot_bijection
#print axioms JerryE19.ExceptionalH2.early_edges_of_slot_bijection
#print axioms JerryE19.ExceptionalH2.residual_row_bound
#print axioms JerryE19.ExceptionalH2.exceptional_E01
