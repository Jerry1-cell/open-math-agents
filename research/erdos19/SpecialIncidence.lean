import SpecialRow
import SlackZero

/-! Transport one-row exceptional ranks to actual Erdős 19 incidence lists. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

theorem one_row_incidence (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (star : Fin n) (hsb : star∈b) (hs : (incident (LU L b) star).card=2)
    (T P : Line n) (tz : T ⊆ ZeroColumns L b) (pz : P ⊆ ZeroColumns L b)
    (cap : T.card = 2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card)
    (idx : Fin n → ℕ) (ib : ∀ y ∈ P, idx y < P.card)
    (ii : ∀ y ∈ P, ∀ z ∈ P, idx y=idx z → y=z)
    (skip : ∀ y ∈ ZeroColumns L b, y∉T → y∉P →
      (incident (LU L b \ I) y).card ≤ (outside b).card-3)
    (c : ↥(LU L b \ I) → Fin (n-1))
    (good : ∀ e f, e≠f → (e.val ∩ f.val).Nonempty → c e ≠ c f)
    (special : ∀ y∈P, b.card + idx y ≤ (univ \ (forbidden _ c star ∪ forbidden _ c y)).card)
    (engine : PublishedEquitable n) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let F := LU L b \ I
  let dx (x : Fin n) := (incident (LU L b) x).card
  let dy (y : Fin n) := (incident (attached L b) y).card
  have total := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at total
  simp only [card_univ,Fintype.card_fin] at total
  have hk : (outside b).card ≤ b.card := by omega
  have subF : F ⊆ LU L b := sdiff_subset
  have Fsize (c : ↥F → Fin (n-1)) (v : Fin n) :
      (forbidden F c v).card ≤ dx v :=
    (forb_le_inc F c v).trans (card_le_card (fun _ h => mem_filter.mpr
      ⟨subF (mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  have list_base (c : ↥F → Fin (n-1)) (v y : Fin n) :
      n-1 ≤ (univ \ (forbidden F c v ∪ forbidden F c y)).card + dx v + (incident F y).card := by
    have cnt := card_sdiff_add_card_eq_card (subset_univ (forbidden F c v ∪ forbidden F c y))
    have bound := card_union_le (forbidden F c v) (forbidden F c y)
    have := Fsize c v
    have := forb_le_inc F c y
    simp only [card_univ,Fintype.card_fin] at cnt
    omega
  let K := typedCross L b
  let lists (q : ↥K) := univ \ (forbidden F c q.val.1.val ∪ forbidden F c q.val.2.val)
  let Xd (x : ↥b) := dx x.val
  let Yd (y : ↥(outside b)) := dy y.val
  have full {v : ↥b} {y : ↥(outside b)} (hz : Xd v=0 ∨ Yd y=0) : (v,y) ∈ K := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    obtain h | ⟨f,hf,hv,hy⟩ := pair_or_attached hb lin cov v.property y.property
    · exact h
    · have p1 : 0 < Xd v := card_pos.mpr ⟨f,mem_filter.mpr ⟨(mem_filter.mp hf).1,hv⟩⟩
      have p2 : 0 < Yd y := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hy⟩⟩
      omega
  have hrow (v : ↥b) : (K.filter fun q => q.1=v).card + Xd v ≤ (outside b).card := by
    have cnt := typed_count L b (fun q => q.1=v.val)
    have hcnt : (K.filter fun q => q.1=v).card = ((cross L b).filter fun q => q.1=v.val).card := by
      simpa only [Subtype.val_inj] using cnt
    rw [hcnt]; exact raw_row_bound L b lin v.val v.property (db _ v.property)
  have hcol (y : ↥(outside b)) : (K.filter fun q => q.2=y).card + Yd y = b.card := by
    have cnt := typed_count L b (fun q => q.2=y.val)
    have hcnt : (K.filter fun q => q.2=y).card = ((cross L b).filter fun q => q.2=y.val).card := by
      simpa only [Subtype.val_inj] using cnt
    rw [hcnt]; exact degree_column L b hb lin cov y.val y.property
  let subsetU (V : Line n) := univ.filter fun y : ↥(outside b) => y.val ∈ V
  have cardU (V : Line n) (sz : V ⊆ ZeroColumns L b) : (subsetU V).card=V.card := by
    have vs : V ⊆ outside b := sz.trans (filter_subset _ _)
    rw [show subsetU V = univ.filter (fun y : ↥(outside b) => y.val ∈ V) from rfl,
        subtype_filter_card (outside b) (fun y => y∈V),filter_mem_eq_inter,inter_eq_right.mpr vs]
  have cap' : (subsetU T).card = 2*(univ.filter fun x => Xd x=0).card + (univ.filter fun x => Xd x=1).card := by
    dsimp only [Xd]
    rw [cardU T tz,subtype_filter_card b (fun x => dx x=0),subtype_filter_card b (fun x => dx x=1)]
    exact cap
  let bonus (y : ↥(outside b)) : ℕ :=
    if Yd y=0 ∧ y.val∉T ∧ y.val∉P then 2 else if Yd y ≤ 1 then 1 else 0
  have one (y) : 1 ≤ Yd y + bonus y := by dsimp only [bonus]; split <;> (try split) <;> omega
  have need (y) (h : Yd y + bonus y < 2) : y ∈ subsetU T ∨ y ∈ subsetU P := by
    simp only [subsetU,mem_filter,mem_univ,true_and]
    by_contra! hn
    dsimp only [bonus] at h
    by_cases hz : Yd y=0
    · rw [if_pos ⟨hz,hn.1,hn.2⟩] at h; omega
    · rw [if_neg (fun hh => hz hh.1)] at h; split at h <;> omega
  have : NeZero (n-1) := ⟨by omega⟩
  obtain ⟨g,legal,proper⟩ := JerryE19.color_of_one_special_row K Xd Yd b.card (outside b).card
    (by omega) hk ⟨star,hsb⟩ hs (subsetU T) (subsetU P)
    (fun _ h => (mem_filter.mp (tz (mem_filter.mp h).2)).2)
    (fun _ h => (mem_filter.mp (pz (mem_filter.mp h).2)).2)
    (fun y => idx y.val) (fun y h => by rw [cardU P pz]; exact ib _ (mem_filter.mp h).2)
    (fun _ h _ h' eq => Subtype.ext (ii _ (mem_filter.mp h).2 _ (mem_filter.mp h').2 eq))
    cap' (fun v => db _ v.property) hrow hcol (fun _ _ h => full (Or.inl h))
    (fun _ _ h => full (Or.inr h)) lists bonus
    (by
      intro e
      let y := e.val.2
      let v := e.val.1.val
      have lo := list_base c v y.val
      change b.card + bonus y ≤ (univ \ (forbidden F c v ∪ forbidden F c y.val)).card + dx v
      dsimp only [bonus]; split
      · next h =>
          have lim := skip y.val (mem_filter.mpr ⟨y.property,h.1⟩) h.2.1 h.2.2
          change (incident F y.val).card ≤ _ at lim; omega
      · split
        · next h =>
            have lim := lowres y.val y.property h
            change (incident F y.val).card ≤ _ at lim; omega
        · have lim := residual_degree L b lin F subF y.val y.property (by omega); omega)
    (by
      intro y hy
      have mem := (mem_filter.mp hy).2
      have z : Yd y=0 := (mem_filter.mp (pz mem)).2
      have bo : bonus y=1 := by simp [bonus,z,mem]
      have lim := special y.val mem
      change b.card+idx y.val ≤ (univ \ (forbidden F c star ∪ forbidden F c y.val)).card at lim
      change idx y.val+(b.card+bonus y) ≤ (univ \ (forbidden F c star ∪ forbidden F c y.val)).card+1
      omega)
    one need (equitableOn_from_publisher engine L b _ (by omega))
  let toTyped (q : ↥(cross L b)) : ↥K :=
    let h := mem_filter.mp q.property
    ⟨(⟨q.val.1,(mem_product.mp h.1).1⟩,⟨q.val.2,(mem_product.mp h.1).2⟩),
      mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
  apply assemble_of_cross_lists L b hb sizes lin I subI disI indI (by omega : n-1+1≤n) c good
    (fun q => g (toTyped q)) (fun q => legal (toTyped q))
  intro a f hne heq
  apply proper _ _ (fun eq => hne (Subtype.ext (Prod.ext
    (congrArg (fun q : ↥K => q.val.1.val) eq) (congrArg (fun q : ↥K => q.val.2.val) eq))))
  exact heq.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

#print axioms one_row_incidence
end JerryE19.ExceptionalH2
