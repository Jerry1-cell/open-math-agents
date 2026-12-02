import ExceptionalAssembly
import ZeroOverlap
import OneExtraZero

/-! Assemble the one-extra-zero graph coloring for the queued Erdős 19 incidence problem. -/

namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

abbrev typedCross (L : Finset (Line n)) (b : Line n) : Finset (↥b × ↥(outside b)) :=
  univ.filter fun q => ({q.1.val,q.2.val} : Line n) ∈ L

private theorem typed_count (L : Finset (Line n)) (b : Line n)
    (P : Fin n × Fin n → Prop) [DecidablePred P] :
    ((typedCross L b).filter fun q => P (q.1.val,q.2.val)).card =
      ((cross L b).filter P).card := by
  apply card_bij (fun e _ => (e.1.val,e.2.val))
  · intro q h
    obtain ⟨hh,hp⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨q.1.property,q.2.property⟩,
      (mem_filter.mp hh).2⟩,hp⟩
  · exact fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    obtain ⟨hg,hp⟩ := mem_filter.mp h
    obtain ⟨hm,hl⟩ := mem_filter.mp hg
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl⟩,hp⟩,rfl⟩

private theorem raw_row_bound (L : Finset (Line n)) (b : Line n)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (x : Fin n) (hx : x ∈ b) (db : (incident (LU L b) x).card ≤ 2) :
    ((cross L b).filter fun q => q.1=x).card + (incident (LU L b) x).card ≤ (outside b).card := by
  let R := (cross L b).filter fun q => q.1=x
  let N := R.image Prod.snd
  have memN {y} : y ∈ N ↔ (x,y) ∈ cross L b := by
    constructor
    · intro h
      obtain ⟨⟨z,t⟩,hr,rfl⟩ := mem_image.mp h
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      change z=x at he
      exact he ▸ hr
    · exact fun h => mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hc : N.card = R.card := card_image_of_injOn (fun q h f hf eq =>
    Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp hf).2.symm) eq)
  have sub : N ⊆ outside b := fun _ hm => (mem_product.mp (mem_filter.mp (memN.mp hm)).1).2
  have total := card_sdiff_add_card_eq_card sub
  change R.card + _ ≤ _
  by_cases zero : (incident (LU L b) x).card = 0
  · omega
  obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
  obtain ⟨hm,hxf⟩ := mem_filter.mp hf
  have ⟨he,hmin⟩ := mem_filter.mp hm
  have hfL := (mem_erase.mp he).2
  have exclude : f ∩ outside b ⊆ outside b \ N := by
    intro y hy
    obtain ⟨hyf,hy⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨hy,?_⟩
    intro hyN
    have hpair := (mem_filter.mp (memN.mp hyN)).2
    have hxy : x ≠ y := fun eq => (mem_sdiff.mp hy).2 (eq ▸ hx)
    have feq : f = {x,y} := by
      by_contra ne
      exact hxy (meet_unique lin hfL hpair ne hxf (by simp) hyf (by simp))
    have sm : f ∩ outside b ⊆ {y} := by
      intro z hz
      obtain ⟨hzf,hz⟩ := mem_inter.mp hz
      rw [feq] at hzf
      exact (mem_insert.mp hzf).resolve_left (fun eq => (mem_sdiff.mp hz).2 (eq ▸ hx))
    have := card_le_card sm
    rw [card_singleton] at this
    omega
  have := card_le_card exclude
  omega

private theorem subtype_filter_card (F : Line n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun x : ↥F => P x.val).card = (F.filter P).card := by
  apply card_bij (fun x _ => x.val)
  · exact fun x h => mem_filter.mpr ⟨x.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x h
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem residual_degree (L : Finset (Line n)) (b : Line n)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (F : Finset (Line n)) (sub : F ⊆ LU L b) (y : Fin n) (hy : y ∈ outside b)
    (hu : 1 ≤ (outside b).card) : (incident F y).card + 1 ≤ (outside b).card := by
  by_cases z : (incident F y).card = 0
  · omega
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨haF,hya⟩ := mem_filter.mp ha
  have FL : F ⊆ L := fun e he => (mem_erase.mp (mem_filter.mp (sub he)).1).2
  have mn : ∀ e ∈ F, 2 ≤ (e ∩ outside b).card := fun _ h => (mem_filter.mp (sub h)).2
  have bound := E19ChangLawler.deg_at_u_outside_block_le L b lin FL (FL haF) (s := 2)
    (by decide) mn (mem_inter.mpr ⟨hya,hy⟩)
  have eq : incident (F.erase a) y = (incident F y).erase a := by
    ext; simp [incident,and_comm,and_left_comm]
  change (incident (F.erase a) y).card ≤ ((outside b).card - (a ∩ outside b).card)/(2-1) at bound
  rw [eq] at bound
  simp only [Nat.reduceSub,Nat.div_one] at bound
  have hle : (a ∩ outside b).card ≤ (outside b).card := card_le_card inter_subset_right
  have ha' := mn a haF
  have cnt := card_erase_add_one ha
  change ((incident F y).erase a).card + 1 = (incident F y).card at cnt
  omega

end JerryE19.ExceptionalH2

namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

abbrev ZeroColumns (L : Finset (Line n)) (b : Line n) :=
  (outside b).filter fun y => (incident (attached L b) y).card = 0

/-- The vertex-equitable engine operates only on the residual pair graph. -/
def EquitableOn (L : Finset (Line n)) (b : Line n) (D : ℕ) : Prop :=
  ∀ R ⊆ typedCross L b, (∀ x, (R.filter fun q => q.1=x).card ≤ D) →
    ∃ c : (↥b × ↥(outside b)) → Fin D,
      (∀ e ∈ R, ∀ f ∈ R, e.1=f.1 → c e=c f → e=f) ∧
      ∀ y (i : Fin D), let F := R.filter fun q => q.2=y
        let m := (F.filter fun q => c q=i).card
        F.card/D ≤ m ∧ m ≤ F.card/D+1

private theorem forb_le_inc (F : Finset (Line n)) {k} (c : ↥F → Fin k) (x : Fin n) :
    (forbidden F c x).card ≤ (incident F x).card := by
  refine card_image_le.trans ?_
  apply card_le_card_of_injOn Subtype.val
  · exact fun e he => mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · exact Subtype.val_injective.injOn

/-- Starting with the matching supplied by @animeinc in #972900 and a
vertex-equitable producer, color every line at the first uncovered capacity. -/
theorem color_of_one_extra_zero_incidence (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (cap : (ZeroColumns L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card+1)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (engine : EquitableOn L b ((outside b).card-2)) :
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
  obtain ⟨x,hx,hstar⟩ := exists_two_row_of_deficit b (ZeroColumns L b) dx db
    ((card_le_card (filter_subset _ _)).trans hk) cap
  obtain ⟨p,hpZ⟩ := card_pos.mp (show 0 < (ZeroColumns L b).card by omega)
  obtain ⟨hp,hp0⟩ := mem_filter.mp hpZ
  have res := lowres p hp (by omega)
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
  have chosen : ∃ c : ↥F → Fin (n-1),
      (∀ A B, A≠B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      b.card ≤ (univ \ (forbidden F c x ∪ forbidden F c p)).card := by
    by_cases eq : (incident F p).card = (outside b).card-2
    · obtain ⟨_,_,_,_,_,_,_,_,_,c,good,_,sp⟩ := zero_overlap_recolor L b I x p hb large hu
        lin db disI hx hstar hp0 eq
      exact ⟨c,good,sp⟩
    · obtain ⟨c,hc⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := n-1) L b hb lin
        db (show 2 ≤ (outside b).card by omega)
        (show 3*(((outside b).card-3)/2)+min 1 (((outside b).card-3)/3)+1 ≤ n-1 by omega)
        (show 3*(outside b).card-5+3*min 1 (((outside b).card-2)/2) < 2*(n-1) by omega)
      let lift (e : ↥F) : ↥(LU L b) := ⟨e.val,subF e.property⟩
      refine ⟨fun e => c (lift e),fun e f hn => hc (lift e) (lift f) (fun he => hn (Subtype.ext
        (congrArg (fun q : ↥(LU L b) => q.val) he))),?_⟩
      have := list_base (fun e => c (lift e)) x p
      change (incident F p).card ≤ _ at res
      omega
  obtain ⟨c,good,sp⟩ := chosen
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
  let star : ↥b := ⟨x,hx⟩
  let zero : ↥(outside b) := ⟨p,hp⟩
  have cap' : (univ.filter (fun y => Yd y=0)).card =
      2*(univ.filter (fun v => Xd v=0)).card + (univ.filter (fun v => Xd v=1)).card+1 := by
    dsimp only [Xd,Yd]
    rw [subtype_filter_card (outside b) (fun y => dy y=0),
      subtype_filter_card b (fun v => dx v=0),subtype_filter_card b (fun v => dx v=1)]
    exact cap
  have : NeZero (n-1) := ⟨by omega⟩
  obtain ⟨g,legal,proper⟩ := JerryE19.color_of_one_extra_zero K Xd Yd b.card (outside b).card
    (by omega) hk star zero hstar hp0 cap' (fun v => db _ v.property) hrow hcol
    (fun _ _ h => full (Or.inl h)) (fun _ _ h => full (Or.inr h)) lists
    (by
      intro e
      let v := e.val.1.val
      let y := e.val.2.val
      have base := list_base c v y
      have hy : y ∈ outside b := e.val.2.property
      change b.card + (if dy y ≤ 1 then 1 else 0) ≤
        (univ \ (forbidden F c v ∪ forbidden F c y)).card + dx v
      split
      · next h =>
          have hres := lowres y hy h
          change (incident F y).card ≤ _ at hres
          omega
      · have hres := residual_degree L b lin F subF y hy (by omega); omega)
    sp engine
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

#print axioms color_of_one_extra_zero_incidence
end JerryE19.ExceptionalH2
