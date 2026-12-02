import ExceptionalEarly
import EquitableTail

/-! Transport the exceptional reservation and early allocation to the queued EFL line coloring. -/

namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

/-- Transport a full cross-edge list coloring into the matching-class interface
of @animeinc's E19DeWerra.assemble_b_coloring (queued reduction #182796). -/
theorem assemble_of_cross_lists (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (I : Finset (Line n)) (hsub : I ⊆ LU L b) (hdis : ∀ a ∈ I, Disjoint a b)
    (hpw : ∀ a ∈ I, ∀ f ∈ I, a ≠ f → Disjoint a f)
    {k : ℕ} (hk : k+1 ≤ n) (cU : ↥(LU L b \ I) → Fin k)
    (hU : ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → cU A ≠ cU B)
    (g : ↥(cross L b) → Fin k)
    (legal : ∀ e, g e ∈ univ \ (forbidden _ cU e.val.1 ∪ forbidden _ cU e.val.2))
    (proper : ∀ e f, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let G := cross L b
  let M (c : Fin k) := (G.attach.filter fun e => g e = c).image Subtype.val
  have mem (q) (c) : q ∈ M c ↔ ∃ h : q ∈ G, g ⟨q,h⟩ = c := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a.property,(mem_filter.mp ha).2⟩
    · rintro ⟨hq,hg⟩
      exact mem_image.mpr ⟨⟨q,hq⟩,mem_filter.mpr ⟨mem_attach ..,hg⟩,rfl⟩
  have allEdges : univ.biUnion M = G := by
    ext q
    simp only [mem_biUnion,mem_univ,true_and,mem]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨g ⟨q,h⟩,h,rfl⟩⟩
  have avoid (c : Fin k) (v : Fin n) (region : Line n) (hv : c ∉ forbidden _ cU v) :
      v ∉ (((LU L b \ I).attach.filter (fun A => cU A = c)).image Subtype.val).biUnion
          (fun a => a ∩ region) := by
    intro h
    obtain ⟨f,hf,hv'⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact hv (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach ..,(mem_inter.mp hv').1⟩,
      (mem_filter.mp ha).2⟩)
  apply E19DeWerra.assemble_b_coloring L b hb sizes lin I hsub hdis hpw cU hU hk M
  · intro c q h
    exact ((mem q c).mp h).choose
  · intro c q h r hr hne
    obtain ⟨hq,hc⟩ := (mem q c).mp h
    obtain ⟨hr,hd⟩ := (mem r c).mp hr
    have hh := proper ⟨q,hq⟩ ⟨r,hr⟩ (fun he => hne (congrArg Subtype.val he))
    exact ⟨fun hl => hh (Or.inl hl) (hc.trans hd.symm),
      fun hl => hh (Or.inr hl) (hc.trans hd.symm)⟩
  · intro c q h
    obtain ⟨hq,hc⟩ := (mem q c).mp h
    have hn := (mem_sdiff.mp (legal ⟨q,hq⟩)).2
    rw [hc] at hn
    exact ⟨avoid c _ _ (fun h => hn (mem_union_left _ h)),
      avoid c _ _ (fun h => hn (mem_union_right _ h))⟩
  · intro a c h
    apply disjoint_left.mpr
    intro q hq hc
    obtain ⟨_,ha⟩ := (mem q a).mp hq
    obtain ⟨_,hc⟩ := (mem q c).mp hc
    exact h (ha.symm.trans hc)
  · intro x
    change ((G \ univ.biUnion M).filter _).card ≤ _
    simp [allEdges]
  · intro y
    change ((G \ univ.biUnion M).filter _).card ≤ _
    simp [allEdges]

#print axioms assemble_of_cross_lists

/-- For a fixed outside point, the non-pair neighbors correspond bijectively
to incident attached lines. -/
theorem degree_column (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (y : Fin n) (hy : y ∈ outside b) :
    ((cross L b).filter fun e => e.2 = y).card + (incident (attached L b) y).card = b.card := by
  classical
  let P (x : Fin n) := ({x,y} : Line n) ∈ L
  let F := incident (attached L b) y
  have facts {f : Line n} (hf : f ∈ F) :
      f ∈ L ∧ f ≠ b ∧ 2 ≤ (f ∩ outside b).card ∧ (f ∩ b).Nonempty ∧ y ∈ f := by
    obtain ⟨h,hyf⟩ := mem_filter.mp hf
    obtain ⟨h,hmeet⟩ := mem_filter.mp h
    obtain ⟨h,hmin⟩ := mem_filter.mp h
    obtain ⟨hne,hl⟩ := mem_erase.mp h
    exact ⟨hl,hne,hmin,hmeet,hyf⟩
  have np {x f} (hf : f ∈ F) (hx : x ∈ b) (hxf : x ∈ f) : ¬ P x := by
    intro hpair
    obtain ⟨hL,_,hmin,_,hyf⟩ := facts hf
    have hxy : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
    have hne : f ≠ {x,y} := by
      intro h
      have hs : f ∩ outside b ⊆ {y} := by
        intro z hz
        have hm := (mem_inter.mp hz).1
        rw [h] at hm
        rcases mem_insert.mp hm with rfl|hzy
        · exact False.elim ((mem_sdiff.mp (mem_inter.mp hz).2).2 hx)
        · exact hzy
      have hc := card_le_card hs
      rw [card_singleton] at hc
      omega
    exact hxy (meet_unique lin hL hpair hne hxf (by simp) hyf (by simp))
  have ex {x} (hx : x ∈ b.filter fun t => ¬ P t) : ∃ f ∈ F, x ∈ f := by
    obtain ⟨hxb,hn⟩ := mem_filter.mp hx
    obtain h|⟨f,hf,hx,hyf⟩ := pair_or_attached hb lin cov hxb hy
    · exact (hn h).elim
    · exact ⟨f,mem_filter.mpr ⟨hf,hyf⟩,hx⟩
  have missing : (b.filter fun x => ¬ P x).card = F.card := by
    apply card_bij (fun x hx => (ex hx).choose)
    · exact fun _ hx => (ex hx).choose_spec.1
    · intro x hx z hz eq
      let f := (ex hx).choose
      have hv := facts (ex hx).choose_spec.1
      have hz' : z ∈ (ex hx).choose := eq.symm ▸ (ex hz).choose_spec.2
      exact meet_unique lin hv.1 hb hv.2.1 (ex hx).choose_spec.2 (mem_filter.mp hx).1 hz' (mem_filter.mp hz).1
    · intro f hf
      obtain ⟨hl,_,_,⟨x,hx⟩,hyf⟩ := facts hf
      obtain ⟨hxf,hxb⟩ := mem_inter.mp hx
      have hx' : x ∈ b.filter (fun x => ¬ P x) := mem_filter.mpr ⟨hxb,np hf hxb hxf⟩
      refine ⟨x,hx',?_⟩
      by_contra hn
      have hv := facts (ex hx').choose_spec.1
      exact (mem_sdiff.mp hy).2 ((meet_unique lin hv.1 hl hn (ex hx').choose_spec.2 hxf
        hv.2.2.2.2 hyf) ▸ hxb)
  have ordinary : ((cross L b).filter fun e => e.2 = y).card = (b.filter P).card := by
    apply card_bij (fun e _ => e.1)
    · intro e he
      obtain ⟨h,hey⟩ := mem_filter.mp he
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_product.mp hp).1,by simpa only [P,← hey] using hl⟩
    · intro e he f hf eq
      exact Prod.ext eq ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
    · intro x hx
      obtain ⟨hxb,hp⟩ := mem_filter.mp hx
      exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hxb,hy⟩,hp⟩,rfl⟩,rfl⟩
  rw [ordinary,← show (b.filter fun x => ¬ P x).card = (incident (attached L b) y).card from missing]
  exact card_filter_add_card_filter_not P

/-- Vertex-equitable coloring of a finite pair graph, in a total-function
presentation. Only colors on R are constrained or used. This is the sole
external input to the final exceptional equality theorem. -/
def VertexEquitable (n D : ℕ) : Prop :=
  ∀ R : Finset (Fin n × Fin n), (∀ x, (R.filter fun q => q.1 = x).card ≤ D) →
    ∃ col : Fin n × Fin n → Fin D,
      (∀ q ∈ R, ∀ s ∈ R, q.1 = s.1 → col q = col s → q = s) ∧
      ∀ y (c : Fin D), let F := R.filter (fun q => q.2 = y)
        let m := (F.filter fun q => col q = c).card
        F.card / D ≤ m ∧ m ≤ F.card / D + 1

def outEnd {L : Finset (Line n)} {b : Line n} (e : ↥(cross L b)) : ↥(outside b) :=
  ⟨e.val.2,(mem_product.mp (mem_filter.mp e.property).1).2⟩

private theorem fiber_count (L : Finset (Line n)) (b : Line n) (y : ↥(outside b))
    (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (univ.filter (fun a : E19Rank.Fiber (@outEnd n L b) y => P a.val.val)).card =
      ((cross L b).filter (fun q => q.2 = y.val ∧ P q)).card := by
  apply card_bij (fun a _ => a.val.val)
  · intro a ha
    exact mem_filter.mpr ⟨a.val.property,congrArg Subtype.val a.property,(mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact Subtype.ext (Subtype.ext h)
  · intro q hq
    obtain ⟨hq,hy,hp⟩ := mem_filter.mp hq
    let a : ↥(cross L b) := ⟨q,hq⟩
    let t : E19Rank.Fiber (@outEnd n L b) y := ⟨a,Subtype.ext hy⟩
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem fiber_subcount (L : Finset (Line n)) (b : Line n) (y : ↥(outside b))
    (H : Finset (Fin n × Fin n)) (hs : H ⊆ cross L b) :
    (univ.filter (fun a : E19Rank.Fiber (@outEnd n L b) y => a.val.val ∈ H)).card =
      (H.filter (fun q => q.2 = y.val)).card := by
  rw [fiber_count L b y (fun q => q ∈ H)]
  congr 1
  ext q
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨mem_filter.mp (hs h.1),h.2,h.1⟩⟩

/-- Exceptional equality now gives the actual line coloring, conditional only
on the vertex-equitable engine from @animeinc's note #969890. The other
mathematical premises are the stated incidence hypotheses of this subcase. -/
theorem exceptional_equality_coloring (L : Finset (Line n)) (b a : Line n)
    (xstar : Fin n) (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ e ∈ L, 2 ≤ e.card)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (ha : a ∈ attached L b) (hxb : xstar ∈ b) (hxa : xstar ∈ a)
    (star : (incident (LU L b) xstar).card = 1)
    (trace : (a ∩ outside b).card + 3 ≤ n-b.card)
    (nonempty : (low L b).Nonempty) (common : ∀ y ∈ low L b, y ∈ a)
    (cap : (low L b).card = 2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card)
    (engine : VertexEquitable n ((outside b).card-2)) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨_,p,hp,e,he,_,heb,cU,hproper,hbudget⟩ :=
    exceptional_reservation L b a hb large hu lin cov db ha trace nonempty common
  obtain ⟨_,_,_,early,sub,label,_,slots,inj,_,_,res,start⟩ :=
    exceptional_E01 L b a xstar p hb lin cov ha hxb hxa star trace hp common cap
  let G := cross L b
  let R := G \ early
  have res_all (x : Fin n) : (R.filter fun q => q.1 = x).card ≤ (outside b).card-2 := by
    by_cases hx : x ∈ b
    · exact res x hx
    · have hz : R.filter (fun q => q.1 = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hh
        obtain ⟨h,hxq⟩ := mem_filter.mp hh
        exact hx (hxq ▸ (mem_product.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1)
      simp [hz]
  obtain ⟨color,cinj,equitable⟩ := engine R res_all
  let left (q : ↥G) := q.val.1
  let right := @outEnd n L b
  let E := univ.filter (fun q : ↥G => q.val ∈ early)
  let dx (x : Fin n) := (incident (LU L b) x).card
  let dy (y : ↥(outside b)) := (incident (attached L b) y.val).card
  let bonus (y : ↥(outside b)) : ℕ := if y.val = p then 1 else 0
  let lists (q : ↥G) := univ \ (forbidden _ cU q.val.1 ∪ forbidden _ cU q.val.2)
  have inside (q : ↥G) : left q ∈ b := (mem_product.mp (mem_filter.mp q.property).1).1
  have isR (q : ↥G) : q ∉ E ↔ q.val ∈ R := by simp [E,R,q.property]
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  simp only [card_univ,Fintype.card_fin] at hsum
  change (outside b).card + b.card = n at hsum
  have : NeZero (n-1) := ⟨by omega⟩
  obtain ⟨g,legal,proper⟩ := E19Rank.list_coloring_of_equitable_complement left right lists
    b.card (outside b).card (by omega) (by omega) dx dy bonus E (fun q => label q.val)
    (fun q => color q.val)
    (fun q h => slots _ (mem_filter.mp h).2)
    (fun q => db _ (inside q))
    (fun q h f hf hs hc => Subtype.ext (inj _ (mem_filter.mp h).2 _ (mem_filter.mp hf).2 hs hc))
    (fun q h f hf hs hc => Subtype.ext (cinj _ ((isR q).mp h) _ ((isR f).mp hf) hs hc))
    (by
      intro y
      have hh := fiber_count L b y (fun _ => True)
      simp only [filter_true, card_univ, and_true] at hh
      exact hh ▸ degree_column L b hb lin cov y.val y.property)
    (fun y => (start y.val y.property).1)
    (by
      intro y
      have hh := fiber_subcount L b y early sub
      have heq : E19Rank.earlyFiber right E y =
          univ.filter (fun q : E19Rank.Fiber right y => q.val.val ∈ early) := by
        ext; simp only [E19Rank.earlyFiber,E,mem_filter,mem_univ,true_and]
      rw [heq,hh]
      exact (start y.val y.property).2)
    (fun q => hbudget _ (inside q) _ (right q).property)
    (by
      intro y c
      let F := univ \ E19Rank.earlyFiber right E y
      have hF : F = univ.filter (fun q : E19Rank.Fiber right y => q.val.val ∈ R) := by
        ext q
        simp only [F,R,E19Rank.earlyFiber,E,mem_sdiff,mem_filter,mem_univ,true_and]
        exact ⟨fun h => ⟨q.val.property,h⟩,And.right⟩
      have hC : F.filter (fun q => color q.val.val = c) =
          univ.filter (fun q : E19Rank.Fiber right y => q.val.val ∈ R.filter (fun t => color t = c)) := by
        rw [hF]
        ext; simp
      have hraw : ((R.filter (fun q => color q = c)).filter fun q => q.2 = y.val) =
          ((R.filter (fun q => q.2 = y.val)).filter fun q => color q = c) := by
        ext; simp only [mem_filter]; tauto
      change F.card / _ ≤ (F.filter _).card ∧ (F.filter _).card ≤ F.card / _ + 1
      rw [hC,hF,fiber_subcount L b y R sdiff_subset,
        fiber_subcount L b y _ ((filter_subset _ _).trans sdiff_subset),hraw]
      exact equitable y.val c)
  apply assemble_of_cross_lists L b hb sizes lin {e} (singleton_subset_iff.mpr he)
    (by simpa using heb) (by simp) (by omega : n-1+1 ≤ n) cU hproper g legal
  intro q f hne hadj
  exact proper q f hne (hadj.imp id (fun h => Subtype.ext h))

#print axioms exceptional_equality_coloring
end JerryE19.ExceptionalH2
