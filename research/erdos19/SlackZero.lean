import PublisherZero

/-! Slack zero columns need no early edge in the equitable-tail construction. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

private theorem raw_equitable (engine : PublishedEquitable n) (D : ℕ) (hD : 1 ≤ D) :
    VertexEquitable n D := by
  classical
  intro S hrow
  obtain ⟨c,cinj,balanced⟩ := engine S D hD hrow
    (fun _ _ _ _ _ _ H d hl hr => E19AsympBlock.bipartite_edge_coloring H d hl hr)
  let col (q : Fin n × Fin n) := if h : q∈S then c ⟨q,h⟩ else ⟨0,by omega⟩
  refine ⟨col,?_,?_⟩
  · intro e he f hf hl eq
    by_contra ne
    exact cinj ⟨e,he⟩ ⟨f,hf⟩ (fun h => ne (congrArg Subtype.val h)) hl (by simpa [col,he,hf] using eq)
  · intro y i
    have count : (S.attach.filter (fun q => q.val.2=y ∧ c q=i)).card =
        ((S.filter (fun q => q.2=y)).filter (fun q => col q=i)).card := by
      apply card_bij (fun e _ => e.val)
      · intro e he
        obtain ⟨hy,hi⟩ := (mem_filter.mp he).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨e.property,hy⟩,by simpa [col,e.property] using hi⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · intro q hq
        obtain ⟨h,hi⟩ := mem_filter.mp hq
        obtain ⟨h,hy⟩ := mem_filter.mp h
        exact ⟨⟨q,h⟩,mem_filter.mpr ⟨mem_attach ..,hy,by simpa [col,h] using hi⟩,rfl⟩
    simpa only [count] using balanced y i

/-- Given the matching from #974249, skip a prescribed set of slack zeros
and use all ordinary early slots on the remaining zero columns. -/
theorem color_of_slack_zeros (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (S : Line n) (zerosS : S ⊆ ZeroColumns L b)
    (slack : ∀ y ∈ S, (incident (LU L b \ I) y).card ≤ (outside b).card-3)
    (cap : (ZeroColumns L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card + S.card)
    (engine : PublishedEquitable n) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let d := fun x => (incident (LU L b) x).card
  let D := ZeroColumns L b \ S
  let slotsAll := slots b d
  have countS : slotsAll.card = 2*(b.filter fun x => d x = 0).card + (b.filter fun x => d x = 1).card := by
    dsimp only [slotsAll,slots]
    rw [card_union_of_disjoint]
    · simp [Nat.mul_comm]
    · apply disjoint_left.mpr
      rintro ⟨x,i⟩ h h'
      simp at h h'
      omega
  have hc : Fintype.card ↥D = Fintype.card ↥slotsAll := by
    rw [Fintype.card_coe,Fintype.card_coe,countS]
    have sub := card_sdiff_add_card_eq_card zerosS
    change D.card + S.card = (ZeroColumns L b).card at sub
    dsimp only [d]; omega
  let m : ↥D ≃ ↥slotsAll := Fintype.equivOfCardEq hc
  have adj (y : ↥D) : ((m y).val.1,y.val) ∈ cross L b := by
    have hs := (m y).property
    have hbrow : (m y).val.1 ∈ b := by
      rcases mem_union.mp hs with h | h <;> exact (mem_filter.mp (mem_product.mp h).1).1
    exact full_zero_star L b hb lin cov (mem_sdiff.mp y.property).1 _ hbrow
  obtain ⟨early,sub,label,small,inj,rows,cols,_⟩ := early_edges_of_slot_bijection L b D d m adj
  have res := residual_row_bound L b lin early sub label rows
  let F := LU L b \ I
  have hsum := card_sdiff_add_card_eq_card (subset_univ b)
  change (outside b).card + b.card = _ at hsum
  simp only [card_univ,Fintype.card_fin] at hsum
  obtain ⟨c,hcU⟩ := E19ChangLawler.color_LU_chang_lawler (db := 1) (q := n-1) L b hb lin
    db (show 2 ≤ (outside b).card by omega)
    (show 3*(((outside b).card-3)/2)+min 1 (((outside b).card-3)/3)+1 ≤ n-1 by omega)
    (show 3*(outside b).card-5+3*min 1 (((outside b).card-2)/2) < 2*(n-1) by omega)
  let lift (e : ↥F) : ↥(LU L b) := ⟨e.val,(mem_sdiff.mp e.property).1⟩
  let cU (e : ↥F) := c (lift e)
  have hproper (e f : ↥F) (hn : e≠f) (hm : (e.val ∩ f.val).Nonempty) : cU e ≠ cU f :=
    hcU (lift e) (lift f) (fun he => hn (Subtype.ext (congrArg (fun q : ↥(LU L b) => q.val) he))) hm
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
  obtain ⟨color,cinj,equitable⟩ := raw_equitable engine _ (by omega) R res_all
  let left (q : ↥G) := q.val.1
  let right := @outEnd n L b
  let E := univ.filter (fun q : ↥G => q.val ∈ early)
  let dx (x : Fin n) := (incident (LU L b) x).card
  let dy (y : ↥(outside b)) := (incident (attached L b) y.val).card
  let bonus (y : ↥(outside b)) : ℕ := if y.val ∈ S then 2 else if dy y ≤ 1 then 1 else 0
  have start (y : ↥(outside b)) : 1 ≤ dy y + bonus y ∧
      2 ≤ (early.filter fun q => q.2=y.val).card + dy y + bonus y := by
    rw [cols]
    by_cases hs : y.val ∈ S
    · simp only [bonus,if_pos hs]; omega
    by_cases hz : dy y = 0
    · have hm : y.val ∈ D := mem_sdiff.mpr ⟨mem_filter.mpr ⟨y.property,hz⟩,hs⟩
      simp [bonus,hs,hz,hm]
    · simp only [bonus,if_neg hs]; split <;> split <;> omega
  have hbudget (x : Fin n) (y : ↥(outside b)) :
      b.card + bonus y ≤ (univ \ (forbidden F cU x ∪ forbidden F cU y.val)).card + dx x := by
    have a := (forb_le_inc F cU x).trans (show (incident F x).card ≤ dx x from
      card_le_card (fun _ h => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩))
    have f := forb_le_inc F cU y.val
    have h := card_sdiff_add_card_eq_card (subset_univ (forbidden F cU x ∪ forbidden F cU y.val))
    simp only [card_univ,Fintype.card_fin] at h
    have := card_union_le (forbidden F cU x) (forbidden F cU y.val)
    dsimp only [bonus]
    split
    · next h => have lim := slack y.val h; change (incident F y.val).card ≤ _ at lim; omega
    · split
      · next hz => have lim := lowres y.val y.property hz; change (incident F y.val).card ≤ _ at lim; omega
      · have lim := residual_degree L b lin F sdiff_subset y.val y.property (by omega); omega
  let lists (q : ↥G) := univ \ (forbidden _ cU q.val.1 ∪ forbidden _ cU q.val.2)
  have inside (q : ↥G) : left q ∈ b := (mem_product.mp (mem_filter.mp q.property).1).1
  have isR (q : ↥G) : q ∉ E ↔ q.val ∈ R := by simp [E,R,q.property]
  have : NeZero (n-1) := ⟨by omega⟩
  obtain ⟨g,legal,proper⟩ := E19Rank.list_coloring_of_equitable_complement left right lists
    b.card (outside b).card (by omega) (by omega) dx dy bonus E (fun q => label q.val)
    (fun q => color q.val)
    (fun q h => small _ (mem_filter.mp h).2)
    (fun q => db _ (inside q))
    (fun q h f hf hs hc => Subtype.ext (inj _ (mem_filter.mp h).2 _ (mem_filter.mp hf).2 hs hc))
    (fun q h f hf hs hc => Subtype.ext (cinj _ ((isR q).mp h) _ ((isR f).mp hf) hs hc))
    (by
      intro y
      have hh := fiber_count L b y (fun _ => True)
      simp only [filter_true, card_univ, and_true] at hh
      exact hh ▸ degree_column L b hb lin cov y.val y.property)
    (fun y => (start y).1)
    (by
      intro y
      have hh := fiber_subcount L b y early sub
      have heq : E19Rank.earlyFiber right E y =
          univ.filter (fun q : E19Rank.Fiber right y => q.val.val ∈ early) := by
        ext; simp only [E19Rank.earlyFiber,E,mem_filter,mem_univ,true_and]
      rw [heq,hh]
      exact (start y).2)
    (fun q => hbudget _ (right q))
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
  apply assemble_of_cross_lists L b hb sizes lin I subI disI indI (by omega : n-1+1≤n) cU hproper g legal
  intro e f ne adj
  exact proper e f ne (adj.imp id (fun he => Subtype.ext he))

/-- Numeric form for testing an incidence and matching: any t eligible zero
columns suffice, even when more than t are available. -/
theorem color_of_slack_zero_count (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (t : ℕ)
    (cap : (ZeroColumns L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card + t)
    (enough : t ≤ ((ZeroColumns L b).filter fun y =>
      (incident (LU L b \ I) y).card ≤ (outside b).card-3).card)
    (engine : PublishedEquitable n) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨S,hs,size⟩ := exists_subset_card_eq enough
  exact color_of_slack_zeros L b hb large hu sizes lin cov db I subI disI indI lowres S
    (hs.trans (filter_subset _ _)) (fun y hy => (mem_filter.mp (hs hy)).2) (size ▸ cap) engine

#print axioms color_of_slack_zero_count
end JerryE19.ExceptionalH2