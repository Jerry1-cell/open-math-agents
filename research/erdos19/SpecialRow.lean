import OneExtraZero

/-! Several exceptional zero columns can use consecutive ranks at one degree-two row. -/
namespace JerryE19
open Finset E19Rank
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private theorem avoid_initial_colors {A : Type*} [DecidableEq A] {D m : ℕ}
    (row : Finset A) (col : A → Fin D) (room : row.card + m ≤ D) :
    ∃ π : Equiv.Perm (Fin D), ∀ e ∈ row, m ≤ (π (col e)).val := by
  classical
  let U := row.image col
  let enum := Fintype.equivFin ↥U
  have size : Fintype.card ↥U + m ≤ D := by
    simp only [Fintype.card_coe]
    exact (Nat.add_le_add_right card_image_le m).trans room
  let dest (i : ↥U) : Fin D := ⟨m+(enum i).val,by have := (enum i).isLt; omega⟩
  have inj : Function.Injective dest := by
    intro i j eq
    exact enum.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  obtain ⟨π,h⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : ↥U → _) dest Subtype.val_injective inj
  refine ⟨π,fun e he => ?_⟩
  let i : ↥U := ⟨col e,mem_image_of_mem _ he⟩
  change m ≤ (π i.val).val
  rw [h i]
  exact Nat.le_add_right .. 

omit [Fintype Y] in
theorem color_of_one_special_row {C : Type*} [Nonempty C]
    (G : Finset (X × Y)) (dx : X → ℕ) (dy : Y → ℕ)
    (k u : ℕ) (hu : 3 ≤ u) (hk : u ≤ k) (star : X) (hs : dx star = 2)
    (T P : Finset Y) (tz : ∀ y ∈ T, dy y=0) (pz : ∀ y ∈ P, dy y=0)
    (idx : Y → ℕ) (ib : ∀ y ∈ P, idx y < P.card)
    (ii : ∀ y ∈ P, ∀ z ∈ P, idx y = idx z → y=z)
    (hcap : T.card = 2*(univ.filter fun x => dx x = 0).card + (univ.filter fun x => dx x = 1).card)
    (maxdx : ∀ x, dx x ≤ 2)
    (rowdeg : ∀ x, (G.filter fun q => q.1 = x).card + dx x ≤ u)
    (coldeg : ∀ y, (G.filter fun q => q.2 = y).card + dy y = k)
    (fullx : ∀ x y, dx x = 0 → (x,y) ∈ G)
    (fully : ∀ x y, dy y = 0 → (x,y) ∈ G)
    (lists : ↥G → Finset C) (bonus : Y → ℕ)
    (budget : ∀ e, k + bonus e.val.2 ≤ (lists e).card + dx e.val.1)
    (special : ∀ y (hy : y∈P), idx y + (k+bonus y) ≤ (lists ⟨(star,y),fully star y (pz y hy)⟩).card + 1)
    (one : ∀ y, 1 ≤ dy y + bonus y)
    (need : ∀ y, dy y + bonus y < 2 → y∈T ∨ y∈P)
    (equitable : ∀ R ⊆ G, (∀ x, (R.filter fun q => q.1 = x).card ≤ u-2) →
      ∃ c : X × Y → Fin (u-2),
        (∀ e ∈ R, ∀ f ∈ R, e.1 = f.1 → c e = c f → e = f) ∧
        ∀ y (i : Fin (u-2)), let F := R.filter fun q => q.2 = y
          let m := (F.filter fun q => c q = i).card
          F.card/(u-2) ≤ m ∧ m ≤ F.card/(u-2)+1) :
    ∃ g : ↥G → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f := by
  classical
  obtain ⟨B,subB,label,slots,binj,_,cols,bdeg⟩ :=
    equality_early_edges G dx T u (by omega) hcap fullx
      (fun y h _ _ _ _ missing _ => (missing (fully _ y (tz y h))).elim)
      (by
        intro x hx
        have pos := card_pos.mpr (show (univ.filter fun x => dx x = 1).Nonempty from
          ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
        exact ⟨y,hy,fully x y (tz y hy)⟩) rowdeg
  let H := P.image (fun y => (star,y))
  have memH {q : X × Y} : q∈H ↔ q.1=star ∧ q.2∈P := by
    rcases q with ⟨x,y⟩
    simp [H,eq_comm,and_comm]
  have subH : H ⊆ G := by
    rintro ⟨x,y⟩ h
    exact fully x y (pz y (memH.mp h).2)
  have hnotB {q : X × Y} (h : q∈H) : q∉B := by
    intro b
    have hl := (slots q b).1
    rw [(memH.mp h).1,hs] at hl
    have := (slots q b).2
    omega
  let A := H ∪ B
  let R := G \ A
  have subA : A ⊆ G := union_subset subH subB
  have subR : R ⊆ G := sdiff_subset
  have rsub : R ⊆ G \ B := fun _ h => mem_sdiff.mpr ⟨subR h,fun b => (mem_sdiff.mp h).2 (mem_union_right _ b)⟩
  have rdeg (x : X) := (card_le_card (filter_subset_filter (fun q => q.1=x) rsub)).trans (bdeg x)
  obtain ⟨col,cinj,eqc⟩ := equitable R subR rdeg
  let W := R.filter fun q => q.1=star
  have room : W.card + P.card ≤ u-2 := by
    have hin : W ∪ H ⊆ (G \ B).filter fun q => q.1=star := by
      intro q h
      rcases mem_union.mp h with h|h
      · exact mem_filter.mpr ⟨rsub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨subH h,hnotB h⟩,(memH.mp h).1⟩
    have dis : Disjoint W H := disjoint_left.mpr (fun _ w h =>
      (mem_sdiff.mp (mem_filter.mp w).1).2 (mem_union_left _ h))
    have hle := (card_le_card hin).trans (bdeg star)
    rw [card_union_of_disjoint dis] at hle
    have hc : H.card=P.card := card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    omega
  obtain ⟨π,away⟩ := avoid_initial_colors W col room
  let act (q : X × Y) := if q∈H then idx q.2+2 else if q∈B then label q else (π (col q)).val+2
  let mark (q : X × Y) := if q∈H then 1 else label q
  let eff := splitLabel A mark (fun q => π (col q))
  let row (e : ↥G) := act e.val - dx e.val.1
  have small {q} (h : q∈A) : mark q < 2 := by
    by_cases hH : q∈H
    · simp [mark,hH]
    · simpa only [mark,if_neg hH] using (slots q ((mem_union.mp h).resolve_left hH)).2
  have hmin (e : ↥G) : dx e.val.1 ≤ act e.val := by
    dsimp only [act]; split
    · have := maxdx e.val.1; omega
    · split
      · next h => exact (slots _ h).1
      · have := maxdx e.val.1; omega
  have shifted (e : ↥G) : row e + dx e.val.1 = act e.val := Nat.sub_add_cancel (hmin e)
  have unique (e f : ↥G) (hl : e.val.1=f.val.1) (ha : act e.val=act f.val) : e=f := by
    have spec {a b : ↥G} (ah : a.val∈H) (hr : a.val.1=b.val.1) (heq : act a.val=act b.val) : a=b := by
      have ai := ib _ (memH.mp ah).2
      by_cases bh : b.val∈H
      · refine Subtype.ext (Prod.ext hr (ii _ (memH.mp ah).2 _ (memH.mp bh).2 ?_))
        simpa [act,ah,bh] using heq
      by_cases bb : b.val∈B
      · have := (slots _ bb).2
        simp only [act,if_pos ah,if_neg bh,if_pos bb] at heq; omega
      · have bR : b.val∈R := mem_sdiff.mpr ⟨b.property,fun h => (mem_union.mp h).elim bh bb⟩
        have := away b.val (mem_filter.mpr ⟨bR,hr.symm.trans (memH.mp ah).1⟩)
        simp only [act,if_pos ah,if_neg bh,if_neg bb] at heq; omega
    by_cases eh : e.val∈H
    · exact spec eh hl ha
    by_cases fh : f.val∈H
    · exact (spec fh hl.symm ha.symm).symm
    by_cases eb : e.val∈B <;> by_cases fb : f.val∈B
    · exact Subtype.ext (binj _ eb _ fb hl (by simpa [act,eh,fh,eb,fb] using ha))
    · have := (slots _ eb).2
      simp only [act,if_neg eh,if_neg fh,if_pos eb,if_neg fb] at ha; omega
    · have := (slots _ fb).2
      simp only [act,if_neg eh,if_neg fh,if_neg eb,if_pos fb] at ha; omega
    · have heq : π (col e.val)=π (col f.val) := Fin.ext (by simpa [act,eh,fh,eb,fb] using ha)
      exact Subtype.ext (cinj _ (mem_sdiff.mpr ⟨e.property,fun h => (mem_union.mp h).elim eh eb⟩) _
        (mem_sdiff.mpr ⟨f.property,fun h => (mem_union.mp h).elim fh fb⟩) hl (π.injective heq))
  let right (e : ↥G) := e.val.2
  have degree (y : Y) : Fintype.card (Fiber right y) + dy y = k := by
    have he := cross_fiber_card G G Subset.rfl y
    have he' : Fintype.card (Fiber right y) = (G.filter fun q => q.2=y).card := by simpa [right] using he
    rw [he']; exact coldeg y
  refine list_coloring_of_effective_prefix (fun e : ↥G => e.val.1) right row (fun e => eff e.val)
    lists k u dy bonus hk ?_ degree ?_ ?_ ?_
  · intro e f hl hr
    exact unique e f hl (by rw [← shifted,← shifted f,hl,hr])
  · intro e
    by_cases h : e.val∈A
    · have := small h; simp only [eff,splitLabel,if_pos h]; omega
    · have := (π (col e.val)).isLt; simp only [eff,splitLabel,if_neg h]; omega
  · intro e
    by_cases eh : e.val∈H
    · obtain ⟨hr,hy⟩ := memH.mp eh
      have m := special _ hy
      have ee : e = ⟨(star,e.val.2),fully star _ (pz _ hy)⟩ := Subtype.ext (Prod.ext hr rfl)
      rw [← ee] at m
      have ea : e.val∈A := mem_union_left _ eh
      have hrow : row e=idx e.val.2 := by
        simp [row,act,eh,hr,hs]
      simpa [hrow,eff,splitLabel,ea,mark,eh,right] using m
    · have hh : act e.val=eff e.val := by
        by_cases eb : e.val∈B <;> simp [act,eff,mark,splitLabel,A,eh,eb]
      have := shifted e
      have hb := budget e
      change k+bonus (right e) ≤ _ at hb
      omega
  · intro y j hj hju
    let F := univ.filter (fun t : Fiber right y => t.val.val ∈ A)
    have ca := cross_fiber_card G A subA y
    change F.card = _ at ca
    have cover : 2 ≤ F.card + dy y + bonus y := by
      by_cases h : dy y+bonus y < 2
      · have edge : (A.filter (fun q => q.2=y)).Nonempty := by
          rcases need y h with yt|yp
          · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (B.filter fun q => q.2=y).card by simp [cols,yt])
            exact ⟨q,mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩⟩
          · exact ⟨(star,y),mem_filter.mpr ⟨mem_union_left _ (memH.mpr ⟨rfl,yp⟩),rfl⟩⟩
        have := card_pos.mpr edge
        have := one y
        omega
      · omega
    have eqF (i : Fin (u-2)) :
        let residual := univ \ F
        let m := (residual.filter (fun t => π (col t.val.val)=i)).card
        residual.card/(u-2) ≤ m ∧ m ≤ residual.card/(u-2)+1 := by
      let i' := π.symm i
      have F' : univ \ F = univ.filter (fun t : Fiber right y => t.val.val ∈ R) := by
        ext t; simp [F,R]
      have M' : (univ \ F).filter (fun t => π (col t.val.val)=i) =
          univ.filter (fun t : Fiber right y => t.val.val ∈ R.filter (fun q => col q=i')) := by
        rw [F']; ext t
        simp only [mem_filter,mem_univ,true_and]
        exact and_congr_right (fun _ => π.eq_symm_apply.symm)
      have reorder : ((R.filter fun q => col q=i').filter (fun q => q.2=y)) =
          (R.filter (fun q => q.2=y)).filter (fun q => col q=i') := by ext; simp; tauto
      dsimp only
      rw [M',F',cross_fiber_card G R subR y,
          cross_fiber_card G _ ((filter_subset _ _).trans subR) y,reorder]
      exact eqc y i'
    have he := prefix_of_equitable_complement k u (dy y) (bonus y) F (fun t => mark t.val.val)
      (fun t => π (col t.val.val)) hu hk (degree y) (fun _ h => small (mem_filter.mp h).2)
      (one y) cover eqF j hj hju
    simpa only [eff,splitLabel,F,mem_filter,mem_univ,true_and] using he

#print axioms color_of_one_special_row
end JerryE19