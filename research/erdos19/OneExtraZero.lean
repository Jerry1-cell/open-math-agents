import CriticalOverlap
import EqualityEarly

namespace JerryE19
open Finset E19Rank
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
/-- Restricting and counting a column commutes with passing to the edge subtype. -/
theorem cross_fiber_card (G H : Finset (X × Y)) (sub : H ⊆ G) (y : Y) :
    (univ.filter (fun t : Fiber (fun e : ↥G => e.val.2) y => t.val.val ∈ H)).card =
      (H.filter fun e => e.2 = y).card := by
  apply card_bij (fun e _ => e.val.val)
  · exact fun e h => mem_filter.mpr ⟨(mem_filter.mp h).2,e.property⟩
  · exact fun _ _ _ _ h => Subtype.ext (Subtype.ext h)
  · intro q h
    obtain ⟨hq,hy⟩ := mem_filter.mp h
    let t : Fiber (fun e : ↥G => e.val.2) y := ⟨⟨q,sub hq⟩,hy⟩
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩

/-- The data left by the matching in @animeinc's #972900. An extra zero p
can be accommodated by one list of size k on a degree-two row. -/
theorem color_of_one_extra_zero {C : Type*} [Nonempty C]
    (G : Finset (X × Y)) (dx : X → ℕ) (dy : Y → ℕ)
    (k u : ℕ) (hu : 3 ≤ u) (hk : u ≤ k) (star : X) (p : Y)
    (hs : dx star = 2) (hp : dy p = 0)
    (cap : (univ.filter (fun y => dy y = 0)).card =
      2*(univ.filter fun x => dx x = 0).card + (univ.filter fun x => dx x = 1).card + 1)
    (maxdx : ∀ x, dx x ≤ 2)
    (rowdeg : ∀ x, (G.filter fun q => q.1 = x).card + dx x ≤ u)
    (coldeg : ∀ y, (G.filter fun q => q.2 = y).card + dy y = k)
    (fullx : ∀ x y, dx x = 0 → (x,y) ∈ G)
    (fully : ∀ x y, dy y = 0 → (x,y) ∈ G)
    (lists : ↥G → Finset C)
    (budget : ∀ e, k + (if dy e.val.2 ≤ 1 then 1 else 0) ≤ (lists e).card + dx e.val.1)
    (special : k ≤ (lists ⟨(star,p),fully star p hp⟩).card)
    (equitable : ∀ R ⊆ G, (∀ x, (R.filter fun q => q.1 = x).card ≤ u-2) →
      ∃ c : X × Y → Fin (u-2),
        (∀ e ∈ R, ∀ f ∈ R, e.1 = f.1 → c e = c f → e = f) ∧
        ∀ y (i : Fin (u-2)), let F := R.filter fun q => q.2 = y
          let m := (F.filter fun q => c q = i).card
          F.card/(u-2) ≤ m ∧ m ≤ F.card/(u-2)+1) :
    ∃ g : ↥G → C, (∀ e, g e ∈ lists e) ∧
      ∀ e f, e ≠ f → (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f := by
  classical
  let Z := univ.filter fun y => dy y = 0
  let T := Z.erase p
  have hpZ : p ∈ Z := mem_filter.mpr ⟨mem_univ _,hp⟩
  have hc := card_erase_add_one hpZ
  have hcap : T.card = 2*(univ.filter fun x => dx x = 0).card +
      (univ.filter fun x => dx x = 1).card := by
    change T.card + 1 = Z.card at hc
    change Z.card = _ at cap
    omega
  have hzero {y} (h : y ∈ T) : dy y = 0 := (mem_filter.mp (mem_erase.mp h).2).2
  obtain ⟨B,subB,label,slots,binj,_,cols,bdeg⟩ :=
    equality_early_edges G dx T u (by omega) hcap fullx
      (fun y h _ _ _ _ missing _ => (missing (fully _ y (hzero h))).elim)
      (by
        intro x hx
        have pos := card_pos.mpr (show (univ.filter fun x => dx x = 1).Nonempty from
          ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
        exact ⟨y,hy,fully x y (hzero hy)⟩) rowdeg
  let h : X × Y := (star,p)
  have hG : h ∈ G := fully star p hp
  have hB : h ∉ B := by
    intro hz
    have hh := slots h hz
    change dx star ≤ label h ∧ label h < 2 at hh
    omega
  let A := insert h B
  let R := G \ A
  have subA : A ⊆ G := insert_subset hG subB
  have subR : R ⊆ G := sdiff_subset
  have rsub : R ⊆ G \ B := fun _ ht => mem_sdiff.mpr ⟨(mem_sdiff.mp ht).1,fun hh => (mem_sdiff.mp ht).2 (mem_insert_of_mem hh)⟩
  have rdeg (x : X) : (R.filter fun q => q.1=x).card ≤ u-2 :=
    (card_le_card (filter_subset_filter _ rsub)).trans (bdeg x)
  obtain ⟨col,cinj,eqc⟩ := equitable R subR rdeg
  have hD : 0 < u-2 := by omega
  have spare : (R.filter fun q => q.1=star).card < u-2 := by
    have hmem : h ∈ (G \ B).filter (fun q => q.1=star) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨hG,hB⟩,rfl⟩
    have lt : (R.filter fun q => q.1=star) ⊂ ((G \ B).filter fun q => q.1=star) := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset_filter _ rsub,?_⟩
      intro heq
      have hz := (mem_filter.mp (heq ▸ hmem : h ∈ R.filter fun q => q.1=star)).1
      exact (mem_sdiff.mp hz).2 (mem_insert_self ..)
    exact (card_lt_card lt).trans_le (bdeg star)
  obtain ⟨π,away⟩ := permute_tail_away_from_zero hD _ col spare
  let act (q : X × Y) := if q ∈ A then (if q = h then 2 else label q) else (π (col q)).val+2
  let eff (q : X × Y) := if q ∈ A then (if q = h then 1 else label q) else (π (col q)).val+2
  let row (e : ↥G) := act e.val - dx e.val.1
  have small {q} (hq : q ∈ A) : (if q=h then 1 else label q) < 2 := by
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · simp [show q ≠ h from fun he => hB (he ▸ hq),(slots q hq).2]
  have ah : h ∈ A := mem_insert_self ..
  have hmin (e : ↥G) : dx e.val.1 ≤ act e.val := by
    by_cases he : e.val ∈ A
    · rcases mem_insert.mp he with heq | heB
      · simp [act,heq,ah,h,hs]
      · simp [act,he,show e.val ≠ h from fun t => hB (t ▸ heB),(slots _ heB).1]
    · have := maxdx e.val.1
      simp only [act,if_neg he]; omega
  have shifted (e : ↥G) : row e + dx e.val.1 = act e.val := Nat.sub_add_cancel (hmin e)
  have unique (e f : ↥G) (hl : e.val.1=f.val.1) (ha : act e.val=act f.val) : e=f := by
    have special_unique (q : ↥G) (hx : q.val.1=star) (haq : act q.val=2) : q.val=h := by
      by_cases eq : q.val=h
      · exact eq
      by_cases hq : q.val ∈ A
      · have qb := (mem_insert.mp hq).resolve_left eq
        have lt := (slots _ qb).2
        simp only [act,if_pos hq,if_neg eq] at haq
        omega
      · have bad := away q.val (mem_filter.mpr ⟨mem_sdiff.mpr ⟨q.property,hq⟩,hx⟩)
        simp only [act,if_neg hq] at haq
        exact (bad (Fin.ext (by change (π (col q.val)).val = 0; omega))).elim
    have ah2 : act h=2 := by simp [act,ah]
    by_cases eh : e.val=h
    · exact Subtype.ext (eh.trans (special_unique f (hl.symm.trans (congrArg Prod.fst eh))
          (ha.symm.trans ((congrArg act eh).trans ah2))).symm)
    by_cases fh : f.val=h
    · exact Subtype.ext ((special_unique e (hl.trans (congrArg Prod.fst fh))
          (ha.trans ((congrArg act fh).trans ah2))).trans fh.symm)
    by_cases he : e.val ∈ A <;> by_cases hf : f.val ∈ A
    · exact Subtype.ext (binj _ ((mem_insert.mp he).resolve_left eh) _
        ((mem_insert.mp hf).resolve_left fh) hl (by simpa [act,he,hf,eh,fh] using ha))
    · have := (slots _ ((mem_insert.mp he).resolve_left eh)).2
      simp only [act,if_pos he,if_neg hf,if_neg eh] at ha; omega
    · have := (slots _ ((mem_insert.mp hf).resolve_left fh)).2
      simp only [act,if_neg he,if_pos hf,if_neg fh] at ha; omega
    · have heq : π (col e.val) = π (col f.val) := Fin.ext (by simpa [act,he,hf] using ha)
      exact Subtype.ext (cinj _ (mem_sdiff.mpr ⟨e.property,he⟩) _
        (mem_sdiff.mpr ⟨f.property,hf⟩) hl (π.injective heq))
  let right (e : ↥G) := e.val.2
  let bonus (y : Y) : ℕ := if dy y ≤ 1 then 1 else 0
  have degree (y : Y) : Fintype.card (Fiber right y) + dy y = k := by
    have he := cross_fiber_card G G Subset.rfl y
    have he' : Fintype.card (Fiber right y) = (G.filter fun q => q.2=y).card := by simpa [right] using he
    rw [he']; exact coldeg y
  refine list_coloring_of_effective_prefix (fun e : ↥G => e.val.1) right row (fun e => eff e.val)
    lists k u dy bonus hk ?_ degree ?_ ?_ ?_
  · intro e f hl hr
    exact unique e f hl (by rw [← shifted,← shifted f,hl,hr])
  · intro e
    by_cases he : e.val ∈ A
    · have := small he
      simp only [eff,if_pos he]; omega
    · have := (π (col e.val)).isLt
      simp only [eff,if_neg he]; omega
  · intro e
    by_cases eq : e.val=h
    · have e_eq : e = ⟨h,hG⟩ := Subtype.ext eq
      subst e
      simpa [row,act,eff,ah,h,right,hs,hp,bonus,Nat.add_comm] using Nat.add_le_add_left special 1
    · have hh : act e.val=eff e.val := by simp [act,eff,eq]
      have hs' := shifted e
      have hb := budget e
      change k + bonus (right e) ≤ _ at hb
      omega
  · intro y j hj hju
    let F := univ.filter (fun t : Fiber right y => t.val.val ∈ A)
    have ca := cross_fiber_card G A subA y
    change F.card = _ at ca
    have cover : 2 ≤ F.card + dy y + bonus y := by
      by_cases z : dy y = 0
      · have edge : (A.filter (fun q => q.2=y)).Nonempty := by
          by_cases yp : y=p
          · exact ⟨h,mem_filter.mpr ⟨ah,yp.symm⟩⟩
          · have yt : y ∈ T := mem_erase.mpr ⟨yp,mem_filter.mpr ⟨mem_univ _,z⟩⟩
            obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (B.filter fun q => q.2=y).card by simp [cols,yt])
            exact ⟨q,mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩⟩
        have := card_pos.mpr edge
        have hbonus : bonus y = 1 := by simp [bonus,z]
        omega
      · dsimp [bonus]; split <;> omega
    have one : 1 ≤ dy y + bonus y := by dsimp [bonus]; split <;> omega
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
    have he := prefix_of_equitable_complement k u (dy y) (bonus y) F
      (fun t => if t.val.val=h then 1 else label t.val.val) (fun t => π (col t.val.val))
      hu hk (degree y) (fun t ht => small (mem_filter.mp ht).2) one cover eqF j hj hju
    simpa only [splitLabel,F,eff,mem_filter,mem_univ,true_and] using he

#print axioms color_of_one_extra_zero
end JerryE19
