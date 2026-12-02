import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace E19Rank
variable {E X Y : Type*}

def Prefers (left : E → X) (right : E → Y) (rowRank colRank : E → ℕ) (e f : E) : Prop :=
  (left e = left f ∧ rowRank f < rowRank e) ∨ (right e = right f ∧ colRank f < colRank e)

-- The antitone acceptance operators follow @harshshah1618's OMA.StableExistence in
-- proofs/LennonPittel.lennon_pittel_conjecture.R1.H1.lean; both operators
-- are restricted to the eligible edges, so the kernel may be partial.
private def accept (S : Finset E) {V : Type*} (side : E → V) (rank : E → ℕ)
    (T : Set E) : Set E :=
  {e | e ∈ S ∧ ∀ f ∈ T, side f = side e → rank e ≤ rank f}

private theorem accept_anti (S : Finset E) {V : Type*} (side : E → V) (rank : E → ℕ) :
    Antitone (accept S side rank) :=
  fun _ _ h _ he => ⟨he.1, fun f hf => he.2 f (h hf)⟩

private theorem best (S : Finset E) {V : Type*} (side : E → V) (rank : E → ℕ)
    (T : Set E) (hT : T ⊆ ↑S) {e : E} (he : e ∈ T) :
    ∃ f ∈ T, f ∈ accept S side rank T ∧ side f = side e ∧ rank f ≤ rank e := by
  classical
  let t := S.filter fun f => f ∈ T ∧ side f = side e
  have h : e ∈ t := Finset.mem_filter.mpr ⟨hT he, he, rfl⟩
  obtain ⟨f, hf, hm⟩ := t.exists_min_image rank ⟨e,h⟩
  obtain ⟨hfS,hfT,hs⟩ := Finset.mem_filter.mp hf
  exact ⟨f,hfT,⟨hfS, fun g hg hgf => hm g
    (Finset.mem_filter.mpr ⟨hT hg,hg,hgf.trans hs⟩)⟩,hs,hm e h⟩

theorem sparse_kernel (left : E → X) (right : E → Y) (rowRank colRank : E → ℕ)
    (rows_strict : ∀ e f, left e = left f → rowRank e = rowRank f → e = f)
    (cols_strict : ∀ e f, right e = right f → colRank e = colRank f → e = f)
    (S : Finset E) : ∃ M ⊆ S,
    (∀ e ∈ M, ∀ f ∈ M, (left e = left f ∨ right e = right f) → e = f) ∧
    ∀ e ∈ S, e ∉ M → ∃ f ∈ M, Prefers left right rowRank colRank e f := by
  classical
  let a := accept S left rowRank
  let b := accept S right colRank
  let op : Set E →o Set E := ⟨fun Y => b (a Y),
    (accept_anti S right colRank).comp (accept_anti S left rowRank)⟩
  let Y := op.lfp
  let X := a Y
  have hfix : Y = b X := op.map_lfp.symm
  have hX : X ⊆ ↑S := fun _ he => he.1
  have hY : Y ⊆ ↑S := fun e he => (show e ∈ b X from hfix ▸ he).1
  let M := S.filter fun e => e ∈ X ∧ e ∈ Y
  have memM (e : E) : e ∈ M ↔ e ∈ X ∧ e ∈ Y :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hX h.1,h⟩⟩
  refine ⟨M,Finset.filter_subset _ _,?_,?_⟩
  · intro e he f hf h
    obtain ⟨heX,heY⟩ := (memM e).mp he
    obtain ⟨hfX,hfY⟩ := (memM f).mp hf
    rcases h with hl | hr
    · exact rows_strict _ _ hl (le_antisymm (heX.2 _ hfY hl.symm) (hfX.2 _ heY hl))
    · rw [hfix] at heY hfY
      exact cols_strict _ _ hr (le_antisymm (heY.2 _ hfX hr.symm) (hfY.2 _ heX hr))
  · intro e he hm
    by_cases hx : e ∈ X
    · have hbad : e ∉ b X := fun h => hm ((memM e).mpr ⟨hx,hfix.symm ▸ h⟩)
      have hex : ∃ g ∈ X, right g = right e ∧ colRank g < colRank e := by
        by_contra! hn
        exact hbad ⟨he, fun g hg hs => hn g hg hs⟩
      obtain ⟨g,hg,hge,hr⟩ := hex
      obtain ⟨f,hf,hfb,hfg,hfr⟩ := best S right colRank X hX hg
      exact ⟨f,(memM f).mpr ⟨hf,hfix.symm ▸ hfb⟩,
        Or.inr ⟨(hfg.trans hge).symm,lt_of_le_of_lt hfr hr⟩⟩
    · have hex : ∃ g ∈ Y, left g = left e ∧ rowRank g < rowRank e := by
        by_contra! hn
        exact hx ⟨he, fun g hg hs => hn g hg hs⟩
      obtain ⟨g,hg,hge,hr⟩ := hex
      obtain ⟨f,hf,hfa,hfg,hfr⟩ := best S left rowRank Y hY hg
      exact ⟨f,(memM f).mpr ⟨hfa,hf⟩,
        Or.inl ⟨(hfg.trans hge).symm,lt_of_le_of_lt hfr hr⟩⟩

private theorem side_count [DecidableEq X] (S : Finset E) (side : E → X) (rank : E → ℕ)
    (strict : ∀ e f, side e = side f → rank e = rank f → e = f) (e : E) :
    let t := S.filter fun f => side e = side f ∧ rank f < rank e
    t.card ≤ rank e := by
  classical
  dsimp only
  let t := S.filter fun f => side e = side f ∧ rank f < rank e
  have hi : Set.InjOn rank ↑t := by
    intro f hf g hg h
    exact strict _ _ ((Finset.mem_filter.mp hf).2.1.symm.trans
      (Finset.mem_filter.mp hg).2.1) h
  have hs : t.image rank ⊆ Finset.range (rank e) := by
    intro i h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
  simpa only [Finset.card_image_of_injOn hi, Finset.card_range] using Finset.card_le_card hs

/-- Strictly smaller ranks are preferred on both sides. Ranks need not be consecutive.
The proof iterates stable kernels of the subgraphs admitting the chosen color. -/
theorem rank_sum_list_coloring {C : Type*} [Nonempty C]
    (S : Finset E) (left : E → X) (right : E → Y) (rowRank colRank : E → ℕ)
    (row_strict : ∀ e f, left e = left f → rowRank e = rowRank f → e = f)
    (col_strict : ∀ e f, right e = right f → colRank e = colRank f → e = f)
    (lists : E → Finset C) (bounds : ∀ e ∈ S, rowRank e + colRank e < (lists e).card) :
    ∃ g : E → C, (∀ e ∈ S, g e ∈ lists e) ∧
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → (left e = left f ∨ right e = right f) → g e ≠ g f := by
  classical
  let pref := Prefers left right rowRank colRank
  let nb (s : Finset E) (e : E) := s.filter (pref e)
  have initial (e) : (nb S e).card ≤ rowRank e + colRank e := by
    have ha := side_count S left rowRank row_strict e
    have hb := side_count S right colRank col_strict e
    let A := S.filter fun f => left e = left f ∧ rowRank f < rowRank e
    let B := S.filter fun f => right e = right f ∧ colRank f < colRank e
    have hsub : nb S e ⊆ A ∪ B := by
      intro f hf
      obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hf
      rcases hp with hl | hr
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hs,hl⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hs,hr⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (Nat.add_le_add ha hb))
  replace bounds : ∀ e ∈ S, (nb S e).card < (lists e).card :=
    fun e he => (initial e).trans_lt (bounds e he)
  clear initial
  induction S using Finset.strongInductionOn generalizing lists with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨c,hc⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (bounds a ha))
      let eligible := S.filter fun e => c ∈ lists e
      obtain ⟨M,hM,hind,hab⟩ := sparse_kernel left right rowRank colRank row_strict col_strict eligible
      have hMS : M ⊆ S := hM.trans (Finset.filter_subset _ _)
      have hmne : M.Nonempty := by
        by_cases ham : a ∈ M
        · exact ⟨a,ham⟩
        · obtain ⟨f,hf,_⟩ := hab a (Finset.mem_filter.mpr ⟨ha,hc⟩) ham
          exact ⟨f,hf⟩
      let T := S \ M
      have hsub : T ⊂ S := by
        obtain ⟨f,hf⟩ := hmne
        exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
          ⟨f,hMS hf,fun h => (Finset.mem_sdiff.mp h).2 hf⟩
      have residual (e) (he : e ∈ T) : (nb T e).card < ((lists e).erase c).card := by
        obtain ⟨heS,heM⟩ := Finset.mem_sdiff.mp he
        have hle : nb T e ⊆ nb S e := Finset.filter_subset_filter _ hsub.subset
        by_cases hce : c ∈ lists e
        · obtain ⟨f,hf,hp⟩ := hab e (Finset.mem_filter.mpr ⟨heS,hce⟩) heM
          have hlt : nb T e ⊂ nb S e :=
            (Finset.ssubset_iff_of_subset hle).mpr
              ⟨f,Finset.mem_filter.mpr ⟨hMS hf,hp⟩,fun h =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hf⟩
          have := Finset.card_lt_card hlt
          have := Finset.card_erase_add_one hce
          have := bounds e heS
          omega
        · rw [Finset.erase_eq_of_notMem hce]
          exact (Finset.card_le_card hle).trans_lt (bounds e heS)
      obtain ⟨g,hg,hproper⟩ := ih T hsub (fun e => (lists e).erase c) residual
      refine ⟨fun e => if e ∈ M then c else g e, ?_, ?_⟩
      · intro e he
        change (if e ∈ M then c else g e) ∈ lists e
        split_ifs with hm
        · exact (Finset.mem_filter.mp (hM hm)).2
        · exact (Finset.mem_erase.mp (hg e (Finset.mem_sdiff.mpr ⟨he,hm⟩))).2
      · intro e he f hf hne hadj
        by_cases em : e ∈ M <;> by_cases fm : f ∈ M <;> simp only [em,fm,if_true,if_false]
        · exact (hne (hind e em f fm hadj)).elim
        · exact (Finset.mem_erase.mp (hg f (Finset.mem_sdiff.mpr ⟨hf,fm⟩))).1.symm
        · exact (Finset.mem_erase.mp (hg e (Finset.mem_sdiff.mpr ⟨he,em⟩))).1
        · exact hproper e (Finset.mem_sdiff.mpr ⟨he,em⟩) f (Finset.mem_sdiff.mpr ⟨hf,fm⟩) hne hadj
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => Classical.arbitrary C,by simp,by simp⟩

#print axioms rank_sum_list_coloring
end E19Rank
