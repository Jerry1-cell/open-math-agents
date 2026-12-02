import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace JerryE19
open Finset

/-- An unattached star at w with |U|-1 lines consists of all ordinary
outside pairs through w. The extremal count forces each tail to be a singleton. -/
theorem critical_pairs {V : Type*} [DecidableEq V] (U : Finset V) (w : V)
    (F : Finset (Finset V)) (hw : w ∈ U)
    (lines : ∀ e ∈ F, w ∈ e ∧ e ⊆ U ∧ 2 ≤ e.card)
    (linear : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card ≤ 1)
    (full : F.card = U.card-1) : ∀ p ∈ U, p ≠ w → ({w,p} : Finset V) ∈ F := by
  classical
  have partner (e : ↥F) : ∃ v : ↥(U.erase w), v.val ∈ e.val := by
    obtain ⟨hwe,hU,hs⟩ := lines e.val e.property
    have hc := card_erase_add_one hwe
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (e.val.erase w).card)
    obtain ⟨hvne,hve⟩ := mem_erase.mp hv
    exact ⟨⟨v,mem_erase.mpr ⟨hvne,hU hve⟩⟩,hve⟩
  choose pick hpick using partner
  have unique {e f : ↥F} {v : ↥(U.erase w)} (he : v.val ∈ e.val) (hf : v.val ∈ f.val) :
      e = f := by
    by_contra hn
    have h := linear e.val e.property f.val f.property (fun hv => hn (Subtype.ext hv))
    have hvw := card_le_one.mp h _ (mem_inter.mpr ⟨he,hf⟩) w
      (mem_inter.mpr ⟨(lines _ e.property).1,(lines _ f.property).1⟩)
    exact (mem_erase.mp v.property).1 hvw
  have hin : Function.Injective pick := fun e f he =>
    unique (hpick e) (he ▸ hpick f)
  have hbij := (Fintype.bijective_iff_injective_and_card pick).mpr
    ⟨hin,by simpa only [Fintype.card_coe,card_erase_of_mem hw] using full⟩
  intro p hp hn
  let v : ↥(U.erase w) := ⟨p,mem_erase.mpr ⟨hn,hp⟩⟩
  obtain ⟨e,he⟩ := hbij.2 v
  have heq : e.val = {w,p} := by
    ext z
    constructor
    · intro hz
      by_cases hzw : z = w
      · simp [hzw]
      · let vz : ↥(U.erase w) := ⟨z,mem_erase.mpr ⟨hzw,(lines _ e.property).2.1 hz⟩⟩
        obtain ⟨f,hf⟩ := hbij.2 vz
        have hfe : f = e := unique (v := vz) (hf ▸ hpick f) hz
        have hvz : vz = v := hf.symm.trans ((congrArg pick hfe).trans he)
        have hzp : z = p := congrArg Subtype.val hvz
        simp [hzp]
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact (lines _ e.property).1
      · obtain rfl := mem_singleton.mp hz
        exact (show v.val ∈ e.val from he ▸ hpick e)
  exact heq ▸ e.property

#print axioms critical_pairs

/-- Pair an even set internally. After forcing a W--p line, use this on the
remaining critical vertices when their number is even, or adjoin one unused
outside partner when odd. Every chosen pair then has a critical endpoint. -/
theorem internal_pairing {V : Type*} [DecidableEq V] (R : Finset V)
    (hEven : Even R.card) : ∃ I : Finset (Finset V),
      (∀ e ∈ I, e ⊆ R ∧ e.card = 2) ∧
      (∀ e ∈ I, ∀ f ∈ I, e ≠ f → Disjoint e f) ∧
      ∀ w ∈ R, ∃ e ∈ I, w ∈ e := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hR : R.Nonempty
    · obtain ⟨x,hx⟩ := hR
      have hnum := card_erase_add_one hx
      obtain ⟨m,hm⟩ := hEven
      have hp := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
      obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (R.erase x).card)
      obtain ⟨hne,hyR⟩ := mem_erase.mp hy
      let S := (R.erase x).erase y
      have hsub : S ⊂ R := (Finset.ssubset_iff_of_subset
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))).mpr
        ⟨x,hx,fun h => Finset.notMem_erase x R (Finset.mem_erase.mp h).2⟩
      have hcnt := card_erase_add_one hy
      have hev : Even S.card := by
        refine ⟨m-1,?_⟩
        dsimp [S]
        omega
      obtain ⟨I,hi,hd,hc⟩ := ih S hsub hev
      let a : Finset V := {x,y}
      have ha : a ⊆ R := by
        intro v hv
        rcases mem_insert.mp hv with rfl | h
        · exact hx
        · simpa [mem_singleton.mp h] using hyR
      have dis (f) (hf : f ∈ I) : Disjoint a f := by
        apply disjoint_left.mpr
        intro v hv hvf
        have hs := (hi f hf).1 hvf
        obtain ⟨hvy,hvr⟩ := mem_erase.mp hs
        obtain ⟨hvx,_⟩ := mem_erase.mp hvr
        rcases mem_insert.mp hv with h | h
        · exact hvx h
        · exact hvy (mem_singleton.mp h)
      refine ⟨insert a I,?_,?_,?_⟩
      · intro e he
        rcases mem_insert.mp he with rfl | he
        · exact ⟨ha,card_pair hne.symm⟩
        · exact ⟨(hi e he).1.trans hsub.subset,(hi e he).2⟩
      · intro e he f hf nef
        rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
        · exact (nef rfl).elim
        · exact dis _ hf
        · exact (dis _ he).symm
        · exact hd _ he _ hf nef
      · intro w hw
        by_cases wx : w = x
        · exact ⟨a,mem_insert_self _ _,by simp [a,wx]⟩
        by_cases wy : w = y
        · exact ⟨a,mem_insert_self _ _,by simp [a,wy]⟩
        obtain ⟨f,hf,hv⟩ := hc w (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,hw⟩⟩)
        exact ⟨f,mem_insert_of_mem hf,hv⟩
    · refine ⟨∅,by simp,by simp,?_⟩
      simp [not_nonempty_iff_eq_empty.mp hR]

theorem gain_at_partner (u d attachedFree total remaining : ℕ) (hu : 3 ≤ u)
    (hLow : d ≤ 1) (outsideW : attachedFree ≠ u-1) (decomp : total = attachedFree+d)
    (totalBound : total ≤ u-1) (erased : remaining+1 ≤ total) :
    2 ≤ d + (u-1-remaining) := by omega

#print axioms internal_pairing
end JerryE19
