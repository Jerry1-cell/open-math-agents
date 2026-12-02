import ZeroOverlap
import ExceptionalAssembly

/-! Ordinary E01 for all zeros except p, with one optional shifted-rank-two edge. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

abbrev zeros (L : Finset (Line n)) (b : Line n) :=
  (outside b).filter fun y => (incident (attached L b) y).card = 0

theorem full_zero_star (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    {y : Fin n} (hy : y ∈ zeros L b) (x : Fin n) (hx : x ∈ b) :
    (x,y) ∈ cross L b := by
  classical
  obtain ⟨hyU,hzero⟩ := mem_filter.mp hy
  have count := degree_column L b hb lin cov y hyU
  rw [hzero,Nat.add_zero] at count
  let star := (cross L b).filter fun e => e.2 = y
  have sub : star ⊆ b ×ˢ {y} := by
    intro e he
    obtain ⟨he,hy'⟩ := mem_filter.mp he
    exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp he).1).1,mem_singleton.mpr hy'⟩
  have eq := eq_of_subset_of_card_le sub (by simpa [star] using count.ge)
  have he : (x,y) ∈ star := eq ▸ mem_product.mpr ⟨hx,mem_singleton_self y⟩
  exact (mem_filter.mp he).1

/-- The ordinary early edges cover Z minus p once each. For the overlap case,
insert h=(xstar,p) with actual shifted rank 2 and effective label 1. The
complement has degree strictly below u−2 at xstar, so its colors can be permuted. -/
theorem zero_deficit_E01 (L : Finset (Line n)) (b : Line n) (hb : b ∈ L)
    (lin : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → (f ∩ g).card ≤ 1)
    (cov : ∀ i j : Fin n, i ≠ j → ∃ f ∈ L, i ∈ f ∧ j ∈ f)
    (p xstar : Fin n) (hp : p ∈ zeros L b) (hx : xstar ∈ b)
    (star : (incident (LU L b) xstar).card = 2)
    (cap : (zeros L b).card = 2*(b.filter fun x => (incident (LU L b) x).card = 0).card +
      (b.filter fun x => (incident (LU L b) x).card = 1).card + 1) :
    ∃ A ⊆ cross L b, ∃ label : Fin n × Fin n → ℕ,
      (∀ e ∈ A, (incident (LU L b) e.1).card ≤ label e ∧ label e < 2) ∧
      (∀ e ∈ A, ∀ f ∈ A, e.1 = f.1 → label e = label f → e = f) ∧
      (∀ x ∈ b, ((A.filter fun e => e.1 = x).image label) = Ico (incident (LU L b) x).card 2) ∧
      (∀ y, (A.filter fun e => e.2 = y).card = if y ∈ (zeros L b).erase p then 1 else 0) ∧
      (∀ x ∈ b, ((cross L b \ A).filter fun e => e.1 = x).card ≤ (outside b).card-2) ∧
      (xstar,p) ∈ cross L b \ A ∧
      ((cross L b \ insert (xstar,p) A).filter fun e => e.1 = xstar).card < (outside b).card-2 := by
  classical
  let d := fun x => (incident (LU L b) x).card
  let S := slots b d
  let D := (zeros L b).erase p
  have countS : S.card = 2*(b.filter fun x => d x = 0).card + (b.filter fun x => d x = 1).card := by
    dsimp only [S,slots]
    rw [card_union_of_disjoint]
    · simp [Nat.mul_comm]
    · apply disjoint_left.mpr
      rintro ⟨x,i⟩ h h'
      simp at h h'
      omega
  have hc : Fintype.card ↥D = Fintype.card ↥S := by
    rw [Fintype.card_coe,Fintype.card_coe,countS]
    have h := card_erase_add_one hp
    change D.card + 1 = (zeros L b).card at h
    change (zeros L b).card = 2*(b.filter fun x => d x = 0).card + (b.filter fun x => d x = 1).card + 1 at cap
    omega
  let m : ↥D ≃ ↥S := Fintype.equivOfCardEq hc
  have adj (y : ↥D) : ((m y).val.1,y.val) ∈ cross L b := by
    have hs := (m y).property
    have hbrow : (m y).val.1 ∈ b := by
      rcases mem_union.mp hs with h | h <;> exact (mem_filter.mp (mem_product.mp h).1).1
    exact full_zero_star L b hb lin cov (mem_erase.mp y.property).2 _ hbrow
  obtain ⟨A,sub,label,small,inj,rows,cols,_⟩ := early_edges_of_slot_bijection L b D d m adj
  have res := residual_row_bound L b lin A sub label rows
  have hA : (xstar,p) ∉ A := by
    intro h
    have hh := small _ h
    change (incident (LU L b) xstar).card ≤ label (xstar,p) ∧ label (xstar,p) < 2 at hh
    omega
  have hs : (xstar,p) ∈ cross L b \ A := mem_sdiff.mpr ⟨full_zero_star L b hb lin cov hp xstar hx,hA⟩
  let row := ((cross L b \ A).filter fun e => e.1 = xstar)
  have hm : (xstar,p) ∈ row := mem_filter.mpr ⟨hs,rfl⟩
  have eq : ((cross L b \ insert (xstar,p) A).filter fun e => e.1 = xstar) = row.erase (xstar,p) := by
    ext; simp [row]; tauto
  refine ⟨A,sub,label,small,inj,rows,cols,res,hs,?_⟩
  rw [eq]
  have hle : row.card ≤ (outside b).card-2 := res xstar hx
  have hminus := card_erase_add_one hm
  omega

end JerryE19.ExceptionalH2

#print axioms JerryE19.ExceptionalH2.zero_deficit_E01
