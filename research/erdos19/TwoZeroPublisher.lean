import TwoTightAssembly
import TwoTightRecolor

/-! The unconditional two-exception geometry and both published engine interfaces. -/
namespace JerryE19.ExceptionalH2
open Finset
open scoped Classical
variable {n : ℕ}

theorem tight_zero_bound_coloring (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (I : Finset (Line n)) (subI : I ⊆ LU L b) (disI : ∀ f ∈ I, Disjoint f b)
    (indI : ∀ f ∈ I, ∀ g ∈ I, f ≠ g → Disjoint f g)
    (lowres : ∀ y ∈ outside b, (incident (attached L b) y).card ≤ 1 →
      (incident (LU L b \ I) y).card ≤ (outside b).card-2)
    (enough : earlyCapacity L b ≤ (ZeroColumns L b).card)
    (tight : (tightZeros L b I).card ≤ earlyCapacity L b+2)
    (engine : PublishedEquitable n) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  apply color_of_at_most_two_extra_tight L b hb large hu sizes lin cov db I subI disI indI lowres enough tight _ engine
  intro x hx sx p hp q hq ne
  obtain ⟨pz,rp⟩ := mem_filter.mp hp
  obtain ⟨qz,rq⟩ := mem_filter.mp hq
  obtain ⟨pu,zp⟩ := mem_filter.mp pz
  obtain ⟨qu,zq⟩ := mem_filter.mp qz
  exact two_tight_recolor L b I x p q hb large hu lin db disI hx pu qu ne sx zp zq rp rq

theorem two_extra_zeros_from_publisher (matching : PublishedMatching n) (equitable : PublishedEquitable n)
    (L : Finset (Line n)) (b : Line n)
    (hb : b ∈ L) (large : n ≤ 2*b.card) (hu : 7 ≤ (outside b).card)
    (sizes : ∀ a ∈ L, 2 ≤ a.card)
    (lin : ∀ a ∈ L, ∀ f ∈ L, a ≠ f → (a ∩ f).card ≤ 1)
    (cov : ∀ x y : Fin n, x ≠ y → ∃ f ∈ L, x ∈ f ∧ y ∈ f)
    (db : ∀ x ∈ b, (incident (LU L b) x).card ≤ 2)
    (cap : (ZeroColumns L b).card =
      2*(b.filter fun x => (incident (LU L b) x).card=0).card +
        (b.filter fun x => (incident (LU L b) x).card=1).card+2) :
    ∃ c : ↥L → Fin n, ∀ A B, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have eq (y : Fin n) : (LU L b).filter (fun a => y ∈ a ∧ (a ∩ b).Nonempty) =
      incident (attached L b) y := by ext; simp [incident,attached]; tauto
  change (ZeroColumns L b).card=earlyCapacity L b+2 at cap
  have excess : earlyCapacity L b < (ZeroColumns L b).card := by omega
  obtain ⟨I,sub,dis,ind,low⟩ := matching L b lin cov (by change 2 ≤ (outside b).card; omega)
    (two_high_of_excess_zeros L b hb large lin excess)
  apply tight_zero_bound_coloring L b hb large hu sizes lin cov db I sub dis ind
  · intro y hy hl
    exact low y hy ((eq y).symm ▸ hl)
  · omega
  · rw [← cap]; exact card_le_card (filter_subset _ _)
  · exact equitable

#print axioms tight_zero_bound_coloring
#print axioms two_extra_zeros_from_publisher
end JerryE19.ExceptionalH2