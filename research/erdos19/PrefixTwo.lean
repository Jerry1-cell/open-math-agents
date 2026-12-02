import Mathlib.Combinatorics.Hall.Finite

namespace JerryE19

/-- If every demand misses at most one slot, only the full Hall inequality needs checking. -/
theorem prefixTwoSlots {D S : Type*} [Fintype D] [Fintype S] [DecidableEq S]
    (allowed : D → Finset S)
    (hmiss : ∀ y, (Finset.univ \ allowed y).card ≤ 1) :
    (∃ f : D → S, Function.Injective f ∧ ∀ y, f y ∈ allowed y) ↔
      Fintype.card D ≤ (Finset.univ.biUnion allowed).card := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · intro h
    simpa using h Finset.univ
  · intro hall s
    by_cases h : s = Finset.univ
    · simpa [h] using hall
    obtain hs | hs := s.eq_empty_or_nonempty
    · simp [hs]
    obtain ⟨y, hy⟩ := hs
    have hsmall := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, h⟩)
    have htotal := Finset.card_le_univ (Finset.univ.biUnion allowed)
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (allowed y))
    have hsub : allowed y ⊆ s.biUnion allowed := fun _ hz =>
      Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
    have hcount := Finset.card_le_card hsub
    have hmissing := hmiss y
    simp only [Finset.card_univ] at hsmall hsum
    omega

end JerryE19
