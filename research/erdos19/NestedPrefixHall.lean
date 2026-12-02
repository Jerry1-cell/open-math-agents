import Mathlib.Combinatorics.Hall.Finite

namespace JerryE19

/-- When each demand misses at most two slots, and each pair of slots is missed
by at most four demands, the only remaining Hall test is the full family. -/
theorem nestedPrefixHall {D S : Type*} [Fintype D] [Fintype S] [DecidableEq S]
    (allowed : D → Finset S) (hsize : 7 ≤ Fintype.card S)
    (hmiss : ∀ y, (Finset.univ \ allowed y).card ≤ 2)
    (hpair : ∀ a b : S, a ≠ b →
      (Finset.univ.filter (fun y : D => a ∉ allowed y ∧ b ∉ allowed y)).card ≤ 4) :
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
    have hslt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, h⟩)
    have hcap := Finset.card_le_univ (Finset.univ.biUnion allowed)
    have ladd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (allowed y))
    have uadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (s.biUnion allowed))
    have hsub : allowed y ⊆ s.biUnion allowed := fun _ hz =>
      Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
    have hcount := Finset.card_le_card hsub
    have hmissing := hmiss y
    simp only [Finset.card_univ] at hslt ladd uadd
    by_contra! hbad
    have htwo : 1 < (Finset.univ \ s.biUnion allowed).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
    have hblocked : s ⊆ Finset.univ.filter (fun z : D => a ∉ allowed z ∧ b ∉ allowed z) := by
      intro z hz
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun hz' => (Finset.mem_sdiff.mp ha).2
        (Finset.mem_biUnion.mpr ⟨z, hz, hz'⟩), fun hz' => (Finset.mem_sdiff.mp hb).2
        (Finset.mem_biUnion.mpr ⟨z, hz, hz'⟩)⟩
    have hfour := (Finset.card_le_card hblocked).trans (hpair a b hab)
    omega

end JerryE19

#print axioms JerryE19.nestedPrefixHall
