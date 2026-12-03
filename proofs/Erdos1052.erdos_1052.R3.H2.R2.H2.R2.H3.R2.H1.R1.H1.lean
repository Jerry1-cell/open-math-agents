import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1

/-! The ancestor reduction credited to @Salofe identifies the full unitary-divisor
sum with both the prime-power product and the proper-divisor sum plus n. -/
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R1.H1 := by
  intro n
  constructor
  · exact fun h => ⟨h.2, ucnt1052_formula n h⟩
  · rintro ⟨hn, hprod⟩
    refine ⟨?_, hn⟩
    have h := ucnt1052_sum_all n hn
    rw [ucnt1052_sum_eq_prod n hn, hprod] at h
    omega
