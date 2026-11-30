import OMAReductions.R_Erdos680_erdos_680_parts_ii_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos680_erdos_680_parts_ii_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨C, hC⟩ := h m hm1
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hn, hk⟩ := hC N
  obtain ⟨k, hk0, hgt⟩ := hN n hn
  obtain ⟨p, hp, hpd, hple⟩ := hk k (Nat.one_le_iff_ne_zero.mpr hk0)
  have h1 : (((n + k).minFac : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpd
  have h2 : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm0]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have h3 : Real.exp ((1 + 1 / (m : ℝ)) * Real.sqrt (k : ℝ)) ≤ Real.exp ((1 + ε) * Real.sqrt (k : ℝ)) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    linarith
  linarith
