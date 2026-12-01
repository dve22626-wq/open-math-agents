import OMAStatements.S_oeis_a335139

open OMA.S_oeis_a335139

/-- The first two signed offsets in Dimitris Valianatos's OEIS entry sum to two.
See https://oeis.org/A335139 and its b-file. -/
private theorem partialSum_two : partialSum 2 = 2 := by
  norm_num [partialSum, Finset.sum_range_succ, a, p,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have bound := h.2.2 2 (by decide)
  have hroot : Real.sqrt (2 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  apply (not_lt_of_ge hroot)
  simpa [partialSum_two] using bound
