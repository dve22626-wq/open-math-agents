import FormalConjectures.OpenQuantumProblems.«23»

/-!
The original proof is by @iskan-ai, with earlier shortenings by @jacklarmer and @suii00.
This shortening by @AlfredMelson retains their case analysis and polynomial normalization.
Unfolding the amplitudes and cube root directly removes five intermediate facts.
-/

open OpenQuantumProblem23 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, pow_two, ω, sicOverlapSq] <;>
    ring_nf <;>
    norm_num [tetraA, tetraB, Real.sq_sqrt, div_pow, mul_pow,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 ∧ x ^ 6 = (x ^ 2) ^ 3 by intro; constructor <;> ring] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]
