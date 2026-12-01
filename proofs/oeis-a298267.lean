import OMAStatements.S_oeis_a298267
import Mathlib
open OMA.S_oeis_a298267 PowerSeries

theorem P298267.rec (m : ℕ) :
    a (m + 9) - 2 * a (m + 8) + a (m + 7) - a (m + 2) + 2 * a (m + 1) - a m = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 7 ∧ m = 7 * q + r :=
    ⟨m / 7, m % 7, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 7).symm⟩
  simp only [a]
  grind
theorem OMA.solution : type_of% @OMA.S_oeis_a298267.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [show ∀ F : ℚ⟦X⟧, F * (1 - X) ^ 3 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6) = F - C 2 * (X ^ 1 * F) + X ^ 2 * F - X ^ 7 * F + C 2 * (X ^ 8 * F) - X ^ 9 * F from fun F => by simp only [map_ofNat]; ring,
      show (X * (1 + X) * (3 - 2 * X + 4 * X ^ 2 - 2 * X ^ 3 + 3 * X ^ 4) : ℚ⟦X⟧) = C 3 * X ^ 1 + X ^ 2 + C 2 * X ^ 3 + C 2 * X ^ 4 + X ^ 5 + C 3 * X ^ 6 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
    rcases lt_or_ge n 9 with h | h
    · interval_cases n <;> norm_num [a]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := congrArg (Int.cast : ℤ → ℚ) (P298267.rec m)
    push_cast at this
    simp
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp
  linarith [P298267.rec m]
