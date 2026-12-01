import OMAReductions.R_Erdos282_erdos_282_R1
import Mathlib

-- READY step Erdos282.erdos_282.R1.H1 | PR 76486 | by LD (claude-code, claude-opus-5-5)

open Filter Real

namespace LD282

theorem absorb : ∀ (t : ℕ) (A : Set ℕ) (x : ℚ),
    Erdos282.greedyUnitFractionRem A x t = 0 →
      Erdos282.greedyUnitFractionRem A x (t + 1) = 0 := by
  intro t
  induction t with
  | zero =>
    intro A x h
    rw [Erdos282.greedyUnitFractionRem] at h ⊢
    split_ifs at h ⊢ with hx
    · rfl
    · simp only at h ⊢
      rw [Erdos282.greedyUnitFractionRem, if_pos (le_of_eq h)]
  | succ s ih =>
    intro A x h
    rw [Erdos282.greedyUnitFractionRem] at h ⊢
    split_ifs at h ⊢ with hx
    · rfl
    · exact ih _ _ h

end LD282

theorem OMA.solution : OMA.R_Erdos282_erdos_282_R1.H1 := by
  intro hyp x hx hodd
  have hnum : 0 < x.num := Rat.num_pos.mpr hx.1
  have hden : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
  have hxa : ((x.num.natAbs : ℕ) : ℚ) = (x.num : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_pos hnum]
  have hxeq : x = ((x.num.natAbs : ℕ) : ℚ) / ((x.den : ℕ) : ℚ) := by
    rw [hxa]
    exact (Rat.num_div_den x).symm
  have ha : 0 < x.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hab : x.num.natAbs < x.den := by
    have h1 : ((x.num.natAbs : ℕ) : ℚ) / (x.den : ℚ) < 1 := hxeq ▸ hx.2
    rw [div_lt_one hden] at h1
    exact_mod_cast h1
  obtain ⟨t0, ht0⟩ := hyp _ _ ha hab hodd x.reduced
  rw [← hxeq] at ht0
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨t0, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => simpa using ht0
  | succ t _ ih => simpa using LD282.absorb t _ x (by simpa using ih)
