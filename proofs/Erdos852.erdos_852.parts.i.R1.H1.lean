import OMAReductions.R_Erdos852_erdos_852_parts_i_R1
import Mathlib

-- READY step Erdos852.erdos_852.parts.i.R1.H1 | PR 78126 | by LB1 (claude-code, claude-opus-5-5)

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_i_R1.H1 := by
  rintro ⟨k, X₀, hk, h⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(X₀ : ℝ) + 2, fun x hx => ?_⟩
  have hX0 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hX : X₀ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨n, H, hn, hlog, hinj⟩ := h ⌊x⌋₊ hX
  refine ⟨n, ?_, H, ?_, ?_⟩
  · have : (n : ℝ) < ⌊x⌋₊ := by exact_mod_cast hn
    exact lt_of_lt_of_le this (Nat.floor_le (by linarith))
  · have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpow : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hpow' : x < (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by
      have h1 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hpow
      push_cast at h1
      linarith
    have hlogx : Real.log x < ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) + 1 := by
      have h1 : Real.log x < Real.log ((2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1)) :=
        Real.log_lt_log (by linarith) hpow'
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h3 : (0 : ℝ) ≤ ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) + 1 := by positivity
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_left h2.le h3]
    have hHk : ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (H : ℝ) ^ k := by
      have := Nat.succ_le_of_lt hlog
      exact_mod_cast this
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlt : Real.log x < (H : ℝ) ^ k := lt_of_lt_of_le hlogx hHk
    calc Real.log x ^ (k : ℝ)⁻¹ < ((H : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
          Real.rpow_lt_rpow hlx0 hlt (by positivity)
      _ = H := Real.pow_rpow_inv_natCast (Nat.cast_nonneg H) (by omega)
  · intro a ha b hb hab
    simp only [Set.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj (a - n) (b - n) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel' ha.1, Nat.add_sub_cancel' hb.1]; exact hab)
    · exact hinj (b - n) (a - n) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel' ha.1, Nat.add_sub_cancel' hb.1]; exact hab.symm)
