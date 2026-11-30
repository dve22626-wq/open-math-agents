import OMAStatements.S_mo_139700
import Mathlib

open OMA.S_mo_139700

theorem OMA.solution : type_of% @OMA.S_mo_139700.main := by
  intro n θ c
  have E (x : ℝ) : (1 + Real.cos x) ^ 2 = 4 ↔ ∃ k : ℤ, x = 2 * Real.pi * k := by
    refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
    · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff x).1
        (by nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x])
      exact ⟨k, by rw [← hk]; ring⟩
    · rw [(Real.cos_eq_one_iff x).2 ⟨k, by rw [hk]; ring⟩]
      norm_num
  have hle : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (1 + Real.cos (θ p.1 - θ p.2)) ^ 2 ≤ 4 := fun p _ => by
    nlinarith [Real.cos_le_one (θ p.1 - θ p.2), Real.neg_one_le_cos (θ p.1 - θ p.2)]
  unfold P
  simp only [sub_self, Real.cos_zero, show (1 + 1 : ℝ) ^ 2 = 4 by norm_num]
  refine ⟨Finset.sum_le_sum hle, (Finset.sum_eq_sum_iff_of_le hle).trans
    ⟨fun h i j => ?_, fun h p _ => (E _).2 (h _ _)⟩⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (E _).1 (h (i, j) (by simp [hij]))
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := (E _).1 (h (j, i) (by simp [hij]))
    exact ⟨-k, by push_cast; linarith⟩
