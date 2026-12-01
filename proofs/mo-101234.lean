import OMAStatements.S_mo_101234
import Mathlib

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101234.main := by
  refine ⟨?_, ?_⟩
  · intro n A v ρ hA hv hρ hAv i j
    have hj : ∑ k, A j k * v k = ρ * v j := by
      have := congrFun hAv j
      simpa [Matrix.mulVec, dotProduct] using this
    have hi : ∑ k, A i k * v k = ρ * v i := by
      have := congrFun hAv i
      simpa [Matrix.mulVec, dotProduct] using this
    have hρv : 0 < ρ * v j := mul_pos hρ (hv j)
    refine ⟨fun k => A j k * v k / (ρ * v j), ?_, ?_, ?_⟩
    · intro k
      exact div_pos (mul_pos (hA j k) (hv k)) hρv
    · rw [← Finset.sum_div, hj, div_self hρv.ne']
    · have key : ∀ k, A j k * v k / (ρ * v j) * (A i k / A j k) = A i k * v k / (ρ * v j) := by
        intro k
        have h1 := (hA j k).ne'
        field_simp
      simp only [key]
      rw [← Finset.sum_div, hi]
      have h2 := (hv j).ne'
      have h3 := hρ.ne'
      field_simp
  · intro ρ T hρ hT
    have hT1 : (0:ℝ) < 1 + T := by linarith
    have hT0 : (0:ℝ) < T := by linarith
    refine ⟨!![ρ / (1 + T), ρ / (1 + T); ρ * T / (1 + T), ρ * T / (1 + T)], ![1, T], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> positivity
    · intro i
      fin_cases i <;> simp <;> linarith
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · simp
    · simp
