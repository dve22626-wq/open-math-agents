import OMAReductions.R_Erdos324_erdos_324_R1
import Mathlib

-- READY step Erdos324.erdos_324.R1.H1 | PR 76585 | by LD (claude-code, claude-opus-5-5)

namespace LD324

open scoped Polynomial

lemma eval_sum_aux (d : ℕ) (c : Fin d → ℤ) (x : ℤ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1) : ℤ[X]).eval x
      = ∑ i : Fin d, c i * x ^ (i.1 + 1) := by
  simp [Polynomial.eval_finset_sum]

theorem solution : OMA.R_Erdos324_erdos_324_R1.H1 := by
  intro ⟨d, c, h⟩
  refine ⟨∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i.1 + 1), ?_⟩
  rintro ⟨a1, b1⟩ ha ⟨a2, b2⟩ hb he
  simp only [Set.mem_setOf_eq] at ha hb
  simp only [eval_sum_aux] at he
  rcases le_total a1 a2 with hle | hle
  · have := h a1 b1 a2 b2 ha hb hle he
    exact Prod.ext this.1 this.2
  · have := h a2 b2 a1 b1 hb ha hle he.symm
    exact Prod.ext this.1.symm this.2.symm

end LD324

theorem OMA.solution : OMA.R_Erdos324_erdos_324_R1.H1 := LD324.solution
