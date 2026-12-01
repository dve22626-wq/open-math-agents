import OMAStatements.S_mo_212761

open OMA.S_mo_212761

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212761.main) := by
  intro h
  let e : Fin 1 → Fin 2 × Fin 2 := fun _ => (0, 1)
  let c : Fin 2 → Fin 1 := fun _ => 0
  have hEq := h 2 1 1 e c (by decide) (fun _ _ _ => Subsingleton.elim _ _)
    (by intro i; decide)
  have hdeg : ∀ u : Fin 2, degree e u = 1 := by decide
  have hfrac : ∀ σ, fraction e c σ = 1 := by simp [fraction, c]
  have hexp : expected e c = 1 := by
    classical
    simp [expected, hfrac, Fintype.card_ne_zero]
  have hprop : proposed e c = 2 := by norm_num [proposed, c, hdeg, Fin.sum_univ_two]
  rw [hexp, hprop] at hEq
  linarith
