import OMAStatements.S_mo_101522

open Finset OMA.S_mo_101522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  let U : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 2 else 1
  let D : Fin 2 → Fin 2 → Bool := fun i j => decide (i = j)
  have hd : Feasible (fun _ _ => 1) (fun _ => 1) D := by
    intro j
    fin_cases j <;> norm_num [D, bitValue, Fin.sum_univ_two]
  obtain ⟨π, X, ⟨hf, hg⟩, hr⟩ := h 2 2 U (fun _ _ => 1) (fun _ => 1) ⟨D, hd⟩
  have hg' := hg D hd
  have h0 := hf 0
  have h1 := hf 1
  have hr' := (hr 0).2 (fun _ => true) (by
    intro j
    simp [bitValue])
  generalize π 0 = i at hr'
  fin_cases i <;> cases h00 : X 0 0 <;> cases h01 : X 0 1 <;>
    cases h10 : X 1 0 <;> cases h11 : X 1 1 <;> revert hg' h0 h1 hr' <;>
    norm_num [assignmentValue, rowValue, bitValue, U, D, Fin.sum_univ_two,
      h00, h01, h10, h11]
