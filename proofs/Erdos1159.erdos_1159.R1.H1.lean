import OMAReductions.R_Erdos1159_erdos_1159_R1
import Mathlib

open Configuration in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1159_erdos_1159_R1.H1 := by
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, ?_⟩
  intro P L _ _ _ _
  have hP : Fintype.card P = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 :=
    ProjectivePlane.card_points P L
  have hL : Fintype.card L = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 :=
    ProjectivePlane.card_lines P L
  have hq2 : 2 ≤ ProjectivePlane.order P L := ProjectivePlane.one_lt_order P L
  have hpc : ∀ l : L, Fintype.card { p : P // p ∈ l } = ProjectivePlane.order P L + 1 := by
    intro l
    rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card]
  have hlc : ∀ p : P, Fintype.card { l : L // p ∈ l } = ProjectivePlane.order P L + 1 := by
    intro p
    rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card]
  generalize ProjectivePlane.order P L = q at hP hL hq2 hpc hlc
  let eP : P ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hP
  let eL : L ≃ Fin (q ^ 2 + q + 1) := Fintype.equivFinOfCardEq hL
  have hside : ∃ S : Finset (Fin (q ^ 2 + q + 1)), ∀ l,
      1 ≤ (S.filter fun p => eP.symm p ∈ eL.symm l).card ∧
        (S.filter fun p => eP.symm p ∈ eL.symm l).card ≤ C := by
    refine h q hq2 (fun i j => eP.symm i ∈ eL.symm j) ?_ ?_ ?_ ?_
    · intro j
      rw [← hpc (eL.symm j), Fintype.card_subtype]
      exact Finset.card_equiv eP.symm (by simp)
    · intro i
      rw [← hlc (eP.symm i), Fintype.card_subtype]
      exact Finset.card_equiv eL.symm (by simp)
    · intro p₁ p₂ hne
      obtain ⟨l, hl, hu⟩ := HasLines.existsUnique_line P L (eP.symm p₁) (eP.symm p₂)
        (fun hh => hne (eP.symm.injective hh))
      refine ⟨eL l, by simpa using hl, fun j hj => ?_⟩
      have := hu (eL.symm j) hj
      rw [← this]
      simp
    · intro l₁ l₂ hne
      obtain ⟨p, hp, hu⟩ := HasPoints.existsUnique_point P L (eL.symm l₁) (eL.symm l₂)
        (fun hh => hne (eL.symm.injective hh))
      refine ⟨eP p, by simpa using hp, fun j hj => ?_⟩
      have := hu (eP.symm j) hj
      rw [← this]
      simp
  obtain ⟨S, hS⟩ := hside
  · refine ⟨{p | eP p ∈ S}, fun l => ?_⟩
    have key : (({p | eP p ∈ S} : Set P) ∩ {p : P | p ∈ l}).ncard
        = (S.filter fun i => eP.symm i ∈ eL.symm (eL l)).card := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ eP.symm.injective]
      congr 1
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter,
        Equiv.symm_apply_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨eP p, ⟨h1, by simpa using h2⟩, by simp⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
        exact ⟨by simpa using h1, h2⟩
    rw [key]
    exact hS (eL l)
