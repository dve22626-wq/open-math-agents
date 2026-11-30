import OMAStatements.S_mo_355624

-- Credit: @dve22626-wq
-- Source: https://mathoverflow.net/questions/355624, Question 1.
-- The products row i * col j supply nine independent central directions.
namespace HochschildExample

inductive Symbol
  | unit | absorb | row (i : Fin 3) | col (j : Fin 3) | cell (p : Fin 3 × Fin 3)
  deriving DecidableEq, Fintype

private def product : Symbol → Symbol → Symbol
  | .unit, b => b
  | a, .unit => a
  | .row i, .col j => .cell (i, j)
  | _, _ => .absorb

instance : Monoid Symbol where
  mul := product
  one := .unit
  one_mul _ := rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

noncomputable section

abbrev A := MonoidAlgebra ℚ Symbol
abbrev Positions := Fin 3 × Fin 3
abbrev central := Subalgebra.center ℚ A
abbrev commutators := Submodule.span ℚ {x : A | ∃ a b : A, x = a * b - b * a}

private def e (s : Symbol) : A := MonoidAlgebra.single s 1

private def centralCell (p : Positions) : central :=
  ⟨e (.cell p), Subalgebra.mem_center_iff.mpr fun b =>
    (MonoidAlgebra.single_commute (m := Symbol.cell p) (r := (1 : ℚ))
      (fun s => by cases s <;> rfl) (fun _ => Commute.one_left _) b).eq.symm⟩

private def commutatorCell (p : Positions) : commutators :=
  ⟨e (.cell p) - e .absorb, Submodule.subset_span
    ⟨e (.row p.1), e (.col p.2), by
      simp only [e, MonoidAlgebra.single_mul_single, mul_one]
      rfl⟩⟩

private def readCell (p : Positions) : A →ₗ[ℚ] ℚ :=
  (Finsupp.lapply (.cell p)).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private theorem cellIndependent {V : Type} [AddCommGroup V] [Module ℚ V]
    (v : Positions → V) (read : Positions → V →ₗ[ℚ] ℚ)
    (h : ∀ i j, read i (v j) = if j = i then 1 else 0) : LinearIndependent ℚ v := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have eq := congrArg (read i) hg
  simpa [map_sum, map_smul, h, Finset.sum_ite_eq'] using eq

private theorem centerBound : 9 ≤ Module.finrank ℚ central := by
  have h := cellIndependent centralCell
    (fun p => (readCell p).comp central.toSubmodule.subtype) (by
      intro i j
      change (Finsupp.single (Symbol.cell j) (1 : ℚ)) (Symbol.cell i) = _
      simp [Finsupp.single_apply])
  simpa using h.fintype_card_le_finrank

private theorem commutatorBound : 9 ≤ Module.finrank ℚ commutators := by
  have h := cellIndependent commutatorCell
    (fun p => (readCell p).comp commutators.subtype) (by
      intro i j
      change (Finsupp.single (Symbol.cell j) (1 : ℚ)) (Symbol.cell i) -
        (Finsupp.single Symbol.absorb (1 : ℚ)) (Symbol.cell i) = _
      simp [Finsupp.single_apply])
  simpa using h.fintype_card_le_finrank

end
end HochschildExample

open HochschildExample in
theorem OMA.solution : type_of% @OMA.S_mo_355624.main := by
  intro h
  have bad := h ℚ A
  have dim : Module.finrank ℚ A = 17 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis Symbol ℚ)]
    decide
  have sum := commutators.finrank_quotient_add_finrank
  change Module.finrank ℚ central ≤ Module.finrank ℚ (A ⧸ commutators) at bad
  have hc := HochschildExample.centerBound
  have hw := HochschildExample.commutatorBound
  omega
