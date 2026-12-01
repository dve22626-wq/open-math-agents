import OMAStatements.S_mo_242947


open OMA.S_mo_242947

private theorem projection_iff {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : U →L[ℝ] V) (hi : Function.Injective ι) :
    OrthogonalProjection (ι.comp ι.adjoint) ↔ Isometry ι := by
  constructor
  · intro h
    apply ι.isometry_iff_adjoint_comp_self.mpr
    ext x
    change ι.adjoint (ι x) = x
    apply (ι.adjoint_comp_self_injective_iff.mpr hi)
    apply hi
    exact congrArg (fun P : V →L[ℝ] V => P (ι x)) h.2
  · intro h
    have hid := ι.isometry_iff_adjoint_comp_self.mp h
    refine ⟨by simp [ContinuousLinearMap.adjoint_comp], ?_⟩
    ext x
    change ι (ι.adjoint (ι (ι.adjoint x))) = ι (ι.adjoint x)
    exact congrArg ι (congrArg (fun A : U →L[ℝ] U => A (ι.adjoint x)) hid)

theorem OMA.solution : type_of% @OMA.S_mo_242947.main := by
  refine ⟨fun U V _ _ _ _ _ _ => projection_iff, ?_⟩
  let ι : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hi : Function.Injective ι := by
    intro a b hab
    change (2 : ℝ) * a = 2 * b at hab
    linarith
  refine ⟨ι, hi, ⟨Unit, (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis, ?_⟩, ?_⟩
  · exact (hasSum_fintype _).summable
  · intro h
    have hnorm := ((AddMonoidHomClass.isometry_iff_norm ι).mp ((projection_iff ι hi).mp h)) (1 : ℝ)
    norm_num [ι, Real.norm_eq_abs] at hnorm
