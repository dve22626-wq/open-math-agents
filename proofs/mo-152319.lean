import OMAStatements.S_mo_152319

-- Source: https://mathoverflow.net/questions/152319
-- Credit: @dve22626-wq

/-! The power-series suggestion on the original question leads to a linear
factor: the weights of x and y are the two parameters in reverse order.
Reflecting the second integral makes its variable term cancel the first one.
Lev Borisov suggested the power series. Songzi Du exhibited a = 2, b = 3. -/

open MeasureTheory

private noncomputable def profile (a b x y : ℝ) : ℝ :=
  (x - y) ^ (a + b - 1) * (b * x + a * y)

private theorem smooth_profile {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => profile a b p.1 p.2) := by
  have hm : ((1 : ℕ) : ℝ) ≤ a + b - 1 := by norm_num; linarith
  exact ((contDiff_fst.sub contDiff_snd).rpow_const_of_le hm).mul
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))

private theorem profile_integrals {a b x y : ℝ} (ha : 1 < a) (hb : 1 < b) (hxy : y < x) :
    a * (∫ s in y..x, profile a b s y) + b * (∫ s in y..x, profile a b x s) =
      (x-y) * profile a b x y := by
  let m := a + b - 1
  have hm : 1 < m := by dsimp [m]; linarith
  have hg := (smooth_profile ha hb).continuous
  have hleft : Continuous (fun s : ℝ => a * profile a b s y) :=
    continuous_const.mul (hg.comp (continuous_id.prodMk continuous_const))
  have hright : Continuous (fun s : ℝ => b * profile a b x (x+y-s)) :=
    continuous_const.mul (hg.comp (continuous_const.prodMk (continuous_const.sub continuous_id)))
  have hreflect : (∫ s in y..x, profile a b x (x+y-s)) = ∫ s in y..x, profile a b x s := by
    simpa only [add_sub_cancel_left, add_sub_cancel_right] using
      intervalIntegral.integral_comp_sub_left (a := y) (b := x) (profile a b x) (x+y)
  have hpoint (s : ℝ) :
      a * profile a b s y + b * profile a b x (x+y-s) =
        ((a+b) * (b*x+a*y)) * (s-y)^m := by
    simp only [profile, show x-(x+y-s) = s-y by ring, m]
    ring
  have hp : (∫ s in y..x, (s-y)^m) = (x-y)^(m+1)/(m+1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^m), sub_self,
      integral_rpow (Or.inl (by linarith : -1 < m)), Real.zero_rpow (by linarith : m+1 ≠ 0), sub_zero]
  rw [← hreflect, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hleft.intervalIntegrable ..) (hright.intervalIntegrable ..),
    intervalIntegral.integral_congr (fun s _ => hpoint s), intervalIntegral.integral_const_mul, hp,
    Real.rpow_add_one (sub_ne_zero.mpr hxy.ne')]
  change (a+b) * (b*x+a*y) * ((x-y)^m * (x-y)/(m+1)) = (x-y) * ((x-y)^m * (b*x+a*y))
  rw [show m+1 = a+b by dsimp [m]; ring]
  field_simp [show a+b ≠ 0 by linarith]

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  refine ⟨profile a b, (smooth_profile ha hb).contDiffOn, ?_, ?_, ?_⟩
  · intro x _ _
    simp [profile, Real.zero_rpow (by linarith : a+b-1 ≠ 0)]
  · intro x y _ hxy _
    obtain rfl | hlt := hxy.eq_or_lt
    · simp [profile, Real.zero_rpow (by linarith : a+b-1 ≠ 0)]
    · have h := profile_integrals ha hb hlt
      field_simp [sub_ne_zero.mpr hlt.ne']
      linarith
  · rintro ⟨C, hC⟩
    have h₁ := hC (1/2) 0 (by norm_num) (by norm_num) (by norm_num)
    have h₂ := hC 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [profile] at h₁ h₂
    have hp : (0:ℝ) < (1/2:ℝ) ^ (a+b-1) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith [mul_pos hp (show 0 < a+b by linarith)]
