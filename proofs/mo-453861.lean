import OMAStatements.S_mo_453861

-- Source: https://mathoverflow.net/questions/453861
-- Credit: @dve22626-wq

open MeasureTheory Set
open OMA.S_mo_453861 (K)

private noncomputable def sineWeight (t : ℝ) : ℝ := Real.sin t / (1 + t)^2
private noncomputable def cosineWeight (t : ℝ) : ℝ := (1 - Real.cos t) / (1 + t)^3
private noncomputable def J (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, sineWeight t
private noncomputable def lowerConstant : ℝ := 2 * ∫ t in (0 : ℝ)..(1/2), cosineWeight t

private lemma continuousOn_sineWeight : ContinuousOn sineWeight (Ici 0) := by
  have h : Continuous (fun t : ℝ => (1 + t)^2) := by fun_prop
  exact Real.continuous_sin.continuousOn.div h.continuousOn
    (fun t ht => pow_ne_zero 2 (by linarith [mem_Ici.mp ht]))

private lemma continuousOn_cosineWeight : ContinuousOn cosineWeight (Ici 0) := by
  have h₁ : Continuous (fun t : ℝ => 1 - Real.cos t) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => (1 + t)^3) := by fun_prop
  exact h₁.continuousOn.div h₂.continuousOn
    (fun t ht => pow_ne_zero 3 (by linarith [mem_Ici.mp ht]))

private lemma integrable_nonneg_endpoints {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
  apply (hf.mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun _ hx => ha.trans hx.1

private lemma cosineWeight_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cosineWeight t :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one t)) (pow_nonneg (by linarith) 3)

private lemma derivative_boundary {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun z : ℝ => (1 - Real.cos z) / (1 + z)^2)
      (sineWeight t - 2 * cosineWeight t) t := by
  have h₁ : HasDerivAt (fun z : ℝ => 1 - Real.cos z) (Real.sin t) t := by
    simpa only [neg_neg] using (Real.hasDerivAt_cos t).const_sub (1 : ℝ)
  have h_base : HasDerivAt (fun z : ℝ => 1 + z) 1 t :=
    (hasDerivAt_id t).const_add (1 : ℝ)
  have h₂ : HasDerivAt (fun z : ℝ => (1 + z)^2) (2 * (1 + t)) t := by
    simpa using h_base.fun_pow 2
  have hne : 1 + t ≠ 0 := by linarith
  have hquotient : sineWeight t - 2 * cosineWeight t =
      (Real.sin t * (1 + t)^2 - (1 - Real.cos t) * (2 * (1 + t))) / ((1 + t)^2)^2 := by
    unfold sineWeight cosineWeight
    field_simp [hne]
  rw [hquotient]
  exact h₁.fun_div h₂ (pow_ne_zero 2 hne)

private lemma J_eq {T : ℝ} (hT : 0 ≤ T) :
    J T = (1 - Real.cos T) / (1 + T)^2 + 2 * ∫ t in (0 : ℝ)..T, cosineWeight t := by
  have hg := integrable_nonneg_endpoints continuousOn_sineWeight le_rfl hT
  have hw := integrable_nonneg_endpoints continuousOn_cosineWeight le_rfl hT
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun z : ℝ => (1 - Real.cos z) / (1 + z)^2)
        (sineWeight t - 2 * cosineWeight t) t := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact derivative_boundary ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.sub (hw.const_mul 2))
  rw [intervalIntegral.integral_sub hg (hw.const_mul 2), intervalIntegral.integral_const_mul] at h
  simp only [Real.cos_zero, sub_self, zero_div, sub_zero] at h
  unfold J
  linarith

private lemma J_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ J T := by
  rw [J_eq hT]
  exact add_nonneg
    (div_nonneg (sub_nonneg.mpr (Real.cos_le_one T)) (sq_nonneg _))
    (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hT fun _ ht => cosineWeight_nonneg ht.1))

private lemma lowerConstant_pos : 0 < lowerConstant := by
  have hpos : (0 : ℝ) < ∫ t in (0 : ℝ)..(1/2), cosineWeight t := by
    apply intervalIntegral.integral_pos (by norm_num)
      (continuousOn_cosineWeight.mono Icc_subset_Ici_self)
    · exact fun t ht => cosineWeight_nonneg ht.1.le
    · refine ⟨1/4, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hcos : Real.cos (1/4) < 1 := by
        simpa only [Real.cos_zero] using
          (Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1/4) le_rfl
            (by linarith [Real.pi_gt_three]) (by norm_num))
      exact div_pos (sub_pos.mpr hcos) (by positivity)
  exact mul_pos (by norm_num) hpos

private lemma lowerConstant_le_J {T : ℝ} (hT : (1/2 : ℝ) ≤ T) : lowerConstant ≤ J T := by
  have h0 : 0 ≤ T := (by norm_num : (0 : ℝ) ≤ 1/2).trans hT
  have ha := integrable_nonneg_endpoints continuousOn_cosineWeight
    (a := 0) (b := 1/2) le_rfl (by norm_num)
  have hb := integrable_nonneg_endpoints continuousOn_cosineWeight
    (a := 1/2) (b := T) (by norm_num) hT
  rw [J_eq h0, ← intervalIntegral.integral_add_adjacent_intervals ha hb]
  have htail := intervalIntegral.integral_nonneg (μ := volume) hT
    (fun t ht => cosineWeight_nonneg ((by norm_num : (0 : ℝ) ≤ 1/2).trans ht.1))
  have hboundary := div_nonneg (sub_nonneg.mpr (Real.cos_le_one T)) (sq_nonneg (1 + T))
  unfold lowerConstant
  linarith

private lemma continuous_kernel {l : ℝ} (hl : 0 ≤ l) :
    Continuous (Function.uncurry (K l)) := by
  have hd : Continuous (fun z : ℝ × ℝ => (((1 + l * |z.1 - z.2|)^2 : ℝ) : ℂ)) := by
    fun_prop
  have he : Continuous (fun z : ℝ × ℝ => Complex.exp ((l * |z.1 - z.2| : ℝ) * Complex.I)) := by
    fun_prop
  exact (hd.inv₀ fun z => Complex.ofReal_ne_zero.mpr
    (pow_ne_zero 2 (by linarith [mul_nonneg hl (abs_nonneg (z.1 - z.2))]))).mul he

private lemma kernel_im (l x y : ℝ) : (K l x y).im = sineWeight (l * |x-y|) := by
  unfold K sineWeight
  rw [← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, div_eq_inv_mul]

private lemma im_kernel_integral {l x : ℝ} (hl : 0 < l) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, K l x y).im = (J (l*x) + J (l*(1-x))) / l := by
  have hp : Continuous (fun y : ℝ => (x, y)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun y : ℝ => K l x y) := by
    change Continuous (Function.uncurry (K l) ∘ (fun y : ℝ => (x, y)))
    exact (continuous_kernel hl.le).comp hp
  have him := intervalIntegral.intervalIntegral_im (hc.intervalIntegrable (μ := volume) 0 1)
  change (∫ y in (0 : ℝ)..1, (K l x y).im) = (∫ y in (0 : ℝ)..1, K l x y).im at him
  rw [← him]
  change (∫ y in (0 : ℝ)..1, (K l x y).im) = _
  simp only [kernel_im]
  have hcont : Continuous (fun y : ℝ => sineWeight (l * |x-y|)) := by
    have him_cont : Continuous (fun y : ℝ => (K l x y).im) := by
      change Continuous (Complex.im ∘ (fun y : ℝ => K l x y))
      exact Complex.continuous_im.comp hc
    simpa only [kernel_im] using him_cont
  have hleft : (∫ y in (0 : ℝ)..x, sineWeight (l * |x-y|)) = J (l*x) / l := by
    calc
      (∫ y in (0 : ℝ)..x, sineWeight (l * |x-y|)) =
          ∫ y in (0 : ℝ)..x, sineWeight (l*x-l*y) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx.1] at hy
        change sineWeight (l * |x-y|) = sineWeight (l*x-l*y)
        rw [abs_of_nonneg (sub_nonneg.mpr hy.2), mul_sub]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_mul sineWeight hl.ne' (l*x)]
        simp [J, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hright : (∫ y in x..(1 : ℝ), sineWeight (l * |x-y|)) = J (l*(1-x)) / l := by
    calc
      (∫ y in x..(1 : ℝ), sineWeight (l * |x-y|)) =
          ∫ y in x..(1 : ℝ), sineWeight (l*y-l*x) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx.2] at hy
        change sineWeight (l * |x-y|) = sineWeight (l*y-l*x)
        rw [abs_of_nonpos (sub_nonpos.mpr hy.1), neg_sub, mul_sub]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_sub sineWeight hl.ne' (l*x)]
        simp [J, smul_eq_mul, div_eq_mul_inv, mul_sub, mul_comm]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 x) (hcont.intervalIntegrable x 1), hleft, hright]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_453861.main := by
  refine ⟨lowerConstant, lowerConstant_pos, ?_⟩
  intro l hl
  have hl0 : 0 < l := zero_lt_one.trans hl
  refine ⟨fun _ => (1 : ℂ), measurable_const, fun _ => by simp, ?_⟩
  simp only [mul_one]
  have hCont : Continuous (fun x : ℝ => ‖∫ y in (0 : ℝ)..1, K l x y‖) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_kernel hl0.le) 0 1).norm
  calc
    lowerConstant / l = ∫ _ in (0 : ℝ)..1, lowerConstant / l := by simp
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (continuous_const.intervalIntegrable (μ := volume) 0 1) (hCont.intervalIntegrable 0 1)
      intro x hx
      have h₀ : x ≤ l*x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl.le hx.1
      have h₁ : 1-x ≤ l*(1-x) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hx.2)
      have hJ : lowerConstant ≤ J (l*x) + J (l*(1-x)) := by
        by_cases h : (1/2 : ℝ) ≤ x
        · exact le_add_of_le_of_nonneg (lowerConstant_le_J (h.trans h₀))
            (J_nonneg ((sub_nonneg.mpr hx.2).trans h₁))
        · have h' : (1/2 : ℝ) ≤ 1-x := by linarith [lt_of_not_ge h]
          exact le_add_of_nonneg_of_le (J_nonneg (hx.1.trans h₀))
            (lowerConstant_le_J (h'.trans h₁))
      calc
        lowerConstant / l ≤ (J (l*x) + J (l*(1-x))) / l :=
          div_le_div_of_nonneg_right hJ hl0.le
        _ = (∫ y in (0 : ℝ)..1, K l x y).im := (im_kernel_integral hl0 hx).symm
        _ ≤ _ := Complex.im_le_norm _
