import OMAStatements.S_mo_230175

namespace OMA.P_mo_230175

open MeasureTheory

/-- Weighted AM-GM corollary: `(1 - t) ^ α ≤ 1 - α * t` for `t ∈ [0, 1]` and `α ∈ [0, 1]`. -/
private lemma rpow_one_sub_le (α t : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (ht1 : t ≤ 1) :
    (1 - t) ^ α ≤ 1 - α * t := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1)
    (sub_nonneg.mpr ht1) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at h
  linarith

/-- Weighted AM-GM corollary: `(1 + u) ^ α ≤ 1 + α * u` for `u ≥ 0` and `α ∈ [0, 1]`. -/
private lemma rpow_one_add_le (α u : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hu : 0 ≤ u) :
    (1 + u) ^ α ≤ 1 + α * u := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα0 (sub_nonneg.mpr hα1)
    (show 0 ≤ 1 + u by linarith) zero_le_one (by ring)
  simp only [Real.one_rpow, mul_one] at h
  linarith

/-- Key termwise algebraic bound enabling telescoping for `j ∈ {2, ..., n}`:
`((j-1)^(-α) - j^(-α)) * ((n-j+1)^(1-α) - (n-j)^(1-α)) / (1 - α)`
`≤ ((n - (j-1))^(1-α) / (j-1)^α - (n - j)^(1-α) / j^α) / (n^α * (n-1)^(1-α))`. -/
private lemma term_le_telescope (n j : ℕ) (hn : 2 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
        ((((n : ℝ) - (j : ℝ) + 1) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) ≤
      (((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
        ((n : ℝ) - (j : ℝ)) ^ (1 - α) / (j : ℝ) ^ α) /
        ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) := by
  have hα_lt1 : α < 1 := by linarith
  have h1mα_pos : 0 < 1 - α := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hy_ge1 : (1 : ℝ) ≤ (n : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    linarith
  have hy_pos : (0 : ℝ) < (n : ℝ) - (j : ℝ) + 1 := by linarith
  have hnj_nonneg : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    linarith
  set A : ℝ := ((j : ℝ) - 1) ^ (-α)
  set B : ℝ := (j : ℝ) ^ (-α)
  set C : ℝ := ((n : ℝ) - (j : ℝ) + 1) ^ (1 - α)
  set D : ℝ := ((n : ℝ) - (j : ℝ)) ^ (1 - α)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hj1_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hj_pos _
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hy_pos _
  have hD_nonneg : 0 ≤ D := Real.rpow_nonneg hnj_nonneg _
  have hAB_pos : 0 < A - B := by
    apply sub_pos.mpr
    show (j : ℝ) ^ (-α) < ((j : ℝ) - 1) ^ (-α)
    rw [Real.rpow_neg hj_pos.le, Real.rpow_neg hj1_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hj1_pos α)
      (Real.rpow_lt_rpow hj1_pos.le (by linarith) hα0)
  have hCD_pos : 0 < C - D := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow hnj_nonneg (by linarith) h1mα_pos
  -- Bound 1: B / (A - B) ≥ (j - 1) / α, i.e., α * B ≥ (j - 1) * (A - B)
  have hB_bound : ((j : ℝ) - 1) * (A - B) ≤ α * B := by
    -- A / B = (j / (j - 1))^α = (1 + 1/(j-1))^α ≤ 1 + α/(j-1)
    have hdiv : A / B = (1 + 1 / ((j : ℝ) - 1)) ^ α := by
      have h1 : 1 + 1 / ((j : ℝ) - 1) = (j : ℝ) / ((j : ℝ) - 1) := by
        field_simp [hj1_pos.ne']
        ring
      rw [h1, Real.div_rpow hj_pos.le hj1_pos.le]
      simp only [A, B, Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le]
      field_simp [(Real.rpow_pos_of_pos hj1_pos α).ne', (Real.rpow_pos_of_pos hj_pos α).ne']
    have hbern : (1 + 1 / ((j : ℝ) - 1)) ^ α ≤ 1 + α * (1 / ((j : ℝ) - 1)) :=
      rpow_one_add_le α _ hα0.le hα_lt1.le (by positivity)
    rw [← hdiv] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern hB_pos.le
    rw [div_mul_cancel₀ _ hB_pos.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul hj1_pos.le
    have hsimp : ((j : ℝ) - 1) * ((1 + α * (1 / ((j : ℝ) - 1))) * B) =
        ((j : ℝ) - 1) * B + α * B := by
      field_simp [hj1_pos.ne']
    linarith
  -- Bound 2: C / (C - D) ≥ (y - α) / (1 - α), i.e., (y - α) * (C - D) ≤ (1 - α) * C
  have hC_bound : ((n : ℝ) - (j : ℝ) + 1 - α) * (C - D) ≤ (1 - α) * C := by
    set y : ℝ := (n : ℝ) - (j : ℝ) + 1
    set t : ℝ := 1 / y
    have ht1 : t ≤ 1 := by
      rw [div_le_one hy_pos]; exact hy_ge1
    have h1mt : 1 - t = ((n : ℝ) - (j : ℝ)) / y := by
      simp only [t, y]; field_simp [hy_pos.ne']; ring
    have hD_div_C : D / C = (1 - t) ^ (1 - α) := by
      rw [h1mt, Real.div_rpow hnj_nonneg hy_pos.le]
    -- Bernoulli: (1 - t)^α ≤ 1 - α*t
    have hbern : (1 - t) ^ α ≤ 1 - α * t := rpow_one_sub_le α t hα0.le hα_lt1.le ht1
    -- Multiply by (1 - t)^(1 - α) ≥ 0: 1 - t ≤ (1 - α*t) * (1 - t)^(1 - α)
    have h1mt_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hprod : 1 - t ≤ (1 - α * t) * (1 - t) ^ (1 - α) := by
      calc 1 - t = (1 - t) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (1 - t) ^ (α + (1 - α)) := by ring_nf
        _ = (1 - t) ^ α * (1 - t) ^ (1 - α) := by
            by_cases h0 : 1 - t = 0
            · rw [h0, Real.zero_rpow (by linarith : α + (1 - α) ≠ 0),
                  Real.zero_rpow hα0.ne', zero_mul]
            · exact Real.rpow_add (lt_of_le_of_ne h1mt_nonneg (Ne.symm h0)) α (1 - α)
        _ ≤ (1 - α * t) * (1 - t) ^ (1 - α) :=
            mul_le_mul_of_nonneg_right hbern (Real.rpow_nonneg h1mt_nonneg _)
    -- Rearrange: (1 - α*t) * (1 - (1-t)^(1-α)) ≤ (1 - α) * t
    have hrearr : (1 - α * t) * (1 - D / C) ≤ (1 - α) * t := by
      rw [hD_div_C]; linarith
    -- Multiply by y * C > 0
    have hmul := mul_le_mul_of_nonneg_left hrearr (mul_pos hy_pos hC_pos).le
    have hL : y * C * ((1 - α * t) * (1 - D / C)) = (y - α) * (C - D) := by
      simp only [t]
      field_simp [hy_pos.ne', hC_pos.ne']
    have hR : y * C * ((1 - α) * t) = (1 - α) * C := by
      simp only [t]
      field_simp [hy_pos.ne']
    rw [hL, hR] at hmul
    exact hmul
  -- Bound 3: n^α * (n - 1)^(1 - α) ≤ n - α
  have hAMGM : (n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α) ≤ (n : ℝ) - α := by
    have h := Real.geom_mean_le_arith_mean2_weighted hα0.le h1mα_pos.le
      hn_pos.le hn1_pos.le (by ring)
    linarith
  -- Combine Bounds 1, 2, 3:
  -- We need: (n^α * (n-1)^(1-α)) * (A - B) * (C - D) ≤ (1 - α) * (A * C - B * D)
  -- Since A * C - B * D = (A - B) * C + B * (C - D), it suffices to prove:
  -- (n - α) * (A - B) * (C - D) ≤ (1 - α) * ((A - B) * C + B * (C - D))
  have hstep1 : ((n : ℝ) - α) * (A - B) * (C - D) ≤
      (1 - α) * ((A - B) * C + B * (C - D)) := by
    -- From hB_bound: (j - 1) * (A - B) ≤ α * B ≤ (1 - α) * B (since α ≤ 1/2)
    have hB2 : ((j : ℝ) - 1) * (A - B) ≤ (1 - α) * B := by
      calc ((j : ℝ) - 1) * (A - B) ≤ α * B := hB_bound
        _ ≤ (1 - α) * B := mul_le_mul_of_nonneg_right (by linarith) hB_pos.le
    have h1 := mul_le_mul_of_nonneg_left hC_bound hAB_pos.le
    have h2 := mul_le_mul_of_nonneg_right hB2 hCD_pos.le
    linarith
  have hstep2 : ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) * ((A - B) * (C - D)) ≤
      (1 - α) * (A * C - B * D) := by
    have hACBD : A * C - B * D = (A - B) * C + B * (C - D) := by ring
    rw [hACBD]
    calc ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) * ((A - B) * (C - D))
        ≤ ((n : ℝ) - α) * ((A - B) * (C - D)) :=
          mul_le_mul_of_nonneg_right hAMGM (mul_pos hAB_pos hCD_pos).le
      _ = ((n : ℝ) - α) * (A - B) * (C - D) := by ring
      _ ≤ (1 - α) * ((A - B) * C + B * (C - D)) := hstep1
  -- Rewrite A*C - B*D in the target form and divide by positive denominators
  have hden_pos : 0 < (n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α) :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hn1_pos _)
  have hrewrite :
      ((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
        ((n : ℝ) - (j : ℝ)) ^ (1 - α) / (j : ℝ) ^ α = A * C - B * D := by
    have hsub : (n : ℝ) - ((j : ℝ) - 1) = (n : ℝ) - (j : ℝ) + 1 := by ring
    rw [hsub]
    simp only [A, B, C, D, Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le]
    ring
  rw [hrewrite, le_div_iff₀ hden_pos]
  calc ((A - B) * ((C - D) / (1 - α))) * ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α))
      = (((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)) * ((A - B) * (C - D))) / (1 - α) := by ring
    _ ≤ ((1 - α) * (A * C - B * D)) / (1 - α) :=
        div_le_div_of_nonneg_right hstep2 h1mα_pos.le
    _ = A * C - B * D := mul_div_cancel_left₀ _ h1mα_pos.ne'

/-- Chebyshev's integral inequality on `[j-1, j]` for `x^(α-1)` (antitone) and `(n-x)^(-α)` (monotone). -/
private lemma chebyshev_piece (n j : ℕ) (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      (((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
        ((((n : ℝ) - (j : ℝ) + 1) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) := by
  have hj1_ge1 : (1 : ℝ) ≤ (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    linarith
  have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
  have hjn_r : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  have h1mα_pos : 0 < 1 - α := by linarith
  set a : ℝ := (j : ℝ) - 1
  set b : ℝ := (j : ℝ)
  have hab : a < b := by simp only [a, b]; linarith
  -- Define f(x) = x^(α - 1) and g(x) = (n - x)^(-α)
  let f : ℝ → ℝ := fun x => x ^ (α - 1)
  let g : ℝ → ℝ := fun x => ((n : ℝ) - x) ^ (-α)
  -- Integral of f on a..b
  have hf_int : ∫ x in a..b, f x = (b ^ α - a ^ α) / α := by
    have h := integral_rpow (a := a) (b := b) (r := α - 1) (Or.inl (by linarith))
    simpa [f, sub_add_cancel] using h
  -- Integral of g on a..b
  have hg_int : ∫ x in a..b, g x =
      (((n : ℝ) - a) ^ (1 - α) - ((n : ℝ) - b) ^ (1 - α)) / (1 - α) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u => u ^ (-α)) (n : ℝ) (a := a) (b := b)
    have hrpow := integral_rpow (a := (n : ℝ) - b) (b := (n : ℝ) - a) (r := -α) (Or.inl (by linarith))
    have hneg : -α + 1 = 1 - α := by ring
    rw [hneg] at hrpow
    simpa [g] using hcomp.trans hrpow
  -- Integrability of f, g, f*g on a..b
  have hf_cont : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    intro x hx
    exact (Real.continuousAt_rpow_const x (α - 1) (Or.inl (lt_of_lt_of_le hj1_pos hx.1).ne')).continuousWithinAt
  have hf_ii : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable
  have hg_ii : IntervalIntegrable g volume a b := by
    have h1 : IntervalIntegrable (fun u => u ^ (-α)) volume ((n : ℝ) - a) ((n : ℝ) - b) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [g, sub_sub_cancel] using h1.comp_sub_left (n : ℝ)
  have hfg_ii : IntervalIntegrable (fun x => f x * g x) volume a b := by
    have := hg_ii.continuousOn_mul hf_cont
    simpa [mul_comm] using this
  -- Rewrite integrand: 1 / (x^(1-α) * (n-x)^α) = f x * g x on (a, b)
  have heq_ae : ∀ x ∈ Set.Ioo a b,
      1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α) = f x * g x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hj1_pos hx.1
    have hnx_pos : 0 < (n : ℝ) - x := by linarith [hx.2, hjn_r]
    simp only [f, g]
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx_pos.le, Real.rpow_neg hnx_pos.le]
    ring
  have hint_eq : ∫ x in a..b, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) =
      ∫ x in a..b, f x * g x := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo heq_ae
  rw [hint_eq]
  -- Choose pivot c ∈ (a, b) with f c = fbar := ∫ x in a..b, f x
  set fbar : ℝ := ∫ x in a..b, f x
  -- Since f is strictly decreasing on [a, b], f b < fbar < f a
  have hf_strict : StrictAntiOn f (Set.Icc a b) := by
    intro x hx y hy hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hj1_pos hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le hj1_pos hy.1
    show y ^ (α - 1) < x ^ (α - 1)
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx_pos.le, Real.rpow_neg hy_pos.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx_pos _)
      (Real.rpow_lt_rpow hx_pos.le hxy h1mα_pos)
  have hfbar_gt : f b < fbar := by
    have hconst : ∫ _ in a..b, f b = f b := by
      simp [a, b]
    rw [← hconst]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      continuousOn_const (by rw [← Set.uIcc_of_le hab.le]; exact hf_cont)
    · intro x hx
      exact hf_strict.antitoneOn ⟨hx.1.le, hx.2⟩ ⟨hab.le, le_rfl⟩ hx.2
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact hf_strict ⟨by linarith, by linarith⟩ ⟨hab.le, le_rfl⟩ (by linarith)
  have hfbar_lt : fbar < f a := by
    have hconst : ∫ _ in a..b, f a = f a := by
      simp [a, b]
    rw [← hconst]
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (by rw [← Set.uIcc_of_le hab.le]; exact hf_cont) continuousOn_const
    · intro x hx
      exact hf_strict.antitoneOn ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      exact hf_strict ⟨le_rfl, hab.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  -- By IVT, ∃ c ∈ [a, b], f c = fbar; in fact c ∈ (a, b)
  have hIVT : fbar ∈ Set.Icc (f b) (f a) := ⟨hfbar_gt.le, hfbar_lt.le⟩
  have ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc' hab.le
    (by rw [← Set.uIcc_of_le hab.le]; exact hf_cont) hIVT
  have hc_lt_b : c < b := by
    rcases lt_or_eq_of_le hc_mem.2 with h | rfl
    · exact h
    · exact absurd hfc hfbar_gt.ne
  have hnc_pos : 0 < (n : ℝ) - c := by linarith
  -- Pointwise inequality on (a, b): f x * g x ≤ fbar * g x + g c * (f x - fbar)
  have hpt : ∀ x ∈ Set.Ioo a b, f x * g x ≤ fbar * g x + g c * (f x - fbar) := by
    intro x hx
    have hnx_pos : 0 < (n : ℝ) - x := by linarith [hx.2, hjn_r]
    have hprod_le : (f x - fbar) * (g x - g c) ≤ 0 := by
      rcases le_total x c with hxc | hcx
      · have h1 : 0 ≤ f x - fbar := by
          rw [← hfc]; exact sub_nonneg.mpr (hf_strict.antitoneOn ⟨hx.1.le, hx.2.le⟩ hc_mem hxc)
        have h2 : g x - g c ≤ 0 := by
          apply sub_nonpos.mpr
          show ((n : ℝ) - x) ^ (-α) ≤ ((n : ℝ) - c) ^ (-α)
          rw [Real.rpow_neg hnx_pos.le, Real.rpow_neg hnc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnc_pos α)
            (Real.rpow_le_rpow hnc_pos.le (by linarith) hα0.le)
        exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      · have h1 : f x - fbar ≤ 0 := by
          rw [← hfc]; exact sub_nonpos.mpr (hf_strict.antitoneOn hc_mem ⟨hx.1.le, hx.2.le⟩ hcx)
        have h2 : 0 ≤ g x - g c := by
          apply sub_nonneg.mpr
          show ((n : ℝ) - c) ^ (-α) ≤ ((n : ℝ) - x) ^ (-α)
          rw [Real.rpow_neg hnc_pos.le, Real.rpow_neg hnx_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hnx_pos α)
            (Real.rpow_le_rpow hnx_pos.le (by linarith) hα0.le)
        exact mul_nonpos_of_nonpos_of_nonneg h1 h2
    linarith
  -- Integrate hpt over (a, b)
  have hRHS_ii : IntervalIntegrable (fun x => fbar * g x + g c * (f x - fbar)) volume a b :=
    (hg_ii.const_mul fbar).add ((hf_ii.sub intervalIntegrable_const).const_mul (g c))
  have hint_le : ∫ x in a..b, f x * g x ≤
      ∫ x in a..b, (fbar * g x + g c * (f x - fbar)) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hfg_i : IntegrableOn (fun x => f x * g x) (Set.Ioo a b) volume :=
      (hfg_ii.1).mono_set Set.Ioo_subset_Ioc_self
    have hRHS_i : IntegrableOn (fun x => fbar * g x + g c * (f x - fbar)) (Set.Ioo a b) volume :=
      (hRHS_ii.1).mono_set Set.Ioo_subset_Ioc_self
    exact setIntegral_mono_on hfg_i hRHS_i measurableSet_Ioo hpt
  have hRHS_eval : ∫ x in a..b, (fbar * g x + g c * (f x - fbar)) = fbar * ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_add (hg_ii.const_mul fbar)
          ((hf_ii.sub intervalIntegrable_const).const_mul (g c)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hf_ii intervalIntegrable_const]
    have hba : b - a = 1 := by simp only [a, b]; ring
    simp [fbar, hba]
  calc ∫ x in a..b, f x * g x
      ≤ ∫ x in a..b, (fbar * g x + g c * (f x - fbar)) := hint_le
    _ = fbar * ∫ x in a..b, g x := hRHS_eval
    _ = ((b ^ α - a ^ α) / α) *
          ((((n : ℝ) - a) ^ (1 - α) - ((n : ℝ) - b) ^ (1 - α)) / (1 - α)) := by
        rw [hf_int, hg_int]
    _ = (((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
          ((((n : ℝ) - (j : ℝ) + 1) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α)) := by
        have hsub : (n : ℝ) - a = (n : ℝ) - (j : ℝ) + 1 := by simp only [a]; ring
        rw [hsub]

/-- Lower bound on the right-hand side integral: `1 / (α * n^α) ≤ ∫_0^1 dx / (x^(1-α) * (n-x)^α)`. -/
private lemma rhs_lower_bound (n : ℕ) (hn : 2 ≤ n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    1 / (α * (n : ℝ) ^ α) ≤
      ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbase_ii : IntervalIntegrable (fun x : ℝ => x ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hcont : ContinuousOn (fun x : ℝ => ((n : ℝ) - x) ^ (-α)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    have hnx : 0 < (n : ℝ) - x := by linarith [hx.2]
    exact ((Real.continuousAt_rpow_const ((n : ℝ) - x) (-α) (Or.inl hnx.ne')).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hprod_ii : IntervalIntegrable (fun x : ℝ => x ^ (α - 1) * ((n : ℝ) - x) ^ (-α)) volume 0 1 := by
    have := hbase_ii.continuousOn_mul hcont
    simpa [mul_comm] using this
  have hLHS_eval : ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * (n : ℝ) ^ (-α)) = 1 / (α * (n : ℝ) ^ α) := by
    rw [intervalIntegral.integral_mul_const]
    have hr := integral_rpow (a := (0 : ℝ)) (b := 1) (r := α - 1) (Or.inl (by linarith))
    have h0 : (0 : ℝ) ^ (α - 1 + 1) = 0 := by
      rw [sub_add_cancel]; exact Real.zero_rpow hα0.ne'
    have h1 : (1 : ℝ) ^ (α - 1 + 1) = 1 := Real.one_rpow _
    rw [hr, h1, h0, sub_zero, sub_add_cancel, Real.rpow_neg hn_pos.le]
    ring
  have hint_eq : ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) =
      ∫ x in (0 : ℝ)..1, (x ^ (α - 1) * ((n : ℝ) - x) ^ (-α)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hnx : 0 < (n : ℝ) - x := by linarith [hx.2]
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hx.1.le, Real.rpow_neg hnx.le]
    ring
  rw [← hLHS_eval, hint_eq, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have h1_i : IntegrableOn (fun x : ℝ => x ^ (α - 1) * (n : ℝ) ^ (-α)) (Set.Ioo 0 1) volume :=
    ((hbase_ii.mul_const _).1).mono_set Set.Ioo_subset_Ioc_self
  have h2_i : IntegrableOn (fun x : ℝ => x ^ (α - 1) * ((n : ℝ) - x) ^ (-α)) (Set.Ioo 0 1) volume :=
    (hprod_ii.1).mono_set Set.Ioo_subset_Ioc_self
  refine setIntegral_mono_on h1_i h2_i measurableSet_Ioo fun x hx => ?_
  have hnx : 0 < (n : ℝ) - x := by linarith [hx.2]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx.1.le _)
  rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hnx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hnx α)
    (Real.rpow_le_rpow hnx.le (by linarith [hx.1]) hα0.le)

/-- Telescoping sum over `j ∈ Finset.Icc 2 n`: `∑ j ∈ Icc 2 n, (U (j - 1) - U j) = U 1 - U n`. -/
private lemma sum_Icc_telescope (U : ℕ → ℝ) :
    ∀ n : ℕ, 2 ≤ n → ∑ j ∈ Finset.Icc 2 n, (U (j - 1) - U j) = U 1 - U n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    ring

end OMA.P_mo_230175

open MeasureTheory OMA.P_mo_230175 in
theorem OMA.solution : type_of% @OMA.S_mo_230175.main := by
  intro n hn α hα0 hα1
  have hα_lt1 : α < 1 := by linarith
  have h1mα_pos : 0 < 1 - α := by linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  -- Define telescoping potential U(k) = (1 / (α * n^α * (n-1)^(1-α))) * ((n - k)^(1-α) / k^α)
  let U : ℕ → ℝ := fun k =>
    (((n : ℝ) - (k : ℝ)) ^ (1 - α) / ((k : ℝ) ^ α)) /
      (α * ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α)))
  -- Step 1: Bound each term j ∈ [2, n] by U(j - 1) - U(j)
  have hterm : ∀ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      U (j - 1) - U j := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hcoeff_pos : 0 < 1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α)) := by
      exact one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos hj_pos α) (Real.rpow_pos_of_pos hj1_pos α))
    have hcheb := chebyshev_piece n j hj.1 hj.2 α hα0 hα_lt1
    have h1 := mul_le_mul_of_nonneg_left hcheb hcoeff_pos.le
    have halg : (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ((((j : ℝ) ^ α - ((j : ℝ) - 1) ^ α) / α) *
          ((((n : ℝ) - (j : ℝ) + 1) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) =
        ((((j : ℝ) - 1) ^ (-α) - (j : ℝ) ^ (-α)) *
          ((((n : ℝ) - (j : ℝ) + 1) ^ (1 - α) - ((n : ℝ) - (j : ℝ)) ^ (1 - α)) / (1 - α))) / α := by
      rw [Real.rpow_neg hj1_pos.le, Real.rpow_neg hj_pos.le]
      field_simp [(Real.rpow_pos_of_pos hj_pos α).ne', (Real.rpow_pos_of_pos hj1_pos α).ne',
                  hα0.ne', h1mα_pos.ne']
    have htel := term_le_telescope n j hn hj.1 hj.2 α hα0 hα1
    have h2 := div_le_div_of_nonneg_right htel hα0.le
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hUdiff :
        ((((n : ℝ) - ((j : ℝ) - 1)) ^ (1 - α) / ((j : ℝ) - 1) ^ α -
          ((n : ℝ) - (j : ℝ)) ^ (1 - α) / (j : ℝ) ^ α) /
          ((n : ℝ) ^ α * ((n : ℝ) - 1) ^ (1 - α))) / α = U (j - 1) - U j := by
      simp only [U, hcast]
      ring
    linarith [h1, halg, h2, hUdiff]
  -- Step 2: Sum over j ∈ Icc 2 n and telescope
  have hsum : ∑ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      U 1 - U n := by
    calc ∑ j ∈ Finset.Icc 2 n, _ ≤ ∑ j ∈ Finset.Icc 2 n, (U (j - 1) - U j) :=
          Finset.sum_le_sum hterm
      _ = U 1 - U n := sum_Icc_telescope U n hn
  -- Step 3: Evaluate U 1 - U n = 1 / (α * n^α)
  have hU1 : U 1 = 1 / (α * (n : ℝ) ^ α) := by
    simp only [U, Nat.cast_one, Real.one_rpow, div_one]
    field_simp [hα0.ne', (Real.rpow_pos_of_pos hn_pos α).ne',
                (Real.rpow_pos_of_pos hn1_pos (1 - α)).ne']
  have hUn : U n = 0 := by
    simp only [U, sub_self, Real.zero_rpow h1mα_pos.ne', zero_div]
  -- Step 4: Conclude via RHS lower bound
  calc ∑ j ∈ Finset.Icc 2 n, _ ≤ U 1 - U n := hsum
    _ = 1 / (α * (n : ℝ) ^ α) := by rw [hU1, hUn, sub_zero]
    _ ≤ ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) :=
        rhs_lower_bound n hn α hα0 hα_lt1
