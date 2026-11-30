import OMAStatements.S_mo_368066

-- Credit: @dve22626-wq
-- Source: https://mathoverflow.net/questions/368066
-- Each Laurent coefficient extends constantly across the balls of its precision.
namespace LaurentComposition

open Filter Metric Set
open scoped Topology Classical

variable {F Ω : Type*} [Field F] [NormedField Ω]

noncomputable section

private abbrev Compatible (e : LaurentSeries F →+* Ω) :=
  ∀ (f : LaurentSeries F) (i : ℤ), ‖e f‖ < (2 : ℝ) ^ (-i) ↔
    ∀ j : ℤ, j ≤ i → f.coeff j = 0

private def pick (e : LaurentSeries F →+* Ω) (i : ℤ) (s : Set Ω) : F :=
  if h : ∃ f : LaurentSeries F, e f ∈ s then h.choose.coeff i else 0

private def digit (e : LaurentSeries F →+* Ω) (i : ℤ) (x : Ω) : F :=
  pick e i (ball x ((2 : ℝ) ^ (-i)))

private theorem digit_spec (e : LaurentSeries F →+* Ω) (he : Compatible e)
    (i : ℤ) (f : LaurentSeries F) : digit e i (e f) = f.coeff i := by
  have h : ∃ q : LaurentSeries F, e q ∈ ball (e f) ((2 : ℝ) ^ (-i)) :=
    ⟨f, mem_ball_self (by positivity)⟩
  have hv : ‖e (h.choose - f)‖ < (2 : ℝ) ^ (-i) := by
    simpa [mem_ball, dist_eq_norm, map_sub] using h.choose_spec
  have hz := (he _ i).mp hv i le_rfl
  unfold digit pick
  rw [dif_pos h]
  simpa only [HahnSeries.coeff_sub, sub_eq_zero] using hz

private theorem digit_ball [IsUltrametricDist Ω] (e : LaurentSeries F →+* Ω) (i : ℤ)
    {x y : Ω} (h : y ∈ ball x ((2 : ℝ) ^ (-i))) : digit e i y = digit e i x := by
  unfold digit
  rw [IsUltrametricDist.ball_eq_of_mem h]

private abbrev Input (Ω : Type*) [NormedField Ω] := Ω × {y : Ω // 1 < ‖y‖}

private def term (e : LaurentSeries F →+* Ω) (i : ℤ) (p : Input Ω) : Ω :=
  e (algebraMap F (LaurentSeries F) (digit e i p.1)) * (p.2.1) ^ (-i)

private theorem term_continuous [IsUltrametricDist Ω] (e : LaurentSeries F →+* Ω)
    (i : ℤ) : Continuous (term e i) := by
  have hd : Continuous (fun x : Ω => e (algebraMap F (LaurentSeries F) (digit e i x))) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine (continuousAt_const (y := e (algebraMap F (LaurentSeries F) (digit e i x)))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds x (show 0 < (2:ℝ)^(-i) by positivity)] with y hy
    rw [digit_ball e i hy]
  apply (hd.comp continuous_fst).mul
  exact (continuous_subtype_val.comp continuous_snd).zpow₀ (-i) (fun p => Or.inl
    (norm_ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans p.2.2))))

private def majorant (M r : ℝ) (N : ℕ) (i : ℤ) : ℝ :=
  if i < -(N : ℤ) then 0 else M * r ^ (-i)

private theorem majorant_summable {r : ℝ} (hr : 1 < r) (M : ℝ) (N : ℕ) :
    Summable (majorant M r N) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hs := (summable_geometric_of_lt_one (show 0 ≤ r⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ hr)).mul_left M
    exact hs.congr fun n => by simp [majorant, show ¬ (n : ℤ) < -(N : ℤ) by omega]
  · apply summable_of_ne_finset_zero (s := Finset.range (N+1))
    intro n hn
    have h : N < n := by simpa [Finset.mem_range] using hn
    simp [majorant, show -(n : ℤ) < -(N : ℤ) by omega]

variable [Fintype F]

private theorem composition_continuous [CompleteSpace Ω] [IsUltrametricDist Ω]
    (e : LaurentSeries F →+* Ω) (he : Compatible e) :
    Continuous (fun p : Input Ω => ∑' i : ℤ, term e i p) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖p.1‖ (show (1 : ℝ) < 2 by norm_num)
  let r := ‖p.2.1‖
  have hr : 1 < r := p.2.2
  let U : Set (Input Ω) :=
    (fun q => q.1) ⁻¹' ball 0 (2 ^ N) ∩ (fun q => q.2.1) ⁻¹' sphere 0 r
  have hU : IsOpen U := (isOpen_ball.preimage continuous_fst).inter
    ((IsUltrametricDist.isOpen_sphere (0 : Ω) (by linarith : r ≠ 0)).preimage
      (continuous_subtype_val.comp continuous_snd))
  have hp : p ∈ U := by
    exact ⟨by simpa [mem_ball, dist_zero_right] using hN, by simp [r]⟩
  let M := ∑ a : F, ‖e (algebraMap F (LaurentSeries F) a)‖
  refine (continuousOn_tsum (fun i => (term_continuous e i).continuousOn)
    (majorant_summable hr M N) ?_).continuousAt (hU.mem_nhds hp)
  intro i q hq
  have hx : ‖q.1‖ < (2 : ℝ) ^ N := by simpa [mem_ball, dist_zero_right] using hq.1
  have hy : ‖q.2.1‖ = r := by simpa [mem_sphere, dist_zero_right] using hq.2
  by_cases hi : i < -(N : ℤ)
  · have hpow : (2 : ℝ) ^ N ≤ 2 ^ (-i) := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hball : q.1 ∈ ball (0 : Ω) ((2 : ℝ) ^ (-i)) := by
      simpa [mem_ball, dist_zero_right] using hx.trans_le hpow
    have hz : digit e i (0 : Ω) = 0 := by
      simpa using digit_spec e he i 0
    simp [majorant, hi, term, digit_ball e i hball, hz]
  · have hb : ‖e (algebraMap F (LaurentSeries F) (digit e i q.1))‖ ≤ M :=
      Finset.single_le_sum (f := fun a : F => ‖e (algebraMap F (LaurentSeries F) a)‖)
        (fun a _ => norm_nonneg _) (Finset.mem_univ _)
    simp only [majorant, if_neg hi, term, norm_mul, norm_zpow, hy]
    exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem extend [CompleteSpace Ω] (e : LaurentSeries F →+* Ω)
    (ultra : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (he : Compatible e) :
    ∃ c : Ω × {y : Ω // 1 < ‖y‖} → Ω, Continuous c ∧
      ∀ f g : LaurentSeries F, ∀ hg : 1 < ‖e g‖,
        c (e f, ⟨e g, hg⟩) =
          ∑' i : ℤ, e (algebraMap F (LaurentSeries F) (f.coeff i)) * (e g) ^ (-i) := by
  let _ : IsUltrametricDist Ω := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ultra
  refine ⟨_, composition_continuous e he, ?_⟩
  intro f g hg
  exact tsum_congr fun i => by simp [term, digit_spec e he]

end
end LaurentComposition

theorem OMA.solution : type_of% @OMA.S_mo_368066.main := by
  intro F Ω _ _ _ _ j _ ultra
  dsimp only
  intro he
  exact LaurentComposition.extend _ ultra he
