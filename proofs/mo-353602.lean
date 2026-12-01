import OMAStatements.S_mo_353602

/- Source: https://mathoverflow.net/questions/353602
   Compare the coefficients of the two convergent Gaussian hypergeometric series. -/
namespace Mo353602Proof

private noncomputable abbrev coeff := @ordinaryHypergeometricCoefficient ℝ _

private theorem poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; positivity

private theorem coeff_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 < coeff a b c n := by
  unfold coeff ordinaryHypergeometricCoefficient
  have := poch_pos ha n
  have := poch_pos hb n
  have := poch_pos hc n
  positivity

private theorem coeff_succ (a b c : ℝ) (n : ℕ) :
    coeff a b c (n+1) = coeff a b c n * (a+n) * (b+n) / ((n+1)*(c+n)) := by
  simp only [coeff, ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, ascPochhammer_succ_eval, mul_inv_rev, div_eq_mul_inv]
  ring

private theorem shift (b c : ℝ) (n : ℕ) :
    coeff (3/2) b c n = (2*n+1) * coeff (1/2) b c n := by
  induction n with
  | zero => norm_num [coeff, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [coeff_succ, coeff_succ (1/2), ih]
    push_cast
    ring

private theorem series {a b c z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun n => coeff a b c n * z^n) (ordinaryHypergeometric a b c z) := by
  apply ((ordinaryHypergeometricSeries ℝ a b c).hasSum (x := z) ?_).congr_fun
  · intro n
    exact (ordinaryHypergeometricSeries_apply_eq a b c z n).symm
  · rw [ordinaryHypergeometricSeries_radius_eq_one ℝ a b c (by
          intro n
          have : 0 ≤ (n : ℝ) := by positivity
          exact ⟨by linarith, by linarith, by linarith⟩)]
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq, abs_of_nonneg hz] using hz'

private theorem compare {b c z : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hz : 0 < z) (hz' : z < 1) :
    (1 - (b/c)*z) * ordinaryHypergeometric (3/2) b c z ≤
      ordinaryHypergeometric (1/2) b c z := by
  let F (a : ℝ) (n : ℕ) := coeff a b c n * z^n
  have hb := hc.trans_le hcb
  have hs (a : ℝ) (ha : 0 < a) : HasSum (F a) (ordinaryHypergeometric a b c z) :=
    series ha hb hc hz.le hz'
  have hA := hs (1/2) (by norm_num)
  have hB := hs (3/2) (by norm_num)
  have step (n : ℕ) : F (3/2) (n+1) ≤ F (1/2) (n+1) + (b/c*z) * F (3/2) n := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hcn : 0 < c + (n : ℝ) := by positivity
    have hr : (b+n)/(c+n) ≤ b/c := by
      apply (div_le_div_iff₀ hcn hc).2
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hcb)]
    have eq : F (3/2) (n+1) - F (1/2) (n+1) = (b+n)/(c+n)*z*F (3/2) n := by
      dsimp [F]
      rw [shift, coeff_succ (1/2), shift b c n, pow_succ]
      push_cast
      field_simp
      ring
    have hnon : 0 ≤ z * F (3/2) n := by
      dsimp [F]; have := coeff_pos (a := 3/2) (by norm_num) hb hc n; positivity
    linarith [mul_le_mul_of_nonneg_right hr hnon]
  have hsum := hasSum_le step ((hasSum_nat_add_iff' 1).2 hB)
    (((hasSum_nat_add_iff' 1).2 hA).add (hB.mul_left (b/c*z)))
  simp [F, coeff, ordinaryHypergeometricCoefficient] at hsum
  linarith

end Mo353602Proof

open Mo353602Proof OMA.S_mo_353602

theorem OMA.solution : type_of% @OMA.S_mo_353602.main := by
  intro w hw k hk
  obtain ⟨hw, hw'⟩ := hw
  obtain ⟨hk, hk'⟩ := hk
  let b := 1 + 1/k
  let c := 1/2 + 1/k
  let z := (1-w)/(1+w)
  let B := ordinaryHypergeometric (3/2 : ℝ) b c z
  let A := ordinaryHypergeometric (1/2 : ℝ) b c z
  have hc : 0 < c := by dsimp [c]; positivity
  have hcb : c ≤ b := by dsimp [c,b]; linarith
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < 1 := by dsimp [z]; apply (div_lt_one (by linarith)).2; linarith
  have pos (a : ℝ) (ha : 0 < a) : 0 < ordinaryHypergeometric a b c z := by
    have hs := series ha (hc.trans_le hcb) hc hz.le hz'
    have h0 := hs.summable.le_tsum (0 : ℕ) (fun n _ =>
      mul_nonneg (coeff_pos ha (hc.trans_le hcb) hc n).le (pow_nonneg hz.le _))
    rw [hs.tsum_eq] at h0
    exact lt_of_lt_of_le (by norm_num [coeff, ordinaryHypergeometricCoefficient]) h0
  have hA : 0 < A := pos _ (by norm_num)
  have hB : 0 < B := pos _ (by norm_num)
  have bound : (1 - b/c*z) * B ≤ A := compare hc hcb hz hz'
  have bw : 0 < 1+w := by linarith
  have kw : k < 1 := by linarith
  have hs : (1-w)^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hw') hw]
  have hsmall : k/(k+2) < k := by
    apply (div_lt_iff₀ (by linarith)).2
    nlinarith [sq_nonneg k]
  have hbig : k ≤ k/(1-k) := by
    apply (le_div_iff₀ (by linarith)).2
    nlinarith [sq_nonneg k]
  have hratio : b/c = 1 + k/(k+2) := by
    dsimp [b,c]; field_simp; ring
  have identity : (1-w)/2*(1+w)*(1-b/c*z) -
        (k/(k-1)+w*(1-w)) = k/(1-k) - (k/(k+2))*(1-w)^2/2 := by
    rw [hratio, show k-1 = -(1-k) by ring, div_neg]
    dsimp [z]
    field_simp
    ring
  have hd : k/(k-1) + w*(1-w) < (1-w)/2*(1+w)*(1-b/c*z) := by
    have hp : 0 < k/(k+2) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hs hp]
  have key : B/A * (1/(1+w)*(k/(k-1)+w*(1-w))) < (1-w)/2 := by
    have hp : 0 < (1-w)/2*(1+w) := by positivity
    have h1 := mul_lt_mul_of_pos_left hd hB
    have h2 := mul_le_mul_of_nonneg_left bound hp.le
    field_simp
    nlinarith
  change B/A * (1/(1+w)*(k/(k-1)+w*(1-w))) - 1 < 0 ∧
      B/A * (1/(1+w)*(k/(k-1)+w*(1-w))) - 1 + 1 < (1-w)/2 ∧ (1-w)/2 < 1/2
  exact ⟨by linarith, by linarith, by linarith⟩
