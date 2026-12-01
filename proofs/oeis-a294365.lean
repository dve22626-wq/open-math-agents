import OMAStatements.S_oeis_a294365

-- Problem: OEIS A294365, Kimberling's conjecture a(n)/a(n-1) -> (1 + sqrt(5))/2
-- Statement: statements/oeis-a294365.lean (declaration OMA.S_oeis_a294365.main)
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Proof. Write the equation as a(n+2) = a(n+1) + a(n) + p(n). Here p(n) >= 2, so the terms of
-- a differ by at least 2. Thus one of two consecutive integers is a term of b, and
-- b(n+1) <= b(n) + 2, b(n) <= 2n + 2. So p(n) is at most linear in n. Let phi be the golden
-- ratio and d(n) = a(n+1) - phi a(n). Then d(n+1) = (1 - phi) d(n) + p(n) and |1 - phi| <= 1,
-- so |d(n)| is at most quadratic in n. But a(n) >= (3/2)^n, so d(n)/a(n) tends to 0, and
-- a(n+1)/a(n) = phi + d(n)/a(n).

namespace OMA.K294365
open Filter Topology

lemma P : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / ((3 : ℝ) / 2) ^ n) atTop (𝓝 0) := by
  have := ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1 : ℝ) < 3 / 2 by norm_num))).const_mul (3 / 2)
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  push_cast
  field_simp
  ring

lemma R (a p : ℕ → ℕ) (C : ℕ) (h0 : 1 ≤ a 0) (h1 : 2 ≤ a 1)
    (hrec : ∀ n, a (n + 2) = a (n + 1) + a n + p n) (hp : ∀ n, p n ≤ C * (n + 1)) :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (𝓝 Real.goldenRatio) := by
  have r (n) : (a (n + 1 + 1) : ℝ) = a (n + 1) + a n + p n := mod_cast hrec n
  have g : ∀ n, ((3 : ℝ) / 2) ^ n ≤ a n ∧ ((3 : ℝ) / 2) ^ (n + 1) ≤ a (n + 1) := by
    intro n
    induction n with
    | zero =>
      have : (2 : ℝ) ≤ a 1 := mod_cast h1
      exact ⟨by simpa using (mod_cast h0 : (1 : ℝ) ≤ a 0), by linarith⟩
    | succ n ih =>
      obtain ⟨u, v⟩ := ih
      rw [r]
      simp only [pow_succ] at v ⊢
      exact ⟨v, by nlinarith [(p n).cast_nonneg (α := ℝ), pow_pos (by norm_num : (0 : ℝ) < 3 / 2) n]⟩
  have hpos n : (0 : ℝ) < a n := (by positivity : (0 : ℝ) < (3 / 2) ^ n).trans_le (g n).1
  set d : ℕ → ℝ := fun n => a (n + 1) - Real.goldenRatio * a n with hd
  set E : ℝ := |d 0| + C
  have hdb : ∀ n : ℕ, |d n| ≤ E * ((n : ℝ) + 1) ^ 2 := by
    intro n
    induction n with
    | zero => simp [E]
    | succ n ih =>
      have h := abs_add_le (Real.goldenConj * d n) (p n)
      rw [show Real.goldenConj * d n + p n = d (n + 1) by
        simp only [hd]; rw [r]; linear_combination (a (n + 1) : ℝ) * Real.goldenRatio_add_goldenConj
          - (a n : ℝ) * Real.goldenRatio_mul_goldenConj, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p n)] at h
      have := mul_le_mul_of_nonneg_right (abs_le.2 ⟨Real.neg_one_lt_goldenConj.le,
        (Real.goldenConj_neg.trans zero_lt_one).le⟩) (abs_nonneg (d n))
      have : (p n : ℝ) ≤ C * (n + 1) := mod_cast hp n
      have := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg (d 0)) : (C : ℝ) ≤ E)
        (by positivity : 0 ≤ (n : ℝ) + 1)
      push_cast
      nlinarith [mul_nonneg (by positivity : 0 ≤ E) (Nat.cast_nonneg (α := ℝ) n)]
  have hz : Tendsto (fun n : ℕ => d n / a n) atTop (𝓝 0) := by
    have := P.const_mul E
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun n => ?_) this
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos n)]
    calc |d n| / a n ≤ E * ((n : ℝ) + 1) ^ 2 / a n := div_le_div_of_nonneg_right (hdb n) (hpos n).le
      _ ≤ E * ((n : ℝ) + 1) ^ 2 / (3 / 2) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (g n).1
      _ = _ := by ring
  have := (tendsto_const_nhds (x := Real.goldenRatio)).add hz
  rw [add_zero] at this
  refine this.congr fun n => ?_
  have := (hpos n).ne'
  simp only [hd]
  field_simp
  ring

lemma B (a b : ℕ → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (hpart : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (hgap : ∀ k, a k + 2 ≤ a (k + 1)) (hb0 : b 0 = 2) : ∀ n, b n ≤ 2 * n + 2 := by
  have hnot (m : ℕ) : ¬ (m ∈ Set.range a ∧ m + 1 ∈ Set.range a) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have := ha.monotone (show i + 1 ≤ j from ha.lt_iff_lt.mp (by omega))
    have := hgap i
    omega
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    have hs (m : ℕ) (hm : b n < m) (hna : m ∉ Set.range a) : b (n + 1) ≤ m := by
      by_contra! hmb
      obtain ⟨j, rfl⟩ : m ∈ Set.range b := by_contra fun h => hna ((hpart m (by omega)).mpr h)
      have := hb.lt_iff_lt.mp hm
      have := hb.lt_iff_lt.mp hmb
      omega
    by_cases h : b n + 1 ∈ Set.range a
    · have := hs (b n + 2) (by omega) (fun h' => hnot (b n + 1) ⟨h, h'⟩)
      omega
    · have := hs (b n + 1) (by omega) h
      omega

end OMA.K294365

theorem OMA.solution : type_of% @OMA.S_oeis_a294365.main := fun a b ha hb hpart ha0 ha1 hb0 _ hrec => by
  have hr n : a (n + 2) = a (n + 1) + a n + (b (n + 1) + n + 2) := by
    have := hrec (n + 2) (by omega)
    simp at this
    omega
  have hb2 n : 2 ≤ b n := hb0 ▸ hb.monotone (Nat.zero_le n)
  have := OMA.K294365.B a b ha hb hpart (fun k => by
    cases k
    · norm_num [ha0, ha1]
    · rename_i k
      have := hb2 (k + 1)
      have := ha.monotone (Nat.zero_le k)
      rw [hr]
      omega) hb0
  exact OMA.K294365.R a _ 7 (by omega) (by omega) hr fun n => by have := this (n + 1); omega
