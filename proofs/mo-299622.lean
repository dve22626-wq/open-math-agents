import OMAStatements.S_mo_299622

/-!
For MathOverflow 299622, take the operator with diagonal entries `4^n` on
complex square-summable sequences. Its bounded inverse `K` identifies the
domain with the whole Hilbert space. If `R` is the unilateral right shift,
`T = 1 - R/2` is invertible, while `T ∘ K = K ∘ (1 - 2R)`. The vector with
entries `2^(-n)` annihilates the image of `1 - 2R`, which gives a positive
lower bound on the graph-norm approximation error.

Source: https://mathoverflow.net/questions/299622/density-in-the-graph-norm
-/

noncomputable section
open scoped InnerProductSpace ENNReal NNReal Topology
open Filter TopologicalSpace

private abbrev H := ↥(lp (fun _ : ℕ => ℂ) 2)
private def oneAt (n : ℕ) : H := lp.single 2 n 1
private def weight (n : ℕ) : ℂ := (1/4:ℂ)^n

private lemma weight_ne (n : ℕ) : weight n ≠ 0 := by simp [weight]
private lemma weighted_le (x : H) (n : ℕ) : ‖weight n * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, weight, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by norm_num))

private def Kaux (x : H) : H := ⟨fun n => weight n * x n, (lp.memℓp x).mono' (weighted_le x)⟩
private def K : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := Kaux
       map_add' := fun x y => by ext n; exact mul_add (weight n) (x n) (y n)
       map_smul' := fun c x => by ext n; exact mul_left_comm (weight n) c (x n) } : H →ₗ[ℂ] H)
    1 (fun x => by simpa using lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x := Kaux x) (weighted_le x))

@[simp] private lemma K_apply (x : H) (n : ℕ) : K x n = weight n * x n := rfl
private lemma K_inj : Function.Injective K := by
  intro x y h
  ext n
  have e := congrArg (fun z : H => z n) h
  exact mul_left_cancel₀ (weight_ne n) e

private lemma K_sym (x y : H) : ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ := by
  rw [← (lp.hasSum_inner (K x) y).tsum_eq, ← (lp.hasSum_inner x (K y)).tsum_eq]
  congr 1
  funext n
  simp only [K_apply, RCLike.inner_apply, weight, map_mul, map_pow, map_div₀, map_one, map_ofNat]
  ring

private def shiftF (x : H) : ℕ → ℂ
  | 0 => 0
  | n+1 => x n

private lemma shift_mem (x : H) : Memℓp (shiftF x) 2 := by
  apply memℓp_gen
  apply (summable_nat_add_iff 1).mp
  simpa [shiftF] using (lp.memℓp x).summable (by norm_num)

private def Raux (x : H) : H := ⟨shiftF x, shift_mem x⟩
private lemma R_norm (x : H) : ‖Raux x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) x]
  congr 1
  rw [((lp.memℓp (Raux x)).summable (by norm_num)).tsum_eq_zero_add]
  change ‖(0:ℂ)‖ ^ (2:ℝ≥0∞).toReal + _ = _
  norm_num
  rfl

private def R : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := Raux
       map_add' := fun x y => by
         apply lp.ext; funext n
         change shiftF (x+y) n = shiftF x n + shiftF y n
         cases n <;> simp [shiftF]
       map_smul' := fun c x => by apply lp.ext; funext n; cases n <;> simp [Raux, shiftF, Pi.smul_apply] } : H →ₗ[ℂ] H)
    1 (fun x => by simp [R_norm])

@[simp] private lemma R_zero (x : H) : R x 0 = 0 := rfl
@[simp] private lemma R_succ (x : H) (n : ℕ) : R x (n+1) = x n := rfl

private lemma R_bound : ‖R‖ ≤ 1 :=
  R.opNorm_le_bound zero_le_one fun x => by change ‖Raux x‖ ≤ _; simp [R_norm]

private def T : H →L[ℂ] H := 1 - (1/2 : ℂ) • R
private def B : H →L[ℂ] H := 1 - (2 : ℂ) • R

private lemma intertwine (x : H) : T (K x) = K (B x) := by
  apply lp.ext; funext n
  change (K x n) - (1/2:ℂ) * (R (K x) n) = weight n * (x n - 2 * R x n)
  cases n with
  | zero => simp
  | succ n => simp [weight,pow_succ]; ring

private lemma T_bij : Function.Bijective T := by
  have hu : IsUnit T := isUnit_one_sub_of_norm_lt_one (by
    rw [norm_smul]; norm_num; linarith [R_bound])
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hu

private lemma dense_singles (V : Submodule ℂ H)
    (h : ∀ i (z : ℂ), lp.single 2 i z ∈ V) : Dense (V : Set H) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
  exact Eventually.of_forall fun s => V.sum_mem fun i _ => h i (x i)

private lemma sepH : SeparableSpace H := by
  let V := Submodule.span ℂ (Set.range oneAt)
  have hd : Dense (V : Set H) := dense_singles V fun i z => by
    have h := V.smul_mem z (Submodule.subset_span (Set.mem_range_self i) : oneAt i ∈ V)
    simpa [oneAt, ← lp.single_smul] using h
  apply isSeparable_univ_iff.mp
  rw [← hd.closure_eq]
  exact ((Set.countable_range oneAt).isSeparable.span (R := ℂ)).closure

private lemma K_single (i : ℕ) (z : ℂ) :
    K (lp.single 2 i z) = lp.single 2 i (weight i*z) := by
  apply lp.ext; funext n
  by_cases hn : n=i
  · subst n; simp
  · simp [Pi.single_eq_of_ne hn]

private abbrev D := K.toLinearMap.range
private def coord : H ≃ₗ[ℂ] D := LinearEquiv.ofInjective K.toLinearMap K_inj
private def A : D →ₗ[ℂ] H := coord.symm.toLinearMap
private lemma coord_coe (x : H) : (coord x : H) = K x := rfl
@[simp] private lemma A_coord (x : H) : A (coord x) = x := coord.symm_apply_apply x
private lemma K_A (x : D) : K (A x) = (x : H) := by
  exact congrArg Subtype.val (coord.apply_symm_apply x)

private lemma denseD : Dense (D : Set H) := dense_singles D fun i z => by
  refine ⟨lp.single 2 i (z / weight i), ?_⟩
  change K _ = _
  rw [K_single]
  congr 1
  field_simp [weight_ne]

private lemma adj_graph (y z : H) :
    (∀ x : D, ⟪A x,y⟫_ℂ = ⟪(x : H),z⟫_ℂ) ↔ ∃ v : D, (v : H) = y ∧ A v = z := by
  constructor
  · intro h
    refine ⟨coord z, ?_, A_coord z⟩
    rw [coord_coe]
    apply ext_inner_left ℂ
    intro x
    simpa only [A_coord, coord_coe, K_sym] using (h (coord x)).symm
  · rintro ⟨v,rfl,rfl⟩ x
    conv_lhs => rw [← K_A v]
    rw [← K_sym, K_A]

private lemma unbounded_A : ¬ ∃ c : ℝ, ∀ x : D, ‖A x‖ ≤ c * ‖(x : H)‖ := by
  rintro ⟨c,h⟩
  have bound (n : ℕ) : 1 ≤ c * (1/4:ℝ)^n := by
    have e := h (coord (oneAt n))
    simpa [A_coord, coord_coe, oneAt, K_single, lp.norm_single (by norm_num : (0:ℝ≥0∞)<2), weight, norm_pow] using e
  have lim : Tendsto (fun n : ℕ => c * (1/4:ℝ)^n) atTop (𝓝 (c*0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have e := ge_of_tendsto lim (Eventually.of_forall bound)
  linarith

private lemma geom_mem : Memℓp (fun n : ℕ => (1/2:ℂ)^n) 2 := by
  apply memℓp_gen
  apply (summable_geometric_of_lt_one (r := (1/2:ℝ)^2) (by norm_num) (by norm_num)).congr
  intro n
  norm_num [norm_pow, ← pow_mul, Nat.mul_comm]
  rw [Nat.mul_comm, pow_mul]
  norm_num

private def q : H := ⟨fun n => (1/2:ℂ)^n, geom_mem⟩

private lemma q_ne : q ≠ 0 := by
  intro h
  have e := congrArg (fun x : H => x 0) h
  change (1/2:ℂ)^0 = 0 at e
  norm_num at e

private lemma R_orth (x : H) : ⟪R x,q⟫_ℂ = (1/2:ℂ) * ⟪x,q⟫_ℂ := by
  let f : ℕ → ℂ := fun n => ⟪R x n,q n⟫_ℂ
  have hs : HasSum f ⟪R x,q⟫_ℂ := lp.hasSum_inner (𝕜 := ℂ) (R x) q
  have hz : f 0 = 0 := by simp [f]
  have ht : (fun n => f (n+1)) = fun n => (1/2:ℂ)*⟪x n,q n⟫_ℂ := by
    funext n
    change ⟪x n, (1/2:ℂ)^(n+1)⟫_ℂ = (1/2:ℂ)*⟪x n,(1/2:ℂ)^n⟫_ℂ
    simp only [RCLike.inner_apply,pow_succ]
    ring
  calc
    ⟪R x,q⟫_ℂ = ∑' n, f n := hs.tsum_eq.symm
    _ = f 0 + ∑' n, f (n+1) := hs.summable.tsum_eq_zero_add
    _ = _ := by rw [hz, zero_add, ht]; exact ((lp.hasSum_inner (𝕜 := ℂ) x q).mul_left _).tsum_eq

private lemma B_orth (x : H) : ⟪B x,q⟫_ℂ = 0 := by
  change ⟪x - (2:ℂ) • R x,q⟫_ℂ = 0
  rw [inner_sub_left, inner_smul_left, R_orth]
  simp only [map_ofNat]; ring

private def S : D →ₗ[ℂ] D := coord.toLinearMap.comp (B.toLinearMap.comp A)

private lemma S_coe (x : D) : (S x : H) = T (x : H) := by
  change K (B (A x)) = _
  rw [← intertwine,K_A]

@[simp] private lemma A_S (x : D) : A (S x) = B (A x) := A_coord _

theorem OMA.solution : type_of% @OMA.S_mo_299622.main := by
  let : SeparableSpace H := sepH
  intro trial
  have bound : ∃ c : ℝ, ∀ x : D, ‖(S x : H)‖ + ‖A (S x)‖ ≤ c * (‖(x : H)‖ + ‖A x‖) := by
    refine ⟨max ‖T‖ ‖B‖, fun x => ?_⟩
    rw [S_coe,A_S,mul_add]
    exact add_le_add ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hq := norm_pos_iff.mpr q_ne
  obtain ⟨y,hy⟩ := trial H D A denseD adj_graph unbounded_A T S T_bij S_coe bound (coord q) ‖q‖ hq
  rw [A_S,A_coord] at hy
  have hdiff : ‖B (A y)-q‖ < ‖q‖ := lt_of_le_of_lt (le_add_of_nonneg_left (norm_nonneg _)) hy
  have hc := norm_inner_le_norm (𝕜 := ℂ) (B (A y) - q) q
  rw [inner_sub_left, B_orth, zero_sub, norm_neg, inner_self_eq_norm_sq_to_K] at hc
  norm_num [norm_pow] at hc
  nlinarith [mul_lt_mul_of_pos_right hdiff hq]
