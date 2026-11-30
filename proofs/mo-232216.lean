import OMAStatements.S_mo_232216

/-!
For MathOverflow 232216, use two commuting copies of a family of Clifford
involutions. Their signed sums have equal squares. The grading involution
on the first copy and rank-nullity force a large zero eigenspace.
Source: https://mathoverflow.net/questions/232216
-/

open scoped BigOperators Kronecker Matrix
open Matrix

noncomputable section

private abbrev Cube : ℕ → Type
  | 0 => PUnit
  | n + 1 => Fin 2 × Cube n

private instance cubeDecEq (n : ℕ) : DecidableEq (Cube n) := by
  induction n with
  | zero => change DecidableEq PUnit; infer_instance
  | succ n ih =>
    letI := ih
    change DecidableEq (Fin 2 × Cube n)
    infer_instance

private instance cubeFintype (n : ℕ) : Fintype (Cube n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (Fin 2 × Cube n)
    infer_instance

private instance cubeNonempty (n : ℕ) : Nonempty (Cube n) := by
  induction n with
  | zero => exact ⟨PUnit.unit⟩
  | succ n ih =>
    obtain ⟨x⟩ := ih
    exact ⟨(0, x)⟩

private abbrev Sq (ι : Type) := Matrix ι ι ℂ

private def flipMat : Sq (Fin 2) := !![0, 1; 1, 0]
private def gradeMat : Sq (Fin 2) := !![1, 0; 0, -1]

private lemma flip_sq : flipMat * flipMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flipMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma grade_sq : gradeMat * gradeMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gradeMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma flip_grade : flipMat * gradeMat = -(gradeMat * flipMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flipMat, gradeMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma flip_hermitian : flipMat.IsHermitian := by
  change flipMatᴴ = flipMat
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flipMat, conjTranspose_apply]

private lemma grade_hermitian : gradeMat.IsHermitian := by
  change gradeMatᴴ = gradeMat
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gradeMat, conjTranspose_apply]

private lemma neg_kron_left {ι κ : Type} (A : Sq ι) (B : Sq κ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp

private lemma neg_kron_right {ι κ : Type} (A : Sq ι) (B : Sq κ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp

private def clifford : (n : ℕ) → Fin n → Sq (Cube n)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (flipMat ⊗ₖ (1 : Sq (Cube n)))
      (fun j => gradeMat ⊗ₖ clifford n j) i

private def parity : (n : ℕ) → Sq (Cube n)
  | 0 => 1
  | n + 1 => gradeMat ⊗ₖ parity n

private lemma clifford_zero (n : ℕ) :
    clifford (n + 1) 0 = flipMat ⊗ₖ (1 : Sq (Cube n)) := rfl

private lemma clifford_succ {n : ℕ} (i : Fin n) :
    clifford (n + 1) i.succ = gradeMat ⊗ₖ clifford n i := rfl

private lemma clifford_hermitian (n : ℕ) (i : Fin n) : (clifford n i).IsHermitian := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (clifford (n + 1) 0)ᴴ = _
      rw [clifford_zero, conjTranspose_kronecker, flip_hermitian.eq, conjTranspose_one]
    · change (clifford (n + 1) j.succ)ᴴ = _
      rw [clifford_succ, conjTranspose_kronecker, grade_hermitian.eq, (ih j).eq]

private lemma clifford_sq (n : ℕ) (i : Fin n) : clifford n i * clifford n i = 1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [clifford_zero, ← mul_kronecker_mul, flip_sq, one_mul, one_kronecker_one]
    · rw [clifford_succ, ← mul_kronecker_mul, grade_sq, ih j, one_kronecker_one]

private lemma clifford_anti (n : ℕ) (i j : Fin n) (hne : i ≠ j) :
    clifford n i * clifford n j = -(clifford n j * clifford n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    revert hne
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun b _ => ?_) j
      rw [clifford_zero, clifford_succ, ← mul_kronecker_mul, ← mul_kronecker_mul,
        one_mul, mul_one, flip_grade, neg_kron_left]
    · refine Fin.cases (fun _ => ?_) (fun b h => ?_) j
      · rw [clifford_zero, clifford_succ, ← mul_kronecker_mul, ← mul_kronecker_mul,
          one_mul, mul_one, flip_grade, neg_kron_left, neg_neg]
      · rw [clifford_succ, clifford_succ, ← mul_kronecker_mul, ← mul_kronecker_mul,
          grade_sq, ih a b (fun eq => h (congrArg Fin.succ eq)), neg_kron_right]

private lemma parity_sq (n : ℕ) : parity n * parity n = 1 := by
  induction n with
  | zero => exact one_mul _
  | succ n ih =>
    change (gradeMat ⊗ₖ parity n) * (gradeMat ⊗ₖ parity n) = _
    rw [← mul_kronecker_mul, grade_sq, ih, one_kronecker_one]

private lemma clifford_parity (n : ℕ) (i : Fin n) :
    clifford n i * parity n = -(parity n * clifford n i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [clifford_zero]
      change (flipMat ⊗ₖ (1 : Sq (Cube n))) * (gradeMat ⊗ₖ parity n) =
        -((gradeMat ⊗ₖ parity n) * (flipMat ⊗ₖ (1 : Sq (Cube n))))
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, flip_grade, neg_kron_left]
    · rw [clifford_succ]
      change (gradeMat ⊗ₖ clifford n j) * (gradeMat ⊗ₖ parity n) =
        -((gradeMat ⊗ₖ parity n) * (gradeMat ⊗ₖ clifford n j))
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ih j, neg_kron_right]

private def signedTerm (n : ℕ) (s : Fin n → Bool) (i : Fin n) : Sq (Cube n) :=
  if s i = true then clifford n i else -clifford n i

private lemma signedTerm_pair (n : ℕ) (s : Fin n → Bool) (i j : Fin n) :
    signedTerm n s i * signedTerm n s j + signedTerm n s j * signedTerm n s i =
      if i = j then 1 + 1 else 0 := by
  by_cases h : i = j
  · subst j
    by_cases h : s i = true <;> simp [signedTerm, h, clifford_sq]
  · have anti := clifford_anti n i j h
    by_cases hi : s i = true <;> by_cases hj : s j = true <;>
      simp [signedTerm, hi, hj, h, anti]

private lemma signedSquare (n : ℕ) (s : Fin n → Bool) :
    (∑ i, signedTerm n s i) * (∑ i, signedTerm n s i) = (n : Sq (Cube n)) := by
  classical
  let S := ∑ i, signedTerm n s i
  have pair : S * S + S * S = (n : Sq (Cube n)) + (n : Sq (Cube n)) := by
    change (∑ i, signedTerm n s i) * (∑ i, signedTerm n s i) +
      (∑ i, signedTerm n s i) * (∑ i, signedTerm n s i) = _
    simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib, signedTerm_pair]
    simp [nsmul_eq_mul]
  change S * S = _
  ext i j
  have h := congrArg (fun M : Sq (Cube n) => M i j) pair
  simp only [Matrix.add_apply] at h
  linear_combination h / 2

private lemma signedParity (n : ℕ) (s : Fin n → Bool) :
    (∑ i, signedTerm n s i) * parity n = -(parity n * ∑ i, signedTerm n s i) := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : s i = true <;> simp [signedTerm, h, clifford_parity]

private lemma largeKernel {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S T J : Module.End ℂ V) (hST : S * T = T * S) (hSq : S * S = T * T)
    (hSJ : S * J = -(J * S)) (hTJ : T * J = J * T) (hJ : J * J = 1) :
    Module.finrank ℂ V ≤ 2 * Module.finrank ℂ (LinearMap.ker (S + T)) := by
  let F : Module.End ℂ V := S - T
  let G : Module.End ℂ V := S + T
  have zeroProduct : G * F = 0 := by
    calc
      G * F = S * S - T * T + (T * S - S * T) := by dsimp [F, G]; noncomm_ring
      _ = 0 := by rw [hST, hSq]; simp
  have exchange : G * J = -(J * F) := by
    change (S + T) * J = -(J * (S - T))
    rw [add_mul, hSJ, hTJ, mul_sub]; abel
  have rangeLe : LinearMap.range F ≤ LinearMap.ker G := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrArg (fun E : Module.End ℂ V => E x) zeroProduct
  let inject : LinearMap.ker F →ₗ[ℂ] LinearMap.ker G :=
    (J.comp (LinearMap.ker F).subtype).codRestrict (LinearMap.ker G) (fun x => by
      have hx := LinearMap.mem_ker.mp x.property
      have link := congrArg (fun E : Module.End ℂ V => E x.val) exchange
      simpa [LinearMap.mem_ker, Module.End.mul_apply, hx] using link)
  have leftInverse (x : V) : J (J x) = x :=
    congrArg (fun E : Module.End ℂ V => E x) hJ
  have injective : Function.Injective inject := by
    intro x y heq
    apply Subtype.ext
    have same : J x.val = J y.val := congrArg Subtype.val heq
    simpa only [leftInverse] using congrArg J same
  have rangeBound := Submodule.finrank_mono rangeLe
  have kernelBound := LinearMap.finrank_le_finrank_of_injective injective
  have total := F.finrank_range_add_finrank_ker
  change Module.finrank ℂ V ≤ 2 * Module.finrank ℂ (LinearMap.ker G)
  omega

private def leftTensor {ι : Type} [DecidableEq ι] : Sq ι →ₗ[ℂ] Sq (ι × ι) where
  toFun A := A ⊗ₖ 1
  map_add' A B := Matrix.add_kronecker A B 1
  map_smul' c A := Matrix.smul_kronecker c A 1

private def rightTensor {ι : Type} [DecidableEq ι] : Sq ι →ₗ[ℂ] Sq (ι × ι) where
  toFun A := 1 ⊗ₖ A
  map_add' A B := Matrix.kronecker_add 1 A B
  map_smul' c A := Matrix.kronecker_smul c 1 A

private lemma leftTensor_apply {ι : Type} [DecidableEq ι] (A : Sq ι) :
    leftTensor A = A ⊗ₖ (1 : Sq ι) := rfl

private lemma rightTensor_apply {ι : Type} [DecidableEq ι] (A : Sq ι) :
    rightTensor A = (1 : Sq ι) ⊗ₖ A := rfl

private lemma spectrumInvolution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Sq ι) (hA : A * A = 1) (z : ℂ) (hz : z ∈ spectrum ℂ A) : ‖z‖ = 1 := by
  have h := spectrum.pow_mem_pow A 2 hz
  rw [pow_two, hA, spectrum.one_eq, Set.mem_singleton_iff] at h
  have hn : ‖z‖ ^ 2 = (1 : ℝ) ^ 2 := by
    simpa [norm_mul] using congrArg norm h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with heq | heq
  · exact heq
  · linarith [norm_nonneg z]

private lemma witness (m : ℕ) :
    ∃ (N : ℕ) (M : Fin (m + m) → Sq (Fin N)), 0 < N ∧
      (∀ i, (M i).IsHermitian) ∧ (∀ i, ∀ z ∈ spectrum ℂ (M i), ‖z‖ = 1) ∧
      ∀ (r : ℝ), 0 < r → ∀ s, N ≤ 2 * OMA.S_mo_232216.smallCount
        (OMA.S_mo_232216.signedSum M s) r := by
  classical
  let N := Fintype.card (Cube m × Cube m)
  have hN : 0 < N := Fintype.card_pos
  let eqv := Fintype.equivFin (Cube m × Cube m)
  let part : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  let R : Sq (Cube m × Cube m) ≃ₐ[ℂ] Sq (Fin N) := Matrix.reindexAlgEquiv ℂ ℂ eqv
  let V : Sq (Cube m × Cube m) ≃ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
    R.trans Matrix.toLinAlgEquiv'
  let B : Fin m ⊕ Fin m → Sq (Cube m × Cube m) :=
    Sum.elim (fun i => leftTensor (clifford m i)) (fun i => rightTensor (clifford m i))
  let M : Fin (m+m) → Sq (Fin N) := fun i => R (B (part.symm i))
  have hHermitian (i) : (B i).IsHermitian := by
    cases i with
    | inl i =>
      change (leftTensor (clifford m i))ᴴ = leftTensor (clifford m i)
      simp [leftTensor_apply, conjTranspose_kronecker, (clifford_hermitian m i).eq]
    | inr i =>
      change (rightTensor (clifford m i))ᴴ = rightTensor (clifford m i)
      simp [rightTensor_apply, conjTranspose_kronecker, (clifford_hermitian m i).eq]
  have hInvolution (i) : B i * B i = 1 := by
    cases i with
    | inl i =>
      change leftTensor (clifford m i) * leftTensor (clifford m i) = _
      simp only [leftTensor_apply, ← mul_kronecker_mul, clifford_sq, one_mul, one_kronecker_one]
    | inr i =>
      change rightTensor (clifford m i) * rightTensor (clifford m i) = _
      simp only [rightTensor_apply, ← mul_kronecker_mul, clifford_sq, one_mul, one_kronecker_one]
  refine ⟨N, M, hN, ?_, ?_, ?_⟩
  · intro i
    exact (hHermitian (part.symm i)).reindex eqv
  · intro i z hz
    apply @spectrumInvolution (Fin N) _ _ ⟨⟨0, hN⟩⟩ (M i) _ z hz
    change R (B (part.symm i)) * R (B (part.symm i)) = _
    rw [← map_mul, hInvolution, map_one]
  · intro r hr s
    let l := ∑ i, signedTerm m (fun j => s (part (.inl j))) i
    let t := ∑ i, signedTerm m (fun j => s (part (.inr j))) i
    let S := leftTensor l
    let T := rightTensor t
    let J := leftTensor (parity m)
    have hST : S * T = T * S := by
      simp [S, T, leftTensor_apply, rightTensor_apply, ← mul_kronecker_mul]
    have hSq : S * S = T * T := by
      simp only [S, T, leftTensor_apply, rightTensor_apply, ← mul_kronecker_mul, one_mul]
      rw [show l * l = (m : Sq (Cube m)) from signedSquare _ _,
          show t * t = (m : Sq (Cube m)) from signedSquare _ _]
      have hleft := Matrix.natCast_kronecker_natCast (m := Cube m) (n := Cube m) (α := ℂ) m 1
      have hright := Matrix.natCast_kronecker_natCast (m := Cube m) (n := Cube m) (α := ℂ) 1 m
      have e1 : (m : Sq (Cube m)) ⊗ₖ 1 = (m : Sq (Cube m × Cube m)) := by
        simpa only [Nat.cast_one, Nat.mul_one] using hleft
      have e2 : (1 : Sq (Cube m)) ⊗ₖ (m : Sq (Cube m)) = (m : Sq (Cube m × Cube m)) := by
        simpa only [Nat.cast_one, Nat.one_mul] using hright
      exact e1.trans e2.symm
    have hSJ : S * J = -(J * S) := by
      simp only [S, J, leftTensor_apply, ← mul_kronecker_mul, one_mul]
      rw [show l * parity m = -(parity m * l) from signedParity _ _, neg_kron_left]
    have hTJ : T * J = J * T := by
      simp [T, J, leftTensor_apply, rightTensor_apply, ← mul_kronecker_mul]
    have hJ : J * J = 1 := by
      simp [J, leftTensor_apply, ← mul_kronecker_mul, parity_sq]
    have transferred {A C : Sq (Cube m × Cube m)} (h : A * C = C * A) :
        V A * V C = V C * V A := by simpa only [← map_mul] using congrArg V h
    have rank := largeKernel (V S) (V T) (V J) (transferred hST)
      (by simpa only [← map_mul] using congrArg V hSq)
      (by simpa only [← map_mul, ← map_neg] using congrArg V hSJ) (transferred hTJ)
      (by rw [← map_mul, hJ, map_one])
    have sumBridge : (∑ i, if s i = true then M i else -M i) = R (S + T) := by
      rw [show (∑ i, if s i = true then M i else -M i) =
        ∑ i : Fin m ⊕ Fin m, if s (part i) = true then M (part i) else -M (part i) from
          (Equiv.sum_comp part _).symm, Fintype.sum_sum_type, map_add]
      congr 1
      · simp only [M, Equiv.symm_apply_apply, B, Sum.elim_inl, S, l, map_sum]
        congr 1
        funext i
        by_cases hi : s (part (Sum.inl i)) = true <;> simp [signedTerm, hi]
      · simp only [M, Equiv.symm_apply_apply, B, Sum.elim_inr, T, t, map_sum]
        congr 1
        funext i
        by_cases hi : s (part (Sum.inr i)) = true <;> simp [signedTerm, hi]
    let small : Submodule ℂ (Fin N → ℂ) :=
      ⨆ z : {w : ℂ // ‖w‖ < r}, Module.End.eigenspace
        (Matrix.toLin' (OMA.S_mo_232216.signedSum M s)) z.val
    have includeKer : LinearMap.ker (V S + V T) ≤ small := by
      apply le_trans _ (le_iSup _ (⟨0, by simpa using hr⟩ : {w : ℂ // ‖w‖ < r}))
      intro x hx
      have hx' := LinearMap.mem_ker.mp hx
      change x ∈ Module.End.eigenspace _ (0 : ℂ)
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      have hy : (Matrix.toLin' (R (S + T))) x = 0 := by
        rw [← map_add] at hx'
        exact hx'
      rw [OMA.S_mo_232216.signedSum, sumBridge, map_smul]
      simp only [LinearMap.smul_apply, hy, smul_zero]
    have dimLe := Submodule.finrank_mono includeKer
    have nEq : Module.finrank ℂ (Fin N → ℂ) = N := by simp [Module.finrank_fintype_fun_eq_card]
    rw [nEq] at rank
    change N ≤ 2 * Module.finrank ℂ small
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := by
  intro h
  obtain ⟨r, hr, k₀, hK⟩ := h 1 (by norm_num) (1/4) (1/2) (by norm_num) (by norm_num)
  let m := k₀ + 1
  obtain ⟨N, M, hN, hHermitian, hSpectrum, hNullity⟩ := witness m
  have bound := hK (m+m) (by dsimp [m]; omega) (by dsimp [m]; omega)
    N hN M hHermitian (fun i z hz => by rw [hSpectrum i z hz]; exact ⟨le_rfl, le_rfl⟩)
  have noGood : ({s : Fin (m+m) → Bool | (OMA.S_mo_232216.smallCount
      (OMA.S_mo_232216.signedSum M s) r : ℝ) ≤ (1/4) * N} : Set _) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hn := hNullity r hr s
    have hn' : (N : ℝ) ≤ 2 * (OMA.S_mo_232216.smallCount
        (OMA.S_mo_232216.signedSum M s) r : ℝ) := by exact_mod_cast hn
    change (OMA.S_mo_232216.smallCount (OMA.S_mo_232216.signedSum M s) r : ℝ) ≤ (1/4) * N at hs
    have hp : (0 : ℝ) < N := by exact_mod_cast hN
    linarith
  rw [noGood, Set.ncard_empty, Nat.cast_zero] at bound
  have hpos : (0 : ℝ) < (1 - 1/2) * (2 : ℝ) ^ (m+m) := by positivity
  exact (not_le_of_gt hpos) bound

end
