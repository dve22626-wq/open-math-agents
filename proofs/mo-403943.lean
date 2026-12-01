import OMAStatements.S_mo_403943

/-!
# Center of the truncated invariant differential operator algebra

Source: https://mathoverflow.net/questions/403943 (Nikolay Grantcharov).
Proof contributor: @dve22626-wq.

Multiplication by the Frobenius power commutes with the generators by the
Hasse product rule. A central operator also commutes with multiplication by
the square of the variable, and these two commutations recover multiplication
by the variable in odd characteristic. In characteristic two the variable
itself is invariant. The diagonal operators formed from Hasse derivatives
detect the base-p digits of the exponents by Lucas's theorem.
-/

open Polynomial

namespace OMA.Proof_mo_403943

open OMA.S_mo_403943

variable {k : Type*} [Field k]

private lemma mult_apply (f g : k[X]) : mult f g = f * g := rfl

private lemma sign_mul (f g : k[X]) :
    signOp k (f * g) = signOp k f * signOp k g :=
  map_mul (aeval (-X : k[X])) f g

private lemma sign_coeff (f : k[X]) (a : ℕ) :
    (signOp k f).coeff a = (-1 : k) ^ a * f.coeff a := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg, mul_add]
  | monomial n c =>
    change (aeval (-X : k[X]) (monomial n c)).coeff a = _
    rw [aeval_monomial]
    change (C c * (-X) ^ n).coeff a = _
    have hneg : (-1 : k[X]) ^ n = C ((-1 : k) ^ n) := by simp
    rw [neg_pow, hneg, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : a = n
    · subst a
      simp [mul_comm]
    · simp [h, Ne.symm h]

private lemma mem_single {p r j : ℕ} (g : k[X])
    (hj : j < 2 * p ^ r) (hs : Commute (signOp k) (mult g * hasseDeriv j)) :
    mult g * hasseDeriv j ∈ operators k p r :=
  Algebra.subset_adjoin ⟨hs, Submodule.subset_span ⟨j, g, hj, rfl⟩⟩

private lemma mult_mem {p r : ℕ} (f : k[X])
    (hbound : 0 < 2 * p ^ r) (hf : signOp k f = f) :
    mult f ∈ operators k p r := by
  apply Algebra.subset_adjoin
  refine ⟨?_, Submodule.subset_span ⟨0, f, hbound, ?_⟩⟩
  · apply LinearMap.ext
    intro g
    change signOp k (f * g) = f * signOp k g
    rw [sign_mul, hf]
  · apply LinearMap.ext
    intro g
    change f * g = f * hasseDeriv 0 g
    rw [hasseDeriv_zero']

private lemma diagonal_coeff (j a : ℕ) (g : k[X]) :
    (X ^ j * hasseDeriv j g).coeff a = (a.choose j : k) * g.coeff a := by
  rw [coeff_X_pow_mul']
  split_ifs with hj
  · rw [hasseDeriv_coeff, Nat.sub_add_cancel hj]
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

private lemma diagonal_mem {p r j : ℕ} (hj : j < 2 * p ^ r) :
    mult ((X : k[X]) ^ j) * hasseDeriv j ∈ operators k p r := by
  apply mem_single _ hj
  apply LinearMap.ext
  intro g
  apply Polynomial.ext
  intro a
  change (signOp k (X ^ j * hasseDeriv j g)).coeff a =
    (X ^ j * hasseDeriv j (signOp k g)).coeff a
  simp only [sign_coeff, diagonal_coeff]
  ac_rfl

variable {p : ℕ} [CharP k p] [hp : Fact p.Prime]

private lemma choose_cast_vanishes {a j s : ℕ}
    (ha : p ^ s ∣ a) (hj : 0 < j) (hjs : j < p ^ s) :
    (a.choose j : k) = 0 := by
  obtain ⟨b, rfl⟩ := ha
  have hpoly : ((X : k[X]) + 1) ^ (p ^ s * b) =
      expand k (p ^ s) ((X + 1) ^ b) := by
    rw [pow_mul, add_pow_char_pow _ _ p s]
    simp
  rw [← coeff_X_add_one_pow, hpoly, coeff_expand (pow_pos hp.out.pos _)]
  exact if_neg (fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd hj hd)) hjs)

private lemma hasse_vanishing {s j : ℕ} (f : k[X])
    (hf : ∀ a ∈ f.support, p ^ s ∣ a) (hj : 0 < j) (hjs : j < p ^ s) :
    hasseDeriv j f = 0 := by
  ext a
  rw [hasseDeriv_coeff, coeff_zero]
  by_cases ha : a + j ∈ f.support
  · rw [choose_cast_vanishes (hf _ ha) hj hjs, zero_mul]
  · rw [notMem_support_iff.mp ha, mul_zero]

private lemma hasse_mul_inert {s j : ℕ} (f g : k[X])
    (hf : ∀ a ∈ f.support, p ^ s ∣ a) (hj : j < p ^ s) :
    hasseDeriv j (f * g) = f * hasseDeriv j g := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, j)]
  · rw [hasseDeriv_zero']
  · intro ij hij hne
    have hsum : ij.1 + ij.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hpos : 0 < ij.1 := by
      rcases ij with ⟨a, b⟩
      by_contra! h
      apply hne
      exact Prod.ext (by omega) (by omega)
    rw [hasse_vanishing f hf hpos (by omega), zero_mul]
  · simp

private lemma commute_operators {r : ℕ} {f : k[X]} {T : Module.End k k[X]}
    (hf : ∀ a ∈ f.support, p ^ (r + 1) ∣ a) (hT : T ∈ operators k p r) :
    Commute (mult f) T := by
  have hb : 2 * p ^ r ≤ p ^ (r + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hp.out.two_le
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hT
  intro U hU
  have hspan : Submodule.span k
      {S : Module.End k k[X] | ∃ (j : ℕ) (g : k[X]),
        j < 2 * p ^ r ∧ S = mult g * hasseDeriv j} ≤
      (Subalgebra.centralizer k ({mult f} : Set (Module.End k k[X]))).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro S ⟨j, g, hj, rfl⟩
    change _ ∈ Subalgebra.centralizer k {mult f}
    rw [Subalgebra.mem_centralizer_iff]
    intro V hV
    have hV' : V = mult f := hV
    subst V
    apply LinearMap.ext
    intro z
    change f * (g * hasseDeriv j z) = g * hasseDeriv j (f * z)
    rw [hasse_mul_inert f z hf (hj.trans_le hb)]
    ac_rfl
  exact ((Subalgebra.mem_centralizer_iff k).mp (hspan hU.2)) _ (by simp)

private lemma pow_dvd_of_choose_zero (a s : ℕ)
    (h : ∀ i < s, (a.choose (p ^ i) : k) = 0) : p ^ s ∣ a := by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (by omega))
    have hc : ((p ^ s * b).choose (p ^ s * 1) : k) = (b.choose 1 : k) :=
      (CharP.natCast_eq_natCast k p).2 Choose.choose_pow_mul_pow_mul_modEq_choose_nat
    have hzero : (b : k) = 0 := by
      rw [mul_one, ← hb, Nat.choose_one_right] at hc
      exact hc.symm.trans (h s (by omega))
    obtain ⟨c, hc'⟩ := (CharP.cast_eq_zero_iff k p b).mp hzero
    exact ⟨c, by rw [hb, hc', pow_succ, mul_assoc]⟩

omit hp in
private lemma neg_one_eq_one_of_two (h : p = 2) : (-1 : k) = 1 := by
  have hzero : ((2 : ℕ) : k) = 0 :=
    (CharP.cast_eq_zero_iff k p 2).2 (by simp [h])
  push_cast at hzero
  linear_combination -hzero

private lemma mult_X_commutes {r : ℕ} {T : Module.End k k[X]}
    (hT : T ∈ operators k p r) (hcentral : ∀ S ∈ operators k p r, Commute S T) :
    Commute (mult (X : k[X])) T := by
  have hb : 0 < 2 * p ^ r := Nat.mul_pos (by decide) (pow_pos hp.out.pos _)
  by_cases h2 : p = 2
  · apply hcentral _ (mult_mem X hb ?_)
    ext a
    simp [sign_coeff, neg_one_eq_one_of_two (k := k) h2]
  · have hs : Commute (mult ((X : k[X]) ^ 2)) T := by
      apply hcentral _ (mult_mem (X ^ 2) hb ?_)
      change (aeval (-X : k[X])) ((X : k[X]) ^ 2) = X ^ 2
      simp
    let q := p ^ (r + 1)
    have hq : Commute (mult ((X : k[X]) ^ q)) T := by
      apply commute_operators (r := r) (p := p) _ hT
      intro a ha
      have hqa : a = q := by simpa [support_X_pow] using ha
      subst a
      exact dvd_rfl
    obtain ⟨d, hd⟩ := (hp.out.odd_of_ne_two h2).pow (n := r + 1)
    have hdecomp : q = 2 * d + 1 := by dsimp [q]; omega
    have he : Commute (mult ((X : k[X]) ^ (2 * d))) T := by
      rw [pow_mul]
      change Commute ((Algebra.lmul k k[X]) (((X : k[X]) ^ 2) ^ d)) T
      rw [map_pow]
      exact hs.pow_left d
    have hq_apply (z : k[X]) : X ^ q * T z = T (X ^ q * z) :=
      LinearMap.congr_fun hq.eq z
    have he_apply (z : k[X]) :
        X ^ (2 * d) * T z = T (X ^ (2 * d) * z) :=
      LinearMap.congr_fun he.eq z
    have hxq : (X : k[X]) ^ q = X ^ (2 * d) * X := by
      rw [hdecomp, pow_succ]
    change mult X * T = T * mult X
    apply LinearMap.ext
    intro z
    change X * T z = T (X * z)
    apply mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero : (X : k[X]) ≠ 0))
    calc
      X ^ (2 * d) * (X * T z) = X ^ q * T z := by rw [hxq, mul_assoc]
      _ = T (X ^ q * z) := hq_apply z
      _ = T (X ^ (2 * d) * (X * z)) := by rw [hxq, mul_assoc]
      _ = X ^ (2 * d) * T (X * z) := (he_apply _).symm

private lemma eq_mult_of_commute_X {T : Module.End k k[X]}
    (hT : Commute (mult (X : k[X])) T) : T = mult (T 1) := by
  have hpow (n : ℕ) : T (X ^ n) = X ^ n * T 1 := by
    have h : Commute (mult ((X : k[X]) ^ n)) T := by
      change Commute ((Algebra.lmul k k[X]) ((X : k[X]) ^ n)) T
      rw [map_pow]
      exact hT.pow_left n
    have hh : X ^ n * T 1 = T (X ^ n * 1) := LinearMap.congr_fun h.eq 1
    simpa using hh.symm
  apply LinearMap.ext
  intro f
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n a =>
    rw [← smul_X_eq_monomial, map_smul, map_smul, hpow, mult_apply, mul_comm]

omit [CharP k p] hp in
private lemma sign_fixed_of_mem {r : ℕ} {f : k[X]} (hf : mult f ∈ operators k p r) :
    signOp k f = f := by
  have hs : Commute (signOp k) (mult f) :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hf (fun _ h => h.1)
  have h : signOp k (f * 1) = f * signOp k 1 := LinearMap.congr_fun hs.eq 1
  have hone : signOp k (1 : k[X]) = 1 := map_one (aeval (-X : k[X]))
  simpa only [hone, mul_one] using h

private lemma cast_choose_zero_of_test {f : k[X]} {a j : ℕ} (ha : a ∈ f.support)
    (hz : hasseDeriv j f = 0) : (a.choose j : k) = 0 := by
  by_cases hj : j ≤ a
  · have h := congrArg (fun g : k[X] => g.coeff (a - j)) hz
    simp only [hasseDeriv_coeff, Nat.sub_add_cancel hj, coeff_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (mem_support_iff.mp ha)
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

private lemma main_proof (r : ℕ) (T : Module.End k k[X]) :
    (T ∈ operators k p r ∧ ∀ S ∈ operators k p r, Commute S T) ↔
      ∃ f : k[X], T = mult f ∧ ∀ a ∈ f.support, Nat.lcm 2 (p ^ (r + 1)) ∣ a := by
  have hb : 0 < 2 * p ^ r := Nat.mul_pos (by decide) (pow_pos hp.out.pos _)
  constructor
  · rintro ⟨hT, hcentral⟩
    obtain ⟨f, rfl⟩ : ∃ f : k[X], T = mult f :=
      ⟨T 1, eq_mult_of_commute_X (mult_X_commutes hT hcentral)⟩
    have hfix := sign_fixed_of_mem hT
    refine ⟨f, rfl, ?_⟩
    intro a ha
    have hd : p ^ (r + 1) ∣ a := by
      apply pow_dvd_of_choose_zero (k := k)
      intro i hi
      have hj : p ^ i < 2 * p ^ r := by
        have hle : p ^ i ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
        omega
      have h := LinearMap.congr_fun (hcentral _ (diagonal_mem hj)).eq (1 : k[X])
      change X ^ (p ^ i) * hasseDeriv (p ^ i) (f * 1) =
        f * (X ^ (p ^ i) * hasseDeriv (p ^ i) 1) at h
      rw [mul_one, hasseDeriv_apply_one _ (pow_pos hp.out.pos _), mul_zero, mul_zero] at h
      exact cast_choose_zero_of_test ha
        ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero))
    refine Nat.lcm_dvd ?_ hd
    by_cases h2 : p = 2
    · rw [← h2]
      exact dvd_trans (dvd_pow_self p (by omega : r + 1 ≠ 0)) hd
    · have hne : (-1 : k) ≠ 1 := by
        intro heq
        have hzero : ((2 : ℕ) : k) = 0 := by
          push_cast
          linear_combination -heq
        exact h2 (le_antisymm (Nat.le_of_dvd (by decide)
          ((CharP.cast_eq_zero_iff k p 2).mp hzero)) hp.out.two_le)
      have hc : (-1 : k) ^ a * f.coeff a = 1 * f.coeff a := by
        simpa only [sign_coeff, one_mul] using congrArg (fun g : k[X] => g.coeff a) hfix
      exact even_iff_two_dvd.mp ((neg_one_pow_eq_one_iff_even hne).mp
        (mul_right_cancel₀ (mem_support_iff.mp ha) hc))
  · rintro ⟨f, rfl, hf⟩
    have hfix : signOp k f = f := by
      ext a
      rw [sign_coeff]
      by_cases ha : a ∈ f.support
      · have heven : Even a :=
          even_iff_two_dvd.mpr (dvd_trans (Nat.dvd_lcm_left _ _) (hf _ ha))
        rw [heven.neg_one_pow, one_mul]
      · rw [notMem_support_iff.mp ha, mul_zero]
    refine ⟨mult_mem f hb hfix, ?_⟩
    intro S hS
    exact (commute_operators (fun a ha => dvd_trans (Nat.dvd_lcm_right _ _) (hf a ha)) hS).symm

end OMA.Proof_mo_403943

theorem OMA.solution : type_of% @OMA.S_mo_403943.main := by
  intro k hk p r hc hp T
  let _ : Fact p.Prime := ⟨hp⟩
  exact OMA.Proof_mo_403943.main_proof r T

