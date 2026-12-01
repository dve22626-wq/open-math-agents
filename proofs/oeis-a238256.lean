import OMAStatements.S_oeis_a238256

namespace Sol

open Finset

section TwoPrimes
open Real

private theorem real_main_inequality_two_primes {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    2 * x ^ 2 * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ :=
    fun x => Real.log 2 + 2 * Real.log x + √(2 * x) * Real.log (2 * x) - Real.log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < 2 * x ^ 2 * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos h)) (rpow_pos_of_pos (mul_pos two_pos h) _))
      (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = Real.log (2 * x ^ 2 * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x))
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos h5
    rw [log_div (mul_pos (mul_pos two_pos hx2) h7).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul (mul_pos two_pos hx2).ne' h7.ne', log_mul two_ne_zero hx2.ne', Real.log_pow,
      log_rpow h6, log_rpow zero_lt_four, ← mul_div_right_comm, ← mul_div, mul_comm x]
    push_cast
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos,
    ← mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have hlog : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x => Real.log x) :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
  have hsqrt : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x => √(2 * x) * Real.log (2 * x)) := by
    have hs := strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
      ((2 : ℝ) • LinearMap.id)
    refine hs.subset (fun t ht => ?_) (convex_Ioi 0.5)
    simp only [Set.mem_Ioi] at ht
    change (1 : ℝ) < 2 * t
    linarith
  have h : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact (concaveOn_const (Real.log 2) (convex_Ioi (0.5 : ℝ))).add (hlog.smul (by norm_num))
      · exact hsqrt
    · exact (convexOn_id (convex_Ioi (0.5 : ℝ))).smul
        (div_nonneg (log_nonneg (by norm_num1)) (by norm_num1))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by norm_num1)]
    norm_num1
  · have : √(2 * 512) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
      div_le_one (by positivity)]
    have h512 : (512 : ℝ) = 2 ^ (9 : ℕ) := by norm_num1
    have h1024 : (2 * 512 : ℝ) = 2 ^ (10 : ℕ) := by norm_num1
    have hpow : (2 : ℝ) * (2 ^ (9 : ℕ)) ^ 2 * (2 ^ (10 : ℕ)) ^ (32 : ℝ) = (2 : ℝ) ^ (339 : ℝ) := by
      rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, rpow_natCast,
        show (339 : ℝ) = ((339 : ℕ) : ℝ) by norm_num, rpow_natCast]
      rw [← pow_mul, ← pow_mul]
      calc (2 : ℝ) * 2 ^ (9 * 2) * 2 ^ (10 * 32)
          = 2 ^ 1 * 2 ^ 18 * 2 ^ 320 := by rw [pow_one]
        _ = 2 ^ (1 + 18 + 320) := by rw [← pow_add, ← pow_add]
        _ = 2 ^ 339 := rfl
    rw [h512, h1024] at *
    rw [hpow]
    conv in 4 => equals 2 ^ (2 : ℝ) => rw [rpow_two]; norm_num1
    rw [← rpow_mul (by norm_num1)]
    apply rpow_le_rpow_of_exponent_le (by norm_num1)
    norm_num1

private theorem nat_main_inequality_two_primes {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (real_main_inequality_two_primes (by exact_mod_cast n_large))
  have hring : (n : ℝ) * (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ) * 4 ^ ((2 * n / 3 : ℕ) : ℝ)
      = 2 * (n : ℝ) ^ 2 * (2 * (n : ℝ)) ^ ((2 * n).sqrt : ℝ) * 4 ^ ((2 * n / 3 : ℕ) : ℝ) := by ring
  rw [hring]
  gcongr
  · exact mod_cast (by omega : 0 < 2 * n)
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

private theorem centralBinom_le_of_at_most_one_prime (n : ℕ) (n_large : 512 ≤ n)
    (hcard : ((Finset.range (2 * n + 1)).filter fun p => p.Prime ∧ n < p).card ≤ 1) :
    n.centralBinom ≤ (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let S_low := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let S_high := (Finset.range (2 * n + 1)).filter fun p => p.Prime ∧ n < p
  let f x := x ^ n.centralBinom.factorization x
  have hdisj : Disjoint S_low S_high := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_low, Finset.mem_filter, Finset.mem_range] at hp1
    simp only [S_high, Finset.mem_filter, Finset.mem_range] at hp2
    omega
  have hsub : S_low ∪ S_high ⊆ Finset.range (2 * n + 1) := by
    refine Finset.union_subset ?_ (Finset.filter_subset _ _)
    intro p hp
    simp only [S_low, Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_range]; omega
  have hfac : n.centralBinom = (∏ x ∈ S_low, f x) * (∏ x ∈ S_high, f x) := by
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset hsub
    intro x hx hnot
    simp only [f]
    by_cases hxp : x.Prime
    · have hxle : x ≤ n := by
        by_contra hlt
        exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hxp, by omega⟩))
      have hx2 : 2 * n < 3 * x := by
        by_contra hle
        exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hxp⟩))
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hxle hx2,
        Nat.pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hxp, Nat.pow_zero]
  have hlow : ∏ x ∈ S_low, f x ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S_low (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  have hhigh : ∏ x ∈ S_high, f x ≤ 2 * n := by
    have hpt : ∀ p ∈ S_high, f p ≤ 2 * n := fun p hp => by
      simp only [S_high, Finset.mem_filter, Finset.mem_range] at hp
      have hle1 : n.centralBinom.factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (by nlinarith)
      have hf1 : f p ≤ p := (pow_right_mono₀ hp.2.1.one_lt.le hle1).trans (pow_one p).le
      omega
    calc ∏ x ∈ S_high, f x ≤ ∏ _x ∈ S_high, (2 * n) := Finset.prod_le_prod' hpt
      _ = (2 * n) ^ S_high.card := Finset.prod_const _
      _ ≤ (2 * n) ^ 1 := pow_right_mono₀ n2_pos hcard
      _ = 2 * n := pow_one _
  rw [hfac]
  calc (∏ x ∈ S_low, f x) * (∏ x ∈ S_high, f x)
      ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * (2 * n) := Nat.mul_le_mul hlow hhigh
    _ = (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring

private lemma two_primes_step (A q1 q2 : ℕ) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hlt : q1 < q2) (h2 : q2 ≤ 2 * A)
    (ih : ∀ n, 6 ≤ n → n < A → ∃ p q, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2 * n) :
    ∀ n, 6 ≤ n → n < q1 → ∃ p q, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2 * n := by
  intro n hn hn_lt
  by_cases hA : n < A
  · exact ih n hn hA
  · exact ⟨q1, q2, hq1, hq2, hn_lt, hlt, by omega⟩

theorem exists_two_primes_gt_and_le_two_mul (n : ℕ) (hn : 6 ≤ n) :
    ∃ p q, p.Prime ∧ q.Prime ∧ n < p ∧ p < q ∧ q ≤ 2 * n := by
  rcases lt_or_ge 511 n with h512 | hlt
  · let S_high := (Finset.range (2 * n + 1)).filter fun p => p.Prime ∧ n < p
    have hcard : 2 ≤ S_high.card := by
      by_contra hlt2
      have hcard1 : S_high.card ≤ 1 := by omega
      have hup := centralBinom_le_of_at_most_one_prime n h512 hcard1
      have hlo := Nat.four_pow_lt_mul_centralBinom n (by omega)
      have hineq := nat_main_inequality_two_primes h512
      have hmul : n * n.centralBinom ≤
          n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
        calc n * n.centralBinom
            ≤ n * ((2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) :=
              Nat.mul_le_mul_left n hup
          _ = n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
      omega
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hcard
    simp only [S_high, Finset.mem_filter, Finset.mem_range] at hp hq
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact ⟨p, q, hp.2.1, hq.2.1, hp.2.2, hpq, by omega⟩
    · exact ⟨q, p, hq.2.1, hp.2.1, hq.2.2, hqp, by omega⟩
  · suffices ∀ m, 6 ≤ m → m < 547 → ∃ p q, p.Prime ∧ q.Prime ∧ m < p ∧ p < q ∧ q ≤ 2 * m from
      this n hn (by omega)
    refine two_primes_step 317 547 631 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 277 317 547 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 163 277 317 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 139 163 277 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 83 139 163 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 73 83 139 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 43 73 83 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 37 43 73 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 23 37 43 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 19 23 37 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 13 19 23 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 11 13 19 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 7 11 13 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    refine two_primes_step 6 7 11 (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) ?_
    intro m hm hlt6; omega

lemma exists_two_primes_ge_and_le_two_mul {n : ℕ} (hn : 4 ≤ n) :
    ∃ p q, p.Prime ∧ q.Prime ∧ n ≤ p ∧ p < q ∧ q ≤ 2 * n := by
  rcases eq_or_ne n 4 with rfl | hne4
  · exact ⟨5, 7, by norm_num1, by norm_num1, by omega, by omega, by omega⟩
  · rcases eq_or_ne n 5 with rfl | hne5
    · exact ⟨5, 7, by norm_num1, by norm_num1, by omega, by omega, by omega⟩
    · obtain ⟨p, q, hp, hq, hnp, hpq, hq2n⟩ := exists_two_primes_gt_and_le_two_mul n (by omega)
      exact ⟨p, q, hp, hq, hnp.le, hpq, hq2n⟩

end TwoPrimes

section LeftSide

open OMA.S_oeis_a238256

lemma A060308_eq_of_mem {k : ℕ} (hk : 1 ≤ k) :
    (A060308 k).Prime ∧ A060308 k ≤ 2 * k ∧ ∀ q : ℕ, q.Prime → q ≤ 2 * k → q ≤ A060308 k := by
  have hne : {p : ℕ | p.Prime ∧ p ≤ 2 * k}.Nonempty := ⟨2, Nat.prime_two, by omega⟩
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ≤ 2 * k} := ⟨2 * k, fun _ h => h.2⟩
  have hmem : A060308 k ∈ {p : ℕ | p.Prime ∧ p ≤ 2 * k} := Nat.sSup_mem hne hbdd
  exact ⟨hmem.1, hmem.2, fun q hqp hq2 => le_csSup hbdd ⟨hqp, hq2⟩⟩

lemma A060308_one : A060308 1 = 2 := by
  have h := A060308_eq_of_mem (by omega : 1 ≤ 1)
  exact le_antisymm (by have := h.2.1; omega) (h.2.2 2 Nat.prime_two (by omega))

lemma image_A060308_eq {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).image A060308 = (Finset.range (2 * n + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have h := A060308_eq_of_mem hk.1
    exact ⟨by omega, h.1⟩
  · rintro ⟨hp2n, hp⟩
    rcases eq_or_ne p 2 with rfl | hp2
    · exact ⟨1, ⟨le_rfl, hn⟩, A060308_one⟩
    · have hodd : ¬ 2 ∣ p := (Nat.Prime.odd_of_ne_two hp hp2).not_two_dvd_nat
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      let k := (p + 1) / 2
      have hk_eq : 2 * k = p + 1 := by omega
      have hk_mem : 1 ≤ k ∧ k ≤ n := by omega
      refine ⟨k, hk_mem, ?_⟩
      have h := A060308_eq_of_mem hk_mem.1
      refine le_antisymm ?_ (h.2.2 p hp (by omega))
      have hne_even : A060308 k ≠ 2 * k := by
        intro heq
        have h2d : 2 ∣ 2 * k := dvd_mul_right 2 k
        rw [← heq] at h2d
        rcases (Nat.Prime.dvd_iff_eq h.1 (by omega)).mp h2d with h2eq
        exact absurd h2eq.symm (by omega)
      have hle := h.2.1
      omega

lemma a_eq_second_prime {n p1 p2 : ℕ} (hn : 2 ≤ n) (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hp21 : p2 < p1) (hp12n : p1 ≤ 2 * n)
    (hno1 : ∀ q, q.Prime → q ≤ 2 * n → q ≤ p1)
    (hno2 : ∀ q, q.Prime → q < p1 → q ≤ p2) :
    a n = p2 := by
  unfold a noncomposite
  rw [image_A060308_eq (by omega)]
  set P := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hP1 : P = insert p1 ((Finset.range p1).filter Nat.Prime) := by
    ext q
    simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hq2n, hqp⟩
      have hle := hno1 q hqp (by omega)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hqp⟩
    · rintro (rfl | ⟨hlt, hqp⟩)
      · exact ⟨by omega, hp1⟩
      · exact ⟨by omega, hqp⟩
  have hp1_not : p1 ∉ (Finset.range p1).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and, not_false_eq_true]
  have hP2 : (Finset.range p1).filter Nat.Prime = insert p2 ((Finset.range p2).filter Nat.Prime) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hqp1, hqp⟩
      have hle := hno2 q hqp hqp1
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hqp⟩
    · rintro (rfl | ⟨hlt, hqp⟩)
      · exact ⟨hp21, hp2⟩
      · exact ⟨lt_trans hlt hp21, hqp⟩
  have hp2_not : p2 ∉ (Finset.range p2).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range, lt_self_iff_false, false_and, not_false_eq_true]
  have hcard : P.card = Nat.count Nat.Prime p2 + 2 := by
    rw [hP1, Finset.card_insert_of_notMem hp1_not, hP2, Finset.card_insert_of_notMem hp2_not,
      Nat.count_eq_card_filter_range]
  rw [hcard, if_neg (by omega), show Nat.count Nat.Prime p2 + 2 - 2 = Nat.count Nat.Prime p2 by omega,
    Nat.nth_count hp2]

lemma top_two_primes_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ p1 p2, p1.Prime ∧ p2.Prime ∧ n ≤ p2 ∧ p2 < p1 ∧ p1 ≤ 2 * n - 1 ∧
      (∀ q, q.Prime → q ≤ 2 * n → q ≤ p1) ∧
      (∀ q, q.Prime → q < p1 → q ≤ p2) := by
  obtain ⟨u, v, hu, hv, hnu, huv, hv2n⟩ := exists_two_primes_ge_and_le_two_mul hn
  let P := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hvmem : v ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv⟩
  have humem : u ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩
  have hPne : P.Nonempty := ⟨v, hvmem⟩
  let p1 := P.max' hPne
  have hp1_mem : p1 ∈ P := Finset.max'_mem P hPne
  have hp1_pr : p1.Prime := (Finset.mem_filter.mp hp1_mem).2
  have hp1_le : p1 ≤ 2 * n := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp1_mem).1; omega
  have hvp1 : v ≤ p1 := Finset.le_max' P v hvmem
  have hu_erase : u ∈ P.erase p1 := Finset.mem_erase.mpr ⟨by omega, humem⟩
  have hne2 : (P.erase p1).Nonempty := ⟨u, hu_erase⟩
  let p2 := (P.erase p1).max' hne2
  have hp2_mem : p2 ∈ P.erase p1 := Finset.max'_mem (P.erase p1) hne2
  have hp2_P : p2 ∈ P := (Finset.mem_erase.mp hp2_mem).2
  have hp2_pr : p2.Prime := (Finset.mem_filter.mp hp2_P).2
  have hp2_ne : p2 ≠ p1 := (Finset.mem_erase.mp hp2_mem).1
  have hp2_le : p2 ≤ p1 := Finset.le_max' P p2 hp2_P
  have hup2 : u ≤ p2 := Finset.le_max' (P.erase p1) u hu_erase
  have hp1_odd : p1 ≠ 2 := by omega
  have hp1_not2n : p1 ≠ 2 * n := by
    intro heq
    have h2 : 2 ∣ 2 * n := dvd_mul_right 2 n
    rw [← heq] at h2
    rcases (Nat.Prime.dvd_iff_eq hp1_pr (by omega)).mp h2 with h2eq
    exact hp1_odd h2eq
  refine ⟨p1, p2, hp1_pr, hp2_pr, by omega, by omega, by omega, ?_, ?_⟩
  · intro q hq hq2n
    exact Finset.le_max' P q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
  · intro q hq hqp1
    exact Finset.le_max' (P.erase p1) q (Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩⟩)

end LeftSide

section FiniteDiff

open OMA.S_oeis_a238256

private lemma sum_diff_binom (i : ℕ) (g : ℕ → ℚ) :
    (∑ r ∈ Finset.range (i + 2),
      ((-1 : ℤ) ^ (i + 1 - r) * ((i + 1).choose r : ℤ) : ℚ) * g r) =
    (∑ r ∈ Finset.range (i + 1),
      ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * g (r + 1)) -
    (∑ r ∈ Finset.range (i + 1),
      ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * g r) := by
  rw [Finset.sum_range_succ']
  have h0 : ((-1 : ℤ) ^ (i + 1 - 0) * ((i + 1).choose 0 : ℤ) : ℚ) * g 0 =
      - (((-1 : ℤ) ^ (i - 0) * (i.choose 0 : ℤ) : ℚ) * g 0) := by
    simp [pow_succ]
  have hshift :
      (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i + 1 - (r + 1)) * ((i + 1).choose (r + 1) : ℤ) : ℚ) * g (r + 1)) =
      (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * g (r + 1)) +
      (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show i + 1 - (r + 1) = i - r by omega, Nat.choose_succ_succ]
    push_cast
    ring
  rw [hshift, h0]
  have htail :
      (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1)) -
      (((-1 : ℤ) ^ (i - 0) * (i.choose 0 : ℤ) : ℚ) * g 0) =
      - (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * g r) := by
    have hrhs : (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * g r) =
        ((-1 : ℤ) ^ (i - 0) * (i.choose 0 : ℤ) : ℚ) * g 0 +
        ∑ r ∈ Finset.range i,
          ((-1 : ℤ) ^ (i - (r + 1)) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hlhs : (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1)) =
        ∑ r ∈ Finset.range i,
          ((-1 : ℤ) ^ (i - r) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self]
      simp
    rw [hrhs, hlhs]
    have hneg : (∑ r ∈ Finset.range i,
        ((-1 : ℤ) ^ (i - r) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1)) =
        - ∑ r ∈ Finset.range i,
          ((-1 : ℤ) ^ (i - (r + 1)) * (i.choose (r + 1) : ℤ) : ℚ) * g (r + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [show i - r = (i - (r + 1)) + 1 by omega, pow_succ]
      push_cast
      ring
    rw [hneg]
    ring
  linarith

lemma T_eq_sum (i j : ℕ) :
    T i j = ∑ r ∈ Finset.range (i + 1),
      ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * bernoulli' (j + r) := by
  induction i generalizing j with
  | zero => simp [T]
  | succ i ih =>
    rw [T, ih (j + 1), ih j]
    have hg := sum_diff_binom i (fun r => bernoulli' (j + r))
    have hshift : (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * bernoulli' (j + 1 + r)) =
        (∑ r ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - r) * (i.choose r : ℤ) : ℚ) * bernoulli' (j + (r + 1))) :=
      Finset.sum_congr rfl fun r _ => by rw [show j + 1 + r = j + (r + 1) by omega]
    rw [hshift, ← hg]

end FiniteDiff

section BernoulliDen

open OMA.S_oeis_a238256

private lemma not_dvd_den_of_mul_int (z : ℤ) (q : ℚ) (p : ℕ) (hp : ¬ p ∣ q.den) :
    ¬ p ∣ ((z : ℚ) * q).den := by
  intro hdvd
  have h1 := Rat.mul_den_dvd (z : ℚ) q
  rw [Rat.den_intCast, one_mul] at h1
  exact hp (hdvd.trans h1)

private lemma not_dvd_den_add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a + b).den := fun h =>
  (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma not_dvd_den_sub {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ p ∣ (a - b).den := by
  rw [sub_eq_add_neg]
  exact not_dvd_den_add hp ha (by simpa using hb)

private lemma not_dvd_den_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {p : ℕ} (hp : p.Prime)
    (hf : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Rat.den_ofNat]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact not_dvd_den_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma not_dvd_den_one_div {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    ¬ p ∣ ((1 : ℚ) / q).den := by
  have hden : ((1 : ℚ) / q).den = q := by simp [hq.ne_zero]
  rw [hden]
  intro hdvd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm

private lemma bernoulli_decomp (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) :
    ((Odd k ∨ ¬ (p - 1) ∣ k) → ¬ p ∣ (bernoulli k).den) ∧
    ((Even k ∧ (p - 1) ∣ k) → ∃ R : ℚ, bernoulli k = R - (1 : ℚ) / p ∧ ¬ p ∣ R.den) := by
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | hodd
  · have ht_eq : k = 2 * t := by omega
    subst ht_eq
    have ht_pos : 0 < t := by omega
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen t
    let S := (Finset.range (2 * t + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * t
    have hB : bernoulli (2 * t) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by linarith
    constructor
    · rintro (hodd | hndvd)
      · exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩)
      · rw [hB]
        refine not_dvd_den_sub hp (by simp [hp.not_dvd_one]) ?_
        refine not_dvd_den_sum S _ hp fun q hq => ?_
        have hqf := (Finset.mem_filter.mp hq).2
        exact not_dvd_den_one_div hp hqf.1 (fun hqp => by subst hqp; exact hndvd hqf.2)
    · rintro ⟨_, hdvd⟩
      have hmem : p ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hdvd; omega), hp, hdvd⟩
      let R : ℚ := (z : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / q
      refine ⟨R, ?_, ?_⟩
      · have hsplit : ∑ q ∈ S, (1 : ℚ) / q = (1 : ℚ) / p + ∑ q ∈ S.erase p, (1 : ℚ) / q :=
          (Finset.add_sum_erase S (fun q => (1 : ℚ) / q) hmem).symm
        rw [hB, hsplit]
        dsimp only [R]
        ring
      · refine not_dvd_den_sub hp (by simp [hp.not_dvd_one]) ?_
        refine not_dvd_den_sum (S.erase p) _ hp fun q hq => ?_
        have hne := (Finset.mem_erase.mp hq).1
        have hqp := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2.1
        exact not_dvd_den_one_div hp hqp hne
  · have h0 : bernoulli k = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    constructor
    · intro _; rw [h0]; simp [hp.not_dvd_one]
    · rintro ⟨heven, _⟩
      exact absurd heven (Nat.not_even_iff_odd.mpr hodd)

private lemma dvd_den_of_sub_div_prime {p : ℕ} (hp : p.Prime) {x S : ℚ} {c : ℤ}
    (hS : ¬ p ∣ S.den) (hc : ¬ (p : ℤ) ∣ c) (hx : x = S - (c : ℚ) / p) :
    p ∣ x.den ∧ ¬ (p * p ∣ x.den) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hZ : (x.num : ℤ) * (S.den : ℤ) * (p : ℤ) =
      (S.num * (p : ℤ) - c * (S.den : ℤ)) * (x.den : ℤ) := by
    rw [← @Int.cast_inj ℚ]
    push_cast
    rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num S, hx]
    field_simp [hp_ne]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · rw [← Int.natCast_dvd_natCast]
    have hd1 : (p : ℤ) ∣ (S.num * (p : ℤ) - c * (S.den : ℤ)) * (x.den : ℤ) := by
      rw [← hZ]
      exact dvd_mul_left _ _
    have hd2 : (p : ℤ) ∣ c * (S.den : ℤ) * (x.den : ℤ) := by
      have heq : c * (S.den : ℤ) * (x.den : ℤ) =
          S.num * (x.den : ℤ) * (p : ℤ) - (S.num * (p : ℤ) - c * (S.den : ℤ)) * (x.den : ℤ) := by
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_left _ _) hd1
    rcases hpZ.dvd_or_dvd hd2 with hcs | hxd
    · rcases hpZ.dvd_or_dvd hcs with hcp | hSp
      · exact absurd hcp hc
      · exact absurd (Int.natCast_dvd_natCast.mp hSp) hS
    · exact hxd
  · intro hpp
    have hdvd_Z : (x.den : ℤ) ∣ x.num * ((S.den * p : ℕ) : ℤ) := by
      refine ⟨S.num * (p : ℤ) - c * (S.den : ℤ), ?_⟩
      calc x.num * ((S.den * p : ℕ) : ℤ)
          = x.num * (S.den : ℤ) * (p : ℤ) := by push_cast; ring
        _ = (S.num * (p : ℤ) - c * (S.den : ℤ)) * (x.den : ℤ) := hZ
        _ = (x.den : ℤ) * (S.num * (p : ℤ) - c * (S.den : ℤ)) := by ring
    have hdvd_nat : x.den ∣ x.num.natAbs * (S.den * p) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_Z
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
    have hcop : Nat.Coprime x.den x.num.natAbs := x.reduced.symm
    have hx_dvd : x.den ∣ S.den * p := hcop.dvd_of_dvd_mul_left hdvd_nat
    have hpp_dvd : p * p ∣ S.den * p := hpp.trans hx_dvd
    have hp_dvd_S : p ∣ S.den := Nat.dvd_of_mul_dvd_mul_right hp.pos hpp_dvd
    exact hS hp_dvd_S

lemma T_eq_sum_bernoulli {n : ℕ} (hn : 3 ≤ n) :
    T n (n - 1) = ∑ r ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) : ℚ) * bernoulli (n - 1 + r) := by
  rw [T_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]

lemma not_dvd_A190339_of_gt {n q : ℕ} (hn : 4 ≤ n) (hq : q.Prime) (hgt : 2 * n < q) :
    ¬ q ∣ A190339 (n - 1) := by
  rw [A190339, show n - 1 + 1 = n by omega, T_eq_sum_bernoulli (by omega)]
  refine not_dvd_den_sum _ _ hq fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [show ((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) : ℚ) =
      ((((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ)) : ℤ) : ℚ) by push_cast; rfl]
  refine not_dvd_den_of_mul_int _ _ q ?_
  refine (bernoulli_decomp (n - 1 + r) q (by omega) hq).1 (Or.inr ?_)
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

lemma prime_in_range_dvd_A190339 {n q : ℕ} (hn : 4 ≤ n) (hq : q.Prime)
    (hnq : n ≤ q) (hq2n : q ≤ 2 * n - 1) :
    q ∣ A190339 (n - 1) ∧ ¬ (q * q ∣ A190339 (n - 1)) := by
  rw [A190339, show n - 1 + 1 = n by omega, T_eq_sum_bernoulli (by omega)]
  have hq_ne2 : q ≠ 2 := by omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
  have hq_sub_even : Even (q - 1) := by obtain ⟨k, hk⟩ := hq_odd; exact ⟨k, by omega⟩
  let r0 : ℕ := q - n
  have hr0_mem : r0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hk0_eq : n - 1 + r0 = q - 1 := by omega
  obtain ⟨R0, hB0, hR0_den⟩ := (bernoulli_decomp (n - 1 + r0) q (by omega) hq).2
    ⟨by rw [hk0_eq]; exact hq_sub_even, by rw [hk0_eq]⟩
  let c0 : ℤ := (-1 : ℤ) ^ (n - r0) * (n.choose r0 : ℤ)
  have hc0_ndvd : ¬ (q : ℤ) ∣ c0 := by
    intro hdvd
    have hpow : (-1 : ℤ) ^ (n - r0) * (-1 : ℤ) ^ (n - r0) = 1 := by
      rw [← mul_pow, show (-1 : ℤ) * -1 = 1 by rfl, one_pow]
    have hdvd2 : (q : ℤ) ∣ (n.choose r0 : ℤ) := by
      have heq : (n.choose r0 : ℤ) = (-1 : ℤ) ^ (n - r0) * c0 := by
        dsimp only [c0]
        calc (n.choose r0 : ℤ) = 1 * (n.choose r0 : ℤ) := (one_mul _).symm
          _ = ((-1 : ℤ) ^ (n - r0) * (-1 : ℤ) ^ (n - r0)) * (n.choose r0 : ℤ) := by rw [hpow]
          _ = (-1 : ℤ) ^ (n - r0) * ((-1 : ℤ) ^ (n - r0) * (n.choose r0 : ℤ)) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_right hdvd _
    have hnat : q ∣ n.choose r0 := Int.natCast_dvd_natCast.mp hdvd2
    rcases eq_or_lt_of_le hnq with rfl | hltq
    · have : r0 = 0 := by omega
      rw [this, Nat.choose_zero_right] at hnat
      exact hq.not_dvd_one hnat
    · have hfac : n.choose r0 * (Nat.factorial r0 * Nat.factorial (n - r0)) = Nat.factorial n := by
        rw [← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega)
      have hq_fac : q ∣ Nat.factorial n := hfac ▸ dvd_mul_of_dvd_left hnat _
      have hq_le_n : q ≤ n := hq.dvd_factorial.mp hq_fac
      omega
  let term : ℕ → ℚ := fun r => ((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) : ℚ) * bernoulli (n - 1 + r)
  have hother : ∀ r ∈ (Finset.range (n + 1)).erase r0, ¬ q ∣ (term r).den := by
    intro r hr
    have hr_ne : r ≠ r0 := (Finset.mem_erase.mp hr).1
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hr).2)
    by_cases hcase : Odd (n - 1 + r) ∨ ¬ (q - 1) ∣ (n - 1 + r)
    · dsimp only [term]
      rw [show ((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) : ℚ) =
          ((((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ)) : ℤ) : ℚ) by push_cast; rfl]
      exact not_dvd_den_of_mul_int _ _ q ((bernoulli_decomp (n - 1 + r) q (by omega) hq).1 hcase)
    · push Not at hcase
      obtain ⟨heven_r, hdvd_r⟩ := hcase
      obtain ⟨t, ht⟩ := hdvd_r
      have ht_ge1 : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      have ht_ne1 : t ≠ 1 := by
        intro ht1
        rw [ht1, mul_one] at ht
        omega
      have ht_lt3 : t < 3 := by
        by_contra ht3
        have h3 : (q - 1) * 3 ≤ (q - 1) * t := Nat.mul_le_mul_left _ (by omega)
        omega
      have ht2 : t = 2 := by omega
      rw [ht2] at ht
      have hq_eq_n : q = n := by omega
      have hr_eq : r = n - 1 := by omega
      have hch : n.choose r = q := by
        rw [hr_eq, hq_eq_n, Nat.choose_symm (by omega), Nat.choose_one_right]
      obtain ⟨Rr, hBr, hRr_den⟩ := (bernoulli_decomp (n - 1 + r) q (by omega) hq).2
        ⟨Nat.not_odd_iff_even.mp heven_r, ⟨2, ht⟩⟩
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hterm_eq : term r = ((((-1 : ℤ) ^ (n - r) : ℤ) : ℚ)) * ((q : ℚ) * Rr - 1) := by
        dsimp only [term]
        rw [hch, hBr]
        push_cast
        rw [mul_assoc, mul_sub, mul_one_div_cancel hq_ne]
      rw [hterm_eq]
      refine not_dvd_den_of_mul_int ((-1 : ℤ) ^ (n - r)) _ q ?_
      exact not_dvd_den_sub hq (not_dvd_den_of_mul_int q Rr q hRr_den) (by simp [hq.not_dvd_one])
  have hsum_split :
      (∑ r ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - r) * (n.choose r : ℤ) : ℚ) *
        bernoulli (n - 1 + r)) =
      ((c0 : ℚ) * R0 + ∑ r ∈ (Finset.range (n + 1)).erase r0, term r) - (c0 : ℚ) / q := by
    change (∑ r ∈ Finset.range (n + 1), term r) = _
    rw [← Finset.add_sum_erase _ _ hr0_mem]
    have ht0 : term r0 = (c0 : ℚ) * R0 - (c0 : ℚ) / q := by
      dsimp only [term, c0]
      rw [hB0]
      push_cast
      ring
    rw [ht0]
    ring
  rw [hsum_split]
  refine dvd_den_of_sub_div_prime hq ?_ hc0_ndvd rfl
  exact not_dvd_den_add hq (not_dvd_den_of_mul_int c0 R0 q hR0_den)
    (not_dvd_den_sum _ _ hq hother)

end BernoulliDen

section SmallCases

open OMA.S_oeis_a238256

private lemma a_one : a 1 = 1 := by
  unfold a noncomposite
  rw [image_A060308_eq le_rfl]
  have hcard : ((Finset.range 3).filter Nat.Prime).card = 1 := by decide
  rw [hcard]
  simp

private lemma a_two : a 2 = 2 := by
  unfold a noncomposite
  rw [image_A060308_eq (by omega)]
  have hcard : ((Finset.range 5).filter Nat.Prime).card = 2 := by decide
  rw [hcard, if_neg (by omega)]
  have hc2 : Nat.count Nat.Prime 2 = 0 := by decide
  rw [show 2 - 2 = 0 by rfl, ← hc2, Nat.nth_count Nat.prime_two]

private lemma a_three : a 3 = 3 := by
  unfold a noncomposite
  rw [image_A060308_eq (by omega)]
  have hcard : ((Finset.range 7).filter Nat.Prime).card = 3 := by decide
  rw [hcard, if_neg (by omega)]
  have hc3 : Nat.count Nat.Prime 3 = 1 := by decide
  rw [show 3 - 2 = 1 by rfl, ← hc3, Nat.nth_count Nat.prime_three]

private lemma sSup_prime_dvd_2 : sSup {p : ℕ | p.Prime ∧ p ∣ 2} = 2 := by
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ 2} := ⟨2, fun _ h => Nat.le_of_dvd (by omega) h.2⟩
  exact le_antisymm (csSup_le ⟨2, Nat.prime_two, dvd_rfl⟩ fun _ h => Nat.le_of_dvd (by omega) h.2)
    (le_csSup hbdd ⟨Nat.prime_two, dvd_rfl⟩)

private lemma sSup_prime_dvd_6 : sSup {p : ℕ | p.Prime ∧ p ∣ 6} = 3 := by
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ 6} := ⟨6, fun _ h => Nat.le_of_dvd (by omega) h.2⟩
  refine le_antisymm (csSup_le ⟨3, Nat.prime_three, by norm_num⟩ fun p hp => ?_)
    (le_csSup hbdd ⟨Nat.prime_three, by norm_num⟩)
  have hle : p ≤ 6 := Nat.le_of_dvd (by omega) hp.2
  by_contra hgt
  have h1 : ∀ q ∈ Finset.Icc 4 6, ¬ (q.Prime ∧ q ∣ 6) := by decide
  exact h1 p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hp

private lemma sSup_prime_dvd_15 : sSup {p : ℕ | p.Prime ∧ p ∣ 15} = 5 := by
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ 15} := ⟨15, fun _ h => Nat.le_of_dvd (by omega) h.2⟩
  refine le_antisymm (csSup_le ⟨5, by norm_num, by norm_num⟩ fun p hp => ?_)
    (le_csSup hbdd ⟨by norm_num, by norm_num⟩)
  have hle : p ≤ 15 := Nat.le_of_dvd (by omega) hp.2
  by_contra hgt
  have h1 : ∀ q ∈ Finset.Icc 6 15, ¬ (q.Prime ∧ q ∣ 15) := by decide
  exact h1 p (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hp

private lemma sSup_noncomp_dvd_1 : sSup {d : ℕ | d ∣ 1 ∧ (d = 1 ∨ d.Prime)} = 1 := by
  have hbdd : BddAbove {d : ℕ | d ∣ 1 ∧ (d = 1 ∨ d.Prime)} :=
    ⟨1, fun _ h => Nat.le_of_dvd (by omega) h.1⟩
  exact le_antisymm (csSup_le ⟨1, dvd_rfl, Or.inl rfl⟩ fun _ h => Nat.le_of_dvd (by omega) h.1)
    (le_csSup hbdd ⟨dvd_rfl, Or.inl rfl⟩)

private lemma sSup_noncomp_dvd_2 : sSup {d : ℕ | d ∣ 2 ∧ (d = 1 ∨ d.Prime)} = 2 := by
  have hbdd : BddAbove {d : ℕ | d ∣ 2 ∧ (d = 1 ∨ d.Prime)} :=
    ⟨2, fun _ h => Nat.le_of_dvd (by omega) h.1⟩
  exact le_antisymm (csSup_le ⟨2, dvd_rfl, Or.inr Nat.prime_two⟩ fun _ h => Nat.le_of_dvd (by omega) h.1)
    (le_csSup hbdd ⟨dvd_rfl, Or.inr Nat.prime_two⟩)

private lemma sSup_noncomp_dvd_3 : sSup {d : ℕ | d ∣ 3 ∧ (d = 1 ∨ d.Prime)} = 3 := by
  have hbdd : BddAbove {d : ℕ | d ∣ 3 ∧ (d = 1 ∨ d.Prime)} :=
    ⟨3, fun _ h => Nat.le_of_dvd (by omega) h.1⟩
  exact le_antisymm (csSup_le ⟨3, dvd_rfl, Or.inr Nat.prime_three⟩ fun _ h => Nat.le_of_dvd (by omega) h.1)
    (le_csSup hbdd ⟨dvd_rfl, Or.inr Nat.prime_three⟩)

private lemma T10 : T 1 0 = -1 / 2 := by simp [T]; norm_num
private lemma T21 : T 2 1 = 1 / 6 := by simp [T]; norm_num
private lemma T32 : T 3 2 = -1 / 15 := by
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by omega)
  simp [T, hb5]
  norm_num

end SmallCases

private theorem main_proof : type_of% @OMA.S_oeis_a238256.main := by
  open OMA.S_oeis_a238256 in
  intro n hn
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [a_one, show 1 - 1 = 0 by rfl]
    have hA1 : A190339 0 = 2 := by rw [A190339, T10]; norm_num
    have hA2 : A224911 0 = 2 := by rw [A224911, hA1]; exact sSup_prime_dvd_2
    have hA3 : A238691 0 = 1 := by rw [A238691, hA1, hA2]
    rw [hA3, sSup_noncomp_dvd_1]
  rcases eq_or_ne n 2 with rfl | hn2
  · rw [a_two, show 2 - 1 = 1 by rfl]
    have hA1 : A190339 1 = 6 := by rw [A190339, T21]; norm_num
    have hA2 : A224911 1 = 3 := by rw [A224911, hA1]; exact sSup_prime_dvd_6
    have hA3 : A238691 1 = 2 := by rw [A238691, hA1, hA2]
    rw [hA3, sSup_noncomp_dvd_2]
  rcases eq_or_ne n 3 with rfl | hn3
  · rw [a_three, show 3 - 1 = 2 by rfl]
    have hA1 : A190339 2 = 15 := by rw [A190339, T32]; norm_num
    have hA2 : A224911 2 = 5 := by rw [A224911, hA1]; exact sSup_prime_dvd_15
    have hA3 : A238691 2 = 3 := by rw [A238691, hA1, hA2]
    rw [hA3, sSup_noncomp_dvd_3]
  have hn4 : 4 ≤ n := by omega
  obtain ⟨p1, p2, hp1, hp2, hnp2, hp21, hp12n, hno1, hno2⟩ := top_two_primes_of_ge_four hn4
  have ha : a n = p2 := a_eq_second_prime (by omega) hp1 hp2 hp21 (by omega) hno1 hno2
  obtain ⟨hp1_dvd, hp1_sq⟩ := prime_in_range_dvd_A190339 hn4 hp1 (by omega) hp12n
  obtain ⟨hp2_dvd, _⟩ := prime_in_range_dvd_A190339 hn4 hp2 hnp2 (by omega)
  have hden_ne : A190339 (n - 1) ≠ 0 := Rat.den_nz _
  have hA2 : A224911 (n - 1) = p1 := by
    unfold A224911
    have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ A190339 (n - 1)} :=
      ⟨A190339 (n - 1), fun _ h => Nat.le_of_dvd (Nat.pos_of_ne_zero hden_ne) h.2⟩
    refine le_antisymm (csSup_le ⟨p1, hp1, hp1_dvd⟩ fun q hq => ?_) (le_csSup hbdd ⟨hp1, hp1_dvd⟩)
    have hq2n : q ≤ 2 * n := by
      by_contra hgt
      exact not_dvd_A190339_of_gt hn4 hq.1 (by omega) hq.2
    exact hno1 q hq.1 hq2n
  have hA3_mul : p1 * A238691 (n - 1) = A190339 (n - 1) := by
    rw [A238691, hA2]
    exact Nat.mul_div_cancel' hp1_dvd
  have hA3_pos : 0 < A238691 (n - 1) := by
    by_contra h0
    have hz : A238691 (n - 1) = 0 := by omega
    rw [hz, mul_zero] at hA3_mul
    exact hden_ne hA3_mul.symm
  have hp2_A3 : p2 ∣ A238691 (n - 1) := by
    have hcop : Nat.Coprime p2 p1 := (Nat.coprime_primes hp2 hp1).mpr (by omega)
    rw [← hA3_mul] at hp2_dvd
    exact hcop.dvd_of_dvd_mul_left hp2_dvd
  have hRHS : sSup {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} = p2 := by
    have hbdd : BddAbove {d : ℕ | d ∣ A238691 (n - 1) ∧ (d = 1 ∨ d.Prime)} :=
      ⟨A238691 (n - 1), fun _ h => Nat.le_of_dvd hA3_pos h.1⟩
    refine le_antisymm (csSup_le ⟨p2, hp2_A3, Or.inr hp2⟩ fun d hd => ?_)
      (le_csSup hbdd ⟨hp2_A3, Or.inr hp2⟩)
    rcases hd.2 with rfl | hd_pr
    · exact hp2.one_lt.le
    · have hd_A1 : d ∣ A190339 (n - 1) := hd.1.trans ⟨p1, by rw [← hA3_mul, mul_comm]⟩
      have hd_2n : d ≤ 2 * n := by
        by_contra hgt
        exact not_dvd_A190339_of_gt hn4 hd_pr (by omega) hd_A1
      have hd_le_p1 : d ≤ p1 := hno1 d hd_pr hd_2n
      have hd_ne_p1 : d ≠ p1 := by
        intro hd_eq
        have hp1_dvd_A3 : p1 ∣ A238691 (n - 1) := hd_eq ▸ hd.1
        have hpp : p1 * p1 ∣ A190339 (n - 1) := by
          rw [← hA3_mul]
          exact Nat.mul_dvd_mul_left p1 hp1_dvd_A3
        exact hp1_sq hpp
      exact hno2 d hd_pr (by omega)
  rw [ha, hRHS]

end Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a238256.main :=
  Sol.main_proof
