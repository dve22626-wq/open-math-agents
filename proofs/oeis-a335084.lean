import OMAStatements.S_oeis_a335084

/-!
# Isospectral chains of arbitrary length

Source: https://oeis.org/A335084 and Walter A. Kehowski, Power-spectral Numbers,
Conjecture 23, https://vixra.org/pdf/2409.0031v1.pdf#page=30.
Credit: @dve22626-wq

For a prime cutoff c greater than 3n + 1, start with c - 1 prime powers p^e,
each congruent to 1 modulo c. Weight the complementary factor A/p^e by
(p^e - 1)/c. The sum T of these terms is coprime to A. Dirichlet supplies a
new prime q with qT congruent to 1 modulo A. The old terms scaled by q and
the extra term Aq + 1 - qT give a basis of total Aq + 1. Their sizes and
prime-power congruences give the same basis for all the quotients Aq/k.
-/

open OMA.S_oeis_a335084
open scoped BigOperators

private theorem primes_for_chain (c : ℕ) (hc : c.Prime) :
    ∃ P : Finset ℕ, P.card = c - 1 ∧ c ∉ P ∧
      (∀ p ∈ P, Nat.Prime p) ∧ (∀ p < c, Nat.Prime p → p ∈ P) := by
  classical
  let primes := (Finset.range c).image (Nat.nth Nat.Prime)
  have hcIndex : Nat.count Nat.Prime c < c := by
    rw [Nat.count_eq_card_filter_range]
    have hc0 := hc.pos
    have hproper : (Finset.range c).filter Nat.Prime ⊂ Finset.range c := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have hzero : 0 ∈ Finset.range c := Finset.mem_range.mpr hc0
      rw [← heq] at hzero
      exact Nat.not_prime_zero (Finset.mem_filter.mp hzero).2
    simpa using Finset.card_lt_card hproper
  have hcMem : c ∈ primes := Finset.mem_image.mpr
    ⟨_, Finset.mem_range.mpr hcIndex, Nat.nth_count hc⟩
  have hcard : primes.card = c := by
    rw [Finset.card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,
      Finset.card_range]
  refine ⟨primes.erase c, by simpa [hcard] using Finset.card_erase_of_mem hcMem,
    Finset.notMem_erase _ _, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hp).2
    exact Nat.prime_nth_prime i
  · intro p hpc hp
    exact Finset.mem_erase.mpr ⟨hpc.ne, Finset.mem_image.mpr
      ⟨_, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.count_le _) hpc), Nat.nth_count hp⟩⟩

/-- The Chinese remainder theorem makes each prime-power representative unique. -/
private theorem component_unique {N p x y : ℕ} (hN : N ≠ 0)
    (hx : IsComponent N p x) (hy : IsComponent N p y) : x = y := by
  classical
  apply Nat.ModEq.eq_of_lt_of_lt _ hx.1 hy.1
  apply (ZMod.natCast_eq_natCast_iff x y N).mp
  apply (ZMod.equivPi N hN).injective
  funext r
  have hr : (r : ℕ) ^ N.factorization r ∣ N := Nat.ordProj_dvd N r
  have hcast (z : ℕ) :
      ZMod.equivPi N hN (z : ZMod N) r = (z : ZMod ((r : ℕ) ^ N.factorization r)) := by
    simp [ZMod.equivPi]
  rw [hcast, hcast, ZMod.natCast_eq_natCast_iff]
  by_cases h : (r : ℕ) = p
  · change x % ((r : ℕ) ^ N.factorization r) = y % ((r : ℕ) ^ N.factorization r)
    rw [h, hx.2.1, hy.2.1]
  · exact (hx.2.2 _ r.property h).modEq_zero_nat.trans
      (hy.2.2 _ r.property h).modEq_zero_nat.symm

/-- Components below every quotient retain their residues when prime exponents decrease. -/
private theorem component_chain (n M : ℕ) (hM : 0 < M)
    (hcard : 2 ≤ M.primeFactors.card) (b : ℕ → ℕ)
    (hdvd : ∀ k, 1 ≤ k → k ≤ n → k ∣ M)
    (hsupport : ∀ k, 1 ≤ k → k ≤ n → (M / k).primeFactors = M.primeFactors)
    (hsmall : ∀ p ∈ M.primeFactors, n * b p < M)
    (hres : ∀ p ∈ M.primeFactors, b p ≡ 1 [MOD p ^ M.factorization p])
    (hother : ∀ p ∈ M.primeFactors, ∀ r ∈ M.primeFactors, r ≠ p →
      r ^ M.factorization r ∣ b p)
    (hsum : ∑ p ∈ M.primeFactors, b p = M + 1) :
    ∃ N : ℕ → ℕ, ∃ B : Finset ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N 1 = k * N k ∧ IsBasis (N k) B ∧ ∑ v ∈ B, v = k * N k + 1 := by
  classical
  have hinj : Set.InjOn b (M.primeFactors : Set ℕ) := by
    intro p hp r hr hbr
    by_contra hpr
    have hmod := (hres p hp).symm.trans
      (hbr.symm ▸ (hother r hr p hp hpr).modEq_zero_nat)
    have hone : p ^ M.factorization p ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod
    have hpow : 1 < p ^ M.factorization p := by
      exact one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt
        (Finsupp.mem_support_iff.mp (by simpa using hp))
    have hle := Nat.le_of_dvd Nat.one_pos hone
    omega
  refine ⟨(M / ·), M.primeFactors.image b, ?_⟩
  intro k hk hkn
  have hkM : k * (M / k) = M := Nat.mul_div_cancel' (hdvd k hk hkn)
  have hN : 0 < M / k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hkM
    omega
  have he (r : ℕ) : r ^ (M / k).factorization r ∣ r ^ M.factorization r := by
    apply Nat.pow_dvd_pow
    rw [Nat.factorization_div (hdvd k hk hkn)]
    exact Nat.sub_le _ _
  have hb (p : ℕ) (hp : p ∈ (M / k).primeFactors) : IsComponent (M / k) p (b p) := by
    have hpM : p ∈ M.primeFactors := hsupport k hk hkn ▸ hp
    refine ⟨?_, ?_, ?_⟩
    · by_contra! h
      have hcontra : k * (M / k) ≤ n * b p := Nat.mul_le_mul hkn h
      exact (not_le_of_gt (hsmall p hpM)) (hkM ▸ hcontra)
    · have hmod := (hres p hpM).of_dvd (he p)
      have hd : 1 < p ^ (M / k).factorization p :=
        one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt
          (Finsupp.mem_support_iff.mp (by simpa using hp))
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hd] using hmod
    · intro r hr hrp
      exact (he r).trans (hother p hpM r (hsupport k hk hkn ▸ hr) hrp)
  refine ⟨by simpa using hkM.symm, ⟨hN, by rwa [hsupport k hk hkn], ?_⟩, ?_⟩
  · intro v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hsupport k hk hkn ▸ hp, hb p (hsupport k hk hkn ▸ hp)⟩
    · rintro ⟨p, hp, hv⟩
      exact ⟨p, hsupport k hk hkn ▸ hp, component_unique hN.ne' (hb p hp) hv⟩
  · rw [Finset.sum_image (fun x hx y hy => hinj hx hy), hsum, hkM]



private theorem scaled_chain (n : ℕ) (hn : 0 < n) :
    ∃ N : ℕ → ℕ, ∃ B : Finset ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      N 1 = k * N k ∧ IsBasis (N k) B ∧ ∑ b ∈ B, b = k * N k + 1 := by
  classical
  obtain ⟨c, hcSize, hc⟩ := Nat.exists_infinite_primes (3 * n + 2)
  obtain ⟨P, hPcard, hcP, hPprime, hPall⟩ := primes_for_chain c hc
  -- The exponent is a multiple of c - 1 and exceeds all valuations in the divisors k.
  let e := (c - 1) * (c + 1)
  have heSize : c < e := by
    have hcTwo := hc.two_le
    have h : 1 ≤ c - 1 := by omega
    have h' := Nat.mul_le_mul_right (c + 1) h
    omega
  have hePos : 0 < e := by omega
  let A := ∏ p ∈ P, p ^ e
  let R (p : ℕ) := ∏ r ∈ P.erase p, r ^ e
  let a (p : ℕ) := (p ^ e - 1) / c
  let t (p : ℕ) := a p * R p
  let T := ∑ p ∈ P, t p
  let U := ∑ p ∈ P, R p
  have hpPower (p : ℕ) (hp : p ∈ P) : c < p ^ e :=
    heSize.trans (Nat.lt_pow_self (hPprime p hp).one_lt)
  have hApos : 0 < A := Finset.prod_pos fun p hp => pow_pos (hPprime p hp).pos _
  have hRpos (p : ℕ) : 0 < R p :=
    Finset.prod_pos fun r hr => pow_pos (hPprime r (Finset.mem_erase.mp hr).2).pos _
  have hAprod (p : ℕ) (hp : p ∈ P) : p ^ e * R p = A :=
    Finset.mul_prod_erase P (fun r : ℕ => r ^ e) hp
  have hbigA : c < A := by
    have h2 := hPall 2 (by omega) Nat.prime_two
    apply (hpPower 2 h2).trans_le
    exact Nat.le_of_dvd hApos ⟨R 2, (hAprod 2 h2).symm⟩
  have ha (p : ℕ) (hp : p ∈ P) : c * a p + 1 = p ^ e := by
    have hpc : p.Coprime c := by
      apply (Nat.coprime_primes (hPprime p hp) hc).mpr
      exact fun heq => hcP (heq ▸ hp)
    have hfermat := (Nat.ModEq.pow_card_sub_one_eq_one hc hpc).pow (c + 1)
    rw [← pow_mul, one_pow] at hfermat
    have hpow : 1 ≤ p ^ e := hc.pos.trans (hpPower p hp)
    have hdvd : c ∣ p ^ e - 1 := (Nat.modEq_iff_dvd' hpow).mp hfermat.symm
    have hd := Nat.mul_div_cancel' hdvd
    change c * a p = p ^ e - 1 at hd
    rw [hd, Nat.sub_add_cancel hpow]
  have hpieces (p : ℕ) (hp : p ∈ P) : c * t p + R p = A := by
    calc
      c * t p + R p = (c * a p + 1) * R p := by dsimp [t]; ring
      _ = A := by rw [ha p hp, hAprod p hp]
  -- The identity controls both the sum of the old components and the size of the new one.
  have hsumPieces : c * T + U + A = c * A := by
    have hsum : c * T + U = (c - 1) * A := by
      unfold T U
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hpieces]
      simp [hPcard]
    have h : c - 1 + 1 = c := by omega
    rw [hsum]
    calc
      (c - 1) * A + A = (c - 1 + 1) * A := by rw [Nat.add_mul, one_mul]
      _ = c * A := by rw [h]
  have hUle : U ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ hc.pos
    change c * (∑ p ∈ P, R p) ≤ c * A
    rw [Finset.mul_sum]
    calc
      ∑ p ∈ P, c * R p ≤ ∑ _p ∈ P, A := by
        apply Finset.sum_le_sum
        intro p hp
        rw [← hAprod p hp]
        exact Nat.mul_le_mul_right _ (hpPower p hp).le
      _ = (c - 1) * A := by simp [hPcard]
      _ ≤ c * A := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have hTlt : T < A := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    omega
  have hOtherTerm (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (hpr : p ≠ r) :
      p ^ e ∣ t r := by
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hpr, hp⟩)) _
  have hTmod (p : ℕ) (hp : p ∈ P) : T ≡ t p [MOD p ^ e] := by
    have hrest : p ^ e ∣ ∑ r ∈ P.erase p, t r :=
      Finset.dvd_sum fun r hr =>
        hOtherTerm p hp r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1.symm
    unfold T
    rw [← Finset.sum_erase_add _ _ hp]
    simpa using hrest.modEq_zero_nat.add_right (t p)
  have hfacA (r : ℕ) : A.factorization r = if r ∈ P then e else 0 := by
    unfold A
    rw [Nat.factorization_prod_apply (fun p hp => (pow_pos (hPprime p hp).pos e).ne')]
    have hfac (p : ℕ) (hp : p ∈ P) :
        (p ^ e).factorization r = if r = p then e else 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, (hPprime p hp).factorization]
      by_cases h : r = p
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl hfac]
    simp
  have hAP : A.primeFactors = P := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfacA]
    by_cases h : p ∈ P <;> simp [h, hePos.ne']
  have hAT : T.Coprime A := by
    by_contra h
    obtain ⟨p, hp, hpT, hpA⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hpP : p ∈ P := hAP ▸ Nat.mem_primeFactors.mpr ⟨hp, hpA, hApos.ne'⟩
    have hpDvd : p ∣ p ^ e := dvd_pow_self p hePos.ne'
    have hpt : p ∣ t p := Nat.modEq_zero_iff_dvd.mp
      (((hTmod p hpP).of_dvd hpDvd).symm.trans hpT.modEq_zero_nat)
    rcases hp.dvd_mul.mp hpt with hpa | hpR
    · have hpca : p ∣ c * a p := dvd_mul_of_dvd_right hpa _
      have h := Nat.dvd_sub hpDvd hpca
      rw [← ha p hpP, Nat.add_sub_cancel_left] at h
      exact hp.not_dvd_one h
    · have hcop : p.Coprime (R p) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        ((Nat.coprime_primes hp (hPprime r (Finset.mem_erase.mp hr).2)).mpr
          (Finset.mem_erase.mp hr).1.symm).pow_right _
      exact (hp.coprime_iff_not_dvd.mp hcop) hpR
  -- Multiplying by q makes every old component 1 modulo its own prime power.
  let u := ZMod.unitOfCoprime T hAT
  let _ : NeZero A := ⟨hApos.ne'⟩
  obtain ⟨q, hqA, hq, hqMod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (u⁻¹).isUnit A
  have hqT : q * T ≡ 1 [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff (q * T) 1 A).mp
    rw [Nat.cast_mul, hqMod, ← ZMod.coe_unitOfCoprime T hAT, Nat.cast_one]
    change (↑(u⁻¹) : ZMod A) * ↑u = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  let M := q * A
  have hM : 0 < M := Nat.mul_pos hq.pos hApos
  have hqA' : q ∉ P := by
    intro hqP
    have hdvd : q ∣ A :=
      (dvd_pow_self q hePos.ne').trans ⟨R q, (hAprod q hqP).symm⟩
    exact hqA.not_ge (Nat.le_of_dvd hApos hdvd)
  let v := M + 1 - q * T
  let b (p : ℕ) := if p = q then v else q * t p
  have hqTdvd : q ∣ q * T := dvd_mul_right _ _
  have hqMdvd : q ∣ M := dvd_mul_right _ _
  have hAMdvd : A ∣ M := dvd_mul_left _ _
  have hqTle : q * T ≤ M + 1 :=
    (Nat.mul_le_mul_left q hTlt.le).trans (Nat.le_succ M)
  have hvEq : v + q * T = M + 1 := Nat.sub_add_cancel hqTle
  have hvMod : v ≡ 1 [MOD q] := by
    unfold v
    simpa using Nat.ModEq.sub hqTle (Nat.zero_le 1)
      (by simpa using hqMdvd.modEq_zero_nat.add_right 1) hqTdvd.modEq_zero_nat
  have hvDvd : A ∣ v := by
    apply Nat.modEq_zero_iff_dvd.mp
    unfold v
    simpa using Nat.ModEq.sub hqTle (le_refl 1)
      (by simpa using hAMdvd.modEq_zero_nat.add_right 1) hqT
  have hfacM (r : ℕ) : M.factorization r = (if r ∈ P then e else 0) +
      (if r = q then 1 else 0) := by
    unfold M
    rw [Nat.factorization_mul hq.ne_zero hApos.ne', Finsupp.add_apply,
      hfacA, hq.factorization, add_comm]
    by_cases h : r = q <;> simp [h]
  have hMP : M.primeFactors = insert q P := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfacM]
    by_cases h : p = q <;> by_cases hp : p ∈ P <;> simp [h, hp, hePos.ne']
  have hPfac (p : ℕ) (hp : p ∈ P) : M.factorization p = e := by
    have hpq : p ≠ q := fun h => hqA' (h ▸ hp)
    simp [hfacM, hp, hpq]
  have hqfac : M.factorization q = 1 := by simp [hfacM, hqA']
  have hKfac (k r : ℕ) (hk : k ≤ n) (hr : r.Prime) : k.factorization r ≤ n :=
    Nat.factorization_le_of_le_pow (hk.trans (Nat.lt_pow_self hr.one_lt).le)
  have hKP (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : k.primeFactors ⊆ P := by
    intro p hp
    obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
    have hpkn := (Nat.le_of_dvd hk hpk).trans hkn
    exact hPall p (by omega) hpp
  have hKd (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ M := by
    apply (Nat.factorization_le_iff_dvd (by omega : k ≠ 0) hM.ne').mp
    intro p
    change k.factorization p ≤ M.factorization p
    by_cases hp : p ∈ k.primeFactors
    · have hpP := hKP k hk hkn hp
      rw [hPfac p hpP]
      exact (hKfac k p hkn (hPprime p hpP)).trans (by omega)
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  -- Dividing by k lowers exponents while keeping all of the prime factors.
  have hKS (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
      (M / k).primeFactors = M.primeFactors := by
    ext p
    rw [← Nat.support_factorization, ← Nat.support_factorization,
      Finsupp.mem_support_iff, Finsupp.mem_support_iff, Nat.factorization_div (hKd k hk hkn)]
    change M.factorization p - k.factorization p ≠ 0 ↔ M.factorization p ≠ 0
    by_cases hp : p ∈ P
    · rw [hPfac p hp]
      have hpad := hKfac k p hkn (hPprime p hp)
      omega
    · by_cases hpq : p = q
      · subst p
        rw [hqfac, Nat.factorization_eq_zero_of_lt (by omega : k < q)]
      · simp [hfacM, hp, hpq]
  have hcM : c ≤ M := hbigA.le.trans (Nat.le_of_dvd hM hAMdvd)
  have hSmallV : n * v < M := by
    have hEq : c * v = M + q * U + c := by
      have h₁ := congrArg (c * ·) hvEq
      have h₂ := congrArg (q * ·) hsumPieces
      dsimp [M] at *
      nlinarith only [h₁, h₂]
    have hU := Nat.mul_le_mul_left q hUle
    have hbound : c * v ≤ 3 * M := by
      rw [hEq]
      change q * U ≤ M at hU
      omega
    by_contra! h
    have hNV : 0 < v := by
      by_contra! hv
      have hVz : v = 0 := by omega
      rw [hVz, Nat.mul_zero] at h
      exact (Nat.not_le_of_lt hM) h
    have hlt : 3 * (n * v) < c * v := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hNV
    exact (not_lt_of_ge hbound) ((Nat.mul_le_mul_left 3 h).trans_lt hlt)
  have hSmallP (p : ℕ) (hp : p ∈ P) : n * (q * t p) < M := by
    have hBound : c * (q * t p) < M := by
      have h := Nat.mul_lt_mul_of_pos_left
        (show c * t p < A by have := hpieces p hp; have := hRpos p; omega) hq.pos
      simpa [M, mul_left_comm] using h
    exact (Nat.mul_le_mul_right _ (by omega : n ≤ c)).trans_lt hBound
  refine component_chain n M hM ?_ b hKd hKS ?_ ?_ ?_ ?_
  · rw [hMP, Finset.card_insert_of_notMem hqA', hPcard]
    omega
  · intro p hp
    rcases Finset.mem_insert.mp (hMP ▸ hp) with rfl | hpP
    · simpa [b] using hSmallV
    · have hpq : p ≠ q := fun h => hqA' (h ▸ hpP)
      simpa [b, hpq] using hSmallP p hpP
  · intro p hp
    rcases Finset.mem_insert.mp (hMP ▸ hp) with rfl | hpP
    · simpa [b, hqfac] using hvMod
    · have hpq : p ≠ q := fun h => hqA' (h ▸ hpP)
      simp only [b, if_neg hpq, hPfac p hpP]
      have hdiv : p ^ e ∣ A := ⟨R p, (hAprod p hpP).symm⟩
      exact ((hTmod p hpP).mul_left q).symm.trans (hqT.of_dvd hdiv)
  · intro p hp r hr hne
    rcases Finset.mem_insert.mp (hMP ▸ hp) with rfl | hpP
    · have hrP := (Finset.mem_insert.mp (hMP ▸ hr)).resolve_left hne
      simp only [b, if_pos rfl, hPfac r hrP]
      exact (show r ^ e ∣ A from ⟨R r, (hAprod r hrP).symm⟩).trans hvDvd
    · have hpq : p ≠ q := fun h => hqA' (h ▸ hpP)
      simp only [b, if_neg hpq]
      rcases Finset.mem_insert.mp (hMP ▸ hr) with rfl | hrP
      · rw [hqfac, pow_one]
        exact dvd_mul_right _ _
      · rw [hPfac r hrP]
        exact dvd_mul_of_dvd_right (hOtherTerm r hrP p hpP hne) q
  · rw [hMP, Finset.sum_insert hqA']
    have hB (p : ℕ) (hp : p ∈ P) : b p = q * t p := by
      have hpq : p ≠ q := fun h => hqA' (h ▸ hp)
      simp [b, hpq]
    rw [Finset.sum_congr rfl hB, ← Finset.mul_sum]
    simpa [b, T] using hvEq

theorem OMA.solution : type_of% @OMA.S_oeis_a335084.main :=
  scaled_chain
