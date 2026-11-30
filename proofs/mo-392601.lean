import OMAStatements.S_mo_392601
import Mathlib

/-!
# Proof of MathOverflow #392601 (Generalized Skorokhod Representation Theorem)

We prove `OMA.S_mo_392601.main` in two self-contained stages:

1. **Skorokhod's Representation Theorem on `ℝ^q` (`Fin q → ℝ`)**:
   - Pick a single real shift `s : ℝ` whose rational translates avoid all coordinates with positive
     `ν`-hyperplane mass. This gives a nested dyadic box grid `dyadicBox s k m` with
     `ν (frontier (dyadicBox s k m)) = 0` and diameter `≤ 2⁻ᵏ`.
   - Encode `x : Fin q → ℝ` into `ℝ` via a Cantor-like base-`(2^q + 1)` expansion `encodePhi x`,
     with explicit measurable left-inverse `decodePsi : ℝ → Fin q → ℝ` (`decodePsi (encodePhi x) = x`).
   - Every cut point `cutPoint q k M` has preimage under `encodePhi` equal to a finite disjoint union
     of `ν`-continuity dyadic boxes, so the pushforward CDFs `cdf ((μ n).map encodePhi)` converge
     pointwise to `cdf (ν.map encodePhi)` at every cut point.
   - Pulling back the 1D quantile functions on `unitInterval` along `decodePsi` yields measurable
     `Z : ℕ → unitInterval → Fin q → ℝ` and `Y : unitInterval → Fin q → ℝ` with laws `μ n`, `ν`
     and `Z n u → Y u` for `volume`-a.e. `u`.

2. **Disintegration and Kernel Representation**:
   - Apply Skorokhod's theorem on `ℝ^q` to the pushforward laws `(μ n).map f → ν`.
   - Disintegrate each `μ n` along `f` via `ProbabilityTheory.condDistrib id f (μ n)`, and
     represent the resulting Markov kernel on `unitInterval` via
     `ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`.
   - On `Ω := unitInterval × unitInterval` with `P := volume.prod volume`, the random variables
     `X' n (u, v) := g n (Z n u) v` and `Y' (u, v) := Y₀ u` have laws `μ n` and `ν`, satisfy
     `f (X' n ω) = Z n ω.1` `P`-a.e. for every `n`, and hence `f (X' n ω) → Y' ω` `P`-a.e.
-/

namespace MO392601

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory Topology unitInterval

/-! ### Section 1: Shifted dyadic grid with null `ν`-frontiers -/

private lemma countable_pos_hyperplane {q : ℕ} (ν : Measure (Fin q → ℝ))
    [IsProbabilityMeasure ν] (j : Fin q) :
    { r : ℝ | ν { x : Fin q → ℝ | x j = r } ≠ 0 }.Countable := by
  have hsub : { r : ℝ | ν { x : Fin q → ℝ | x j = r } ≠ 0 } ⊆
      ⋃ n : ℕ, { r : ℝ | (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞) ≤ ν { x : Fin q → ℝ | x j = r } } := by
    intro r hr
    simp only [mem_ofPred_eq] at hr
    have hlt_top : ν { x : Fin q → ℝ | x j = r } ≠ ⊤ := measure_ne_top ν _
    have hrpos : 0 < (ν { x : Fin q → ℝ | x j = r }).toReal :=
      ENNReal.toReal_pos hr hlt_top
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
    refine mem_iUnion.mpr ⟨n, ?_⟩
    simp only [mem_ofPred_eq]
    rw [← ENNReal.ofReal_toReal hlt_top]
    calc
      (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)
          = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
              ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (ν { x : Fin q → ℝ | x j = r }).toReal :=
            ENNReal.ofReal_le_ofReal hn.le
  refine (countable_iUnion fun n => ?_).mono hsub
  refine Set.Finite.countable ?_
  by_contra hinf
  have hinf' : Set.Infinite { r : ℝ | (1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞) ≤
      ν { x : Fin q → ℝ | x j = r } } := hinf
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq (n + 2)
  have hdisj : Set.PairwiseDisjoint (F : Set ℝ) (fun r => { x : Fin q → ℝ | x j = r }) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hmeas : ∀ r ∈ F, MeasurableSet { x : Fin q → ℝ | x j = r } := fun r _ =>
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hsum : ∑ r ∈ F, ν { x : Fin q → ℝ | x j = r } =
      ν (⋃ r ∈ F, { x : Fin q → ℝ | x j = r }) :=
    (measure_biUnion_finset hdisj hmeas).symm
  have hle1 : ∑ r ∈ F, ν { x : Fin q → ℝ | x j = r } ≤ 1 := by
    rw [hsum]
    calc
      ν (⋃ r ∈ F, { x : Fin q → ℝ | x j = r }) ≤ ν univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hge : (n + 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) ≤
      ∑ r ∈ F, ν { x : Fin q → ℝ | x j = r } := by
    calc
      (n + 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞))
          = ∑ _r ∈ F, ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) := by
            rw [Finset.sum_const, hFcard, nsmul_eq_mul]; norm_cast
      _ ≤ ∑ r ∈ F, ν { x : Fin q → ℝ | x j = r } :=
            Finset.sum_le_sum fun r hr => hFsub hr
  have hcontra : (n + 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) ≤ 1 := hge.trans hle1
  have hlt : (1 : ℝ≥0∞) < (n + 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / (n + 1 : ℝ≥0∞)) := by
    rw [mul_one_div, ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    norm_cast
    omega
  exact not_lt_of_ge hcontra hlt

private lemma exists_shift_null_hyperplanes {q : ℕ} (ν : Measure (Fin q → ℝ))
    [IsProbabilityMeasure ν] :
    ∃ s : ℝ, ∀ (j : Fin q) (r : ℚ), ν { x : Fin q → ℝ | x j = s + (r : ℝ) } = 0 := by
  let B : Set ℝ := ⋃ j : Fin q, { t : ℝ | ν { x : Fin q → ℝ | x j = t } ≠ 0 }
  have hB : B.Countable := countable_iUnion fun j => countable_pos_hyperplane ν j
  let D : Set ℝ := ⋃ t ∈ B, ⋃ r : ℚ, { t - (r : ℝ) }
  have hD : D.Countable :=
    hB.biUnion fun t _ => countable_iUnion fun r => countable_singleton _
  have hex : ∃ s : ℝ, s ∉ D := by
    by_contra hall
    push Not at hall
    have huniv : (univ : Set ℝ).Countable := hD.mono fun x _ => hall x
    exact not_countable (α := ℝ) (countable_univ_iff.mp huniv)
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, fun j r => ?_⟩
  by_contra hne
  apply hs
  refine mem_iUnion₂.mpr ⟨s + (r : ℝ), mem_iUnion.mpr ⟨j, hne⟩, ?_⟩
  refine mem_iUnion.mpr ⟨r, ?_⟩
  simp

private def dyadicBox {q : ℕ} (s : ℝ) (k : ℕ) (m : Fin q → ℤ) : Set (Fin q → ℝ) :=
  Set.univ.pi fun j =>
    Set.Ico (s + (m j : ℝ) / (2 : ℝ) ^ k) (s + ((m j : ℝ) + 1) / (2 : ℝ) ^ k)

private lemma measurableSet_dyadicBox {q : ℕ} (s : ℝ) (k : ℕ) (m : Fin q → ℤ) :
    MeasurableSet (dyadicBox s k m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma mem_dyadicBox_iff {q : ℕ} (s : ℝ) (k : ℕ) (m : Fin q → ℤ) (x : Fin q → ℝ) :
    x ∈ dyadicBox s k m ↔ ∀ j : Fin q, ⌊(x j - s) * (2 : ℝ) ^ k⌋ = m j := by
  simp only [dyadicBox, mem_univ_pi, mem_Ico, Int.floor_eq_iff]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine forall_congr' fun j => ?_
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (m j : ℝ) / (2 : ℝ) ^ k ≤ x j - s := by linarith
      exact (div_le_iff₀ h2pos).mp this
    · have : x j - s < ((m j : ℝ) + 1) / (2 : ℝ) ^ k := by linarith
      exact (lt_div_iff₀ h2pos).mp this
  · rintro ⟨h1, h2⟩
    constructor
    · have : (m j : ℝ) / (2 : ℝ) ^ k ≤ x j - s := (div_le_iff₀ h2pos).mpr h1
      linarith
    · have : x j - s < ((m j : ℝ) + 1) / (2 : ℝ) ^ k := (lt_div_iff₀ h2pos).mpr h2
      linarith

private lemma dyadicBox_null_frontier {q : ℕ} (ν : Measure (Fin q → ℝ))
    (s : ℝ) (hs : ∀ (j : Fin q) (r : ℚ), ν { x : Fin q → ℝ | x j = s + (r : ℝ) } = 0)
    (k : ℕ) (m : Fin q → ℤ) :
    ν (frontier (dyadicBox s k m)) = 0 := by
  let a : Fin q → ℝ := fun j => s + (m j : ℝ) / (2 : ℝ) ^ k
  let b : Fin q → ℝ := fun j => s + ((m j : ℝ) + 1) / (2 : ℝ) ^ k
  have hcl : closure (dyadicBox s k m) ⊆ Set.univ.pi fun j => Set.Icc (a j) (b j) := by
    refine closure_minimal ?_ (isClosed_set_pi fun _ _ => isClosed_Icc)
    intro x hx j _
    exact Ico_subset_Icc_self (hx j (mem_univ j))
  have hint : (Set.univ.pi fun j => Set.Ioo (a j) (b j)) ⊆ interior (dyadicBox s k m) := by
    refine interior_maximal ?_ (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    intro x hx j _
    exact Ioo_subset_Ico_self (hx j (mem_univ j))
  have hfr : frontier (dyadicBox s k m) ⊆
      ⋃ j : Fin q, ({ x : Fin q → ℝ | x j = a j } ∪ { x : Fin q → ℝ | x j = b j }) := by
    intro x ⟨hxcl, hxint⟩
    have hxcc : ∀ j, a j ≤ x j ∧ x j ≤ b j := fun j => hcl hxcl j (mem_univ j)
    have hnotoo : ¬ ∀ j, a j < x j ∧ x j < b j := fun hoo =>
      hxint (hint fun j _ => hoo j)
    push Not at hnotoo
    obtain ⟨j, hj⟩ := hnotoo
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rcases (hxcc j).1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr ((hxcc j).2.antisymm (hj h1))
  refine measure_mono_null hfr (measure_iUnion_null fun j => measure_union_null ?_ ?_)
  · have ha : a j = s + (((m j : ℚ) / (2 : ℚ) ^ k : ℚ) : ℝ) := by push_cast; rfl
    rw [show { x : Fin q → ℝ | x j = a j } =
      { x : Fin q → ℝ | x j = s + (((m j : ℚ) / (2 : ℚ) ^ k : ℚ) : ℝ) } by simp only [ha]]
    exact hs j ((m j : ℚ) / (2 : ℚ) ^ k)
  · have hb : b j = s + ((((m j : ℚ) + 1) / (2 : ℚ) ^ k : ℚ) : ℝ) := by push_cast; rfl
    rw [show { x : Fin q → ℝ | x j = b j } =
      { x : Fin q → ℝ | x j = s + ((((m j : ℚ) + 1) / (2 : ℚ) ^ k : ℚ) : ℝ) } by simp only [hb]]
    exact hs j (((m j : ℚ) + 1) / (2 : ℚ) ^ k)

private lemma dist_le_of_mem_dyadicBox {q : ℕ} (s : ℝ) (k : ℕ) (m : Fin q → ℤ)
    {x y : Fin q → ℝ} (hx : x ∈ dyadicBox s k m) (hy : y ∈ dyadicBox s k m) :
    dist x y ≤ (2 : ℝ)⁻¹ ^ k := by
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hxj := hx j (mem_univ j)
  have hyj := hy j (mem_univ j)
  simp only [mem_Ico] at hxj hyj
  rw [Real.dist_eq, abs_le, inv_pow]
  have hdiff : ((m j : ℝ) + 1) / (2 : ℝ) ^ k - (m j : ℝ) / (2 : ℝ) ^ k =
      ((2 : ℝ) ^ k)⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  constructor <;> linarith

/-! ### Section 2: Base-`(2^q + 1)` encoding `encodePhi` and explicit left-inverse `decodePsi` -/

private def radix (q : ℕ) : ℕ := 2 ^ q + 1

private lemma binary_floor_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∀ k : ℕ, ⌊y * (2 : ℝ) ^ k⌋ =
      ∑ i : Fin k, ((⌊y * (2 : ℝ) ^ (i.1 + 1)⌋.toNat % 2 : ℕ) : ℤ) *
        (2 : ℤ) ^ (k - 1 - i.1)
  | 0 => by
    simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty]
    exact Int.floor_eq_zero_iff.mpr ⟨hy0, hy1⟩
  | k + 1 => by
    have ih := binary_floor_eq hy0 hy1 k
    set mk := ⌊y * (2 : ℝ) ^ k⌋ with hmk
    set mk1 := ⌊y * (2 : ℝ) ^ (k + 1)⌋ with hmk1
    have hmk_nonneg : 0 ≤ mk := Int.floor_nonneg.mpr (by positivity)
    have hmk1_nonneg : 0 ≤ mk1 := Int.floor_nonneg.mpr (by positivity)
    have hlo : (2 * mk : ℤ) ≤ mk1 := by
      rw [hmk1, Int.le_floor]
      have : (mk : ℝ) ≤ y * (2 : ℝ) ^ k := Int.floor_le _
      push_cast
      rw [pow_succ]
      linarith
    have hhi : mk1 < 2 * mk + 2 := by
      have h1 : y * (2 : ℝ) ^ k < (mk : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : y * (2 : ℝ) ^ (k + 1) < ((2 * mk + 2 : ℤ) : ℝ) := by
        push_cast; rw [pow_succ]; linarith
      exact Int.floor_lt.mpr h2
    have hstep : mk1 = 2 * mk + (mk1.toNat % 2 : ℕ) := by
      have hto : (mk1.toNat : ℤ) = mk1 := Int.toNat_of_nonneg hmk1_nonneg
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel_right, Nat.sub_self, pow_zero, mul_one,
      Fin.val_castSucc]
    have hsum :
        ∑ i : Fin k, ((⌊y * (2 : ℝ) ^ (i.1 + 1)⌋.toNat % 2 : ℕ) : ℤ) * (2 : ℤ) ^ (k - i.1) =
        2 * ∑ i : Fin k, ((⌊y * (2 : ℝ) ^ (i.1 + 1)⌋.toNat % 2 : ℕ) : ℤ) *
          (2 : ℤ) ^ (k - 1 - i.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : k - i.1 = (k - 1 - i.1) + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [hsum, ← ih, ← hstep]

private lemma tsum_binary_eq_self {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' i : ℕ, ((⌊y * (2 : ℝ) ^ (i + 1)⌋.toNat % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) = y := by
  have hpart : ∀ k : ℕ,
      (∑ i ∈ Finset.range k, ((⌊y * (2 : ℝ) ^ (i + 1)⌋.toNat % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) =
      (⌊y * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k := by
    intro k
    have hbf := binary_floor_eq hy0 hy1 k
    have hbfR : (⌊y * (2 : ℝ) ^ k⌋ : ℝ) =
        ∑ i : Fin k, ((⌊y * (2 : ℝ) ^ (i.1 + 1)⌋.toNat % 2 : ℕ) : ℝ) *
          (2 : ℝ) ^ (k - 1 - i.1) := by
      rw [hbf]
      push_cast
      rfl
    rw [hbfR, Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (i.1 + 1) * (2 : ℝ) ^ (k - 1 - i.1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h2, mul_div_mul_right _ _ (by positivity)]
  have htend : Tendsto (fun k => ∑ i ∈ Finset.range k,
      ((⌊y * (2 : ℝ) ^ (i + 1)⌋.toNat % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) atTop (𝓝 y) := by
    simp_rw [hpart]
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨K, fun k hk => ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1 : (⌊y * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k ≤ y :=
      (div_le_iff₀ h2pos).mpr (Int.floor_le _)
    have h2 : y - (⌊y * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k < (2 : ℝ)⁻¹ ^ k := by
      rw [inv_pow]
      have hlt := Int.lt_floor_add_one (y * (2 : ℝ) ^ k)
      have hdiv := (lt_div_iff₀ h2pos).mpr hlt
      rw [add_div, one_div] at hdiv
      linarith
    rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    calc
      y - (⌊y * (2 : ℝ) ^ k⌋ : ℝ) / (2 : ℝ) ^ k < (2 : ℝ)⁻¹ ^ k := h2
      _ ≤ (2 : ℝ)⁻¹ ^ K := pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ < ε := hK
  have hsum : Summable (fun i : ℕ =>
      ((⌊y * (2 : ℝ) ^ (i + 1)⌋.toNat % 2 : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (summable_geometric_two.comp_injective Nat.succ_injective)
    have hle : ((⌊y * (2 : ℝ) ^ (i + 1)⌋.toNat % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    simpa [Function.comp_def, inv_pow, one_div] using
      div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i + 1))
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend

private lemma binary_sum_lt_pow (k : ℕ) (b : Fin k → Fin 2) :
    0 ≤ (∑ i : Fin k, ((b i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1)) ∧
    (∑ i : Fin k, ((b i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1)) < (2 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.add_sub_cancel_right, Nat.sub_self, pow_zero, mul_one,
      Fin.val_castSucc]
    have hsum :
        ∑ i : Fin k, ((b (Fin.castSucc i) : ℕ) : ℤ) * (2 : ℤ) ^ (k - i.1) =
        2 * ∑ i : Fin k, ((b (Fin.castSucc i) : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : k - i.1 = (k - 1 - i.1) + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [hsum]
    obtain ⟨h0, h1⟩ := ih (b ∘ Fin.castSucc)
    simp only [Function.comp_apply] at h0 h1
    have hlast : (0 : ℤ) ≤ ((b (Fin.last k) : ℕ) : ℤ) ∧ ((b (Fin.last k) : ℕ) : ℤ) ≤ 1 := by
      exact ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (b (Fin.last k)).2⟩
    rw [pow_succ']
    omega

private lemma binary_sum_injective (k : ℕ) {b₁ b₂ : Fin k → Fin 2}
    (h : ∑ i : Fin k, ((b₁ i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) =
         ∑ i : Fin k, ((b₂ i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1)) :
    b₁ = b₂ := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_last, Nat.add_sub_cancel_right, Nat.sub_self, pow_zero, mul_one,
      Fin.val_castSucc] at h
    have hrew : ∀ (b : Fin (k + 1) → Fin 2),
        ∑ i : Fin k, ((b (Fin.castSucc i) : ℕ) : ℤ) * (2 : ℤ) ^ (k - i.1) =
        2 * ∑ i : Fin k, ((b (Fin.castSucc i) : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) := fun b => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : k - i.1 = (k - 1 - i.1) + 1 := by omega
      rw [hi, pow_succ]
      ring
    rw [hrew b₁, hrew b₂] at h
    have hb₁ : (0 : ℤ) ≤ ((b₁ (Fin.last k) : ℕ) : ℤ) ∧ ((b₁ (Fin.last k) : ℕ) : ℤ) ≤ 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (b₁ (Fin.last k)).2⟩
    have hb₂ : (0 : ℤ) ≤ ((b₂ (Fin.last k) : ℕ) : ℤ) ∧ ((b₂ (Fin.last k) : ℕ) : ℤ) ≤ 1 :=
      ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ (b₂ (Fin.last k)).2⟩
    have hlast_eq : b₁ (Fin.last k) = b₂ (Fin.last k) := by
      ext
      omega
    have hsum_eq :
        ∑ i : Fin k, (((b₁ ∘ Fin.castSucc) i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) =
        ∑ i : Fin k, (((b₂ ∘ Fin.castSucc) i : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) := by
      simp only [Function.comp_apply]
      omega
    have hrest_eq : b₁ ∘ Fin.castSucc = b₂ ∘ Fin.castSucc := ih hsum_eq
    funext i
    refine Fin.lastCases hlast_eq (fun j => ?_) i
    exact congr_fun hrest_eq j

private noncomputable def bitAt {q : ℕ} (s : ℝ) (x : Fin q → ℝ) (i : ℕ) : Fin q → Fin 2 :=
  fun j => ⟨⌊Int.fract (x j - s) * (2 : ℝ) ^ (i + 1)⌋.toNat % 2, Nat.mod_lt _ (by norm_num)⟩

private noncomputable def digitAt {q : ℕ} (s : ℝ) (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q))
    (x : Fin q → ℝ) (i : ℕ) : Fin (2 ^ q) :=
  e₁ (bitAt s x i)

private noncomputable def headNat {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ) (x : Fin q → ℝ) : ℕ :=
  e₀ (fun j => ⌊x j - s⌋)

private def codeNat (q : ℕ) : (k : ℕ) → ℕ → (Fin k → Fin (2 ^ q)) → ℕ
  | 0, n, _ => n
  | k + 1, n, d => codeNat q k n (d ∘ Fin.castSucc) * radix q + (d (Fin.last k) : ℕ)

private lemma codeNat_ge_mul_pow (q : ℕ) :
    ∀ (k : ℕ) (n : ℕ) (d : Fin k → Fin (2 ^ q)), n * (radix q) ^ k ≤ codeNat q k n d
  | 0, n, _ => by simp [codeNat]
  | k + 1, n, d => by
    simp only [codeNat, pow_succ]
    have ih := codeNat_ge_mul_pow q k n (d ∘ Fin.castSucc)
    calc
      n * ((radix q) ^ k * radix q) = (n * (radix q) ^ k) * radix q := by ring
      _ ≤ codeNat q k n (d ∘ Fin.castSucc) * radix q := Nat.mul_le_mul_right _ ih
      _ ≤ codeNat q k n (d ∘ Fin.castSucc) * radix q + (d (Fin.last k) : ℕ) := Nat.le_add_right _ _

private lemma codeNat_injective (q : ℕ) :
    ∀ (k : ℕ) {n₁ n₂ : ℕ} {d₁ d₂ : Fin k → Fin (2 ^ q)},
      codeNat q k n₁ d₁ = codeNat q k n₂ d₂ → n₁ = n₂ ∧ d₁ = d₂
  | 0, n₁, n₂, d₁, d₂, h => ⟨h, Subsingleton.elim _ _⟩
  | k + 1, n₁, n₂, d₁, d₂, h => by
    simp only [codeNat] at h
    have hlt₁ : (d₁ (Fin.last k) : ℕ) < radix q := Nat.lt_succ_of_lt (d₁ (Fin.last k)).2
    have hlt₂ : (d₂ (Fin.last k) : ℕ) < radix q := Nat.lt_succ_of_lt (d₂ (Fin.last k)).2
    have hmod : (d₁ (Fin.last k) : ℕ) = (d₂ (Fin.last k) : ℕ) := by
      have h1 := congrArg (· % radix q) h
      rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at h1
    have hdiv : codeNat q k n₁ (d₁ ∘ Fin.castSucc) = codeNat q k n₂ (d₂ ∘ Fin.castSucc) := by
      rw [hmod] at h
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_right_cancel h)
    obtain ⟨hn, hd⟩ := codeNat_injective q k hdiv
    refine ⟨hn, ?_⟩
    funext i
    refine Fin.lastCases (Fin.ext hmod) (fun j => congr_fun hd j) i

private lemma codeNat_div_pow_eq (q : ℕ) :
    ∀ (k : ℕ) (n : ℕ) (d : Fin k → Fin (2 ^ q)),
      (codeNat q k n d : ℝ) / (radix q : ℝ) ^ k =
        (n : ℝ) + ∑ i : Fin k, ((d i : ℕ) : ℝ) / (radix q : ℝ) ^ (i.1 + 1)
  | 0, n, _ => by simp [codeNat]
  | k + 1, n, d => by
    simp only [codeNat, Nat.cast_add, Nat.cast_mul]
    have hRpos : (0 : ℝ) < (radix q : ℝ) := by unfold radix; positivity
    rw [add_div, pow_succ, mul_div_mul_right _ _ hRpos.ne', codeNat_div_pow_eq q k n (d ∘ Fin.castSucc),
      Fin.sum_univ_castSucc, add_assoc]
    rfl

private def mOfPref {q : ℕ} (e₀ : (Fin q → ℤ) ≃ ℕ) (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q))
    (k : ℕ) (n : ℕ) (d : Fin k → Fin (2 ^ q)) : Fin q → ℤ :=
  fun j => (e₀.symm n j) * (2 : ℤ) ^ k +
    ∑ i : Fin k, ((e₁.symm (d i) j : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1)

private def boxOfPref {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q))
    (k : ℕ) (n : ℕ) (d : Fin k → Fin (2 ^ q)) : Set (Fin q → ℝ) :=
  dyadicBox s k (mOfPref e₀ e₁ k n d)

private lemma mem_boxOfPref_iff {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q))
    (k : ℕ) (n : ℕ) (d : Fin k → Fin (2 ^ q)) (x : Fin q → ℝ) :
    x ∈ boxOfPref s e₀ e₁ k n d ↔
      headNat s e₀ x = n ∧ (fun i : Fin k => digitAt s e₁ x i.1) = d := by
  rw [boxOfPref, mem_dyadicBox_iff]
  have hdecomp : ∀ j : Fin q,
      ⌊(x j - s) * (2 : ℝ) ^ k⌋ =
        ⌊x j - s⌋ * (2 : ℤ) ^ k +
          ∑ i : Fin k, ((bitAt s x i.1 j : ℕ) : ℤ) * (2 : ℤ) ^ (k - 1 - i.1) := by
    intro j
    have hsplit : (x j - s) * (2 : ℝ) ^ k =
        ((⌊x j - s⌋ * (2 : ℤ) ^ k : ℤ) : ℝ) + Int.fract (x j - s) * (2 : ℝ) ^ k := by
      push_cast
      rw [← add_mul, Int.floor_add_fract]
    rw [hsplit, Int.floor_intCast_add]
    congr 1
    exact binary_floor_eq (Int.fract_nonneg _) (Int.fract_lt_one _) k
  constructor
  · intro h
    have ha : (fun j => ⌊x j - s⌋) = e₀.symm n := by
      funext j
      have hj := h j
      rw [hdecomp j, mOfPref] at hj
      have hb₁ := binary_sum_lt_pow k (fun i => bitAt s x i.1 j)
      have hb₂ := binary_sum_lt_pow k (fun i => e₁.symm (d i) j)
      have h2pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      nlinarith
    have hb : ∀ i : Fin k, bitAt s x i.1 = e₁.symm (d i) := by
      have hcoord : ∀ j : Fin q,
          (fun i : Fin k => bitAt s x i.1 j) = (fun i : Fin k => e₁.symm (d i) j) := by
        intro j
        have hj := h j
        rw [hdecomp j, mOfPref, congr_fun ha j] at hj
        exact binary_sum_injective k (add_left_cancel hj)
      intro i
      funext j
      exact congr_fun (hcoord j) i
    refine ⟨?_, ?_⟩
    · simp only [headNat, ha, Equiv.apply_symm_apply]
    · funext i
      simp only [digitAt, hb i, Equiv.apply_symm_apply]
  · rintro ⟨hn, hd⟩ j
    rw [hdecomp j, mOfPref]
    have ha : (fun j => ⌊x j - s⌋) = e₀.symm n := by
      rw [← hn, headNat, Equiv.symm_apply_apply]
    rw [congr_fun ha j]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : bitAt s x i.1 = e₁.symm (d i) := by
      have := congr_fun hd i
      simp only [digitAt] at this
      rw [← this, Equiv.symm_apply_apply]
    rw [hi]

private lemma summable_digit_series {q : ℕ} (d : ℕ → Fin (2 ^ q)) :
    Summable (fun i : ℕ => ((d i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1)) := by
  have hRgt : (1 : ℝ) < (radix q : ℝ) := by
    unfold radix
    have h1 : (1 : ℕ) ≤ 2 ^ q := Nat.one_le_pow q 2 (by norm_num)
    exact_mod_cast Nat.lt_succ_of_le h1
  have hinv : (radix q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRgt
  have hgeom : Summable (fun i : ℕ => ((radix q : ℝ)⁻¹) ^ i) :=
    summable_geometric_of_lt_one (by positivity) hinv
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
  have hd : ((d i : ℕ) : ℝ) ≤ (radix q : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_succ_of_lt (d i).2)
  rw [pow_succ', inv_pow]
  calc
    ((d i : ℕ) : ℝ) / ((radix q : ℝ) * (radix q : ℝ) ^ i)
        ≤ (radix q : ℝ) / ((radix q : ℝ) * (radix q : ℝ) ^ i) :=
          div_le_div_of_nonneg_right hd (by positivity)
    _ = ((radix q : ℝ) ^ i)⁻¹ := by
          rw [div_mul_eq_div_div, div_self (by positivity), one_div]

private lemma tail_bound_radix {q : ℕ} (d : ℕ → Fin (2 ^ q)) (k : ℕ) :
    0 ≤ (∑' i : ℕ, ((d (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1)) ∧
    (∑' i : ℕ, ((d (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1)) ≤
      (1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ k := by
  have hRpos : (0 : ℝ) < (radix q : ℝ) := by unfold radix; positivity
  have hRgt : (1 : ℝ) < (radix q : ℝ) := by
    unfold radix
    exact_mod_cast Nat.lt_succ_of_le (Nat.one_le_pow q 2 (by norm_num))
  have hinv : (radix q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRgt
  have hsum_lhs : Summable (fun i : ℕ => ((d (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1)) :=
    (summable_digit_series d).comp_injective (add_left_injective k)
  have hsum_rhs : Summable (fun i : ℕ =>
      (((2 ^ q : ℝ) - 1) / (radix q : ℝ) ^ (k + 1)) * ((radix q : ℝ)⁻¹) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) hinv).mul_left _
  constructor
  · exact tsum_nonneg fun i => by positivity
  · have hle : ∀ i : ℕ,
        ((d (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1) ≤
        (((2 ^ q : ℝ) - 1) / (radix q : ℝ) ^ (k + 1)) * ((radix q : ℝ)⁻¹) ^ i := by
      intro i
      have hd : ((d (i + k) : ℕ) : ℝ) ≤ (2 ^ q : ℝ) - 1 := by
        have hnat : (d (i + k) : ℕ) + 1 ≤ 2 ^ q := (d (i + k)).2
        have hcast : ((d (i + k) : ℕ) : ℝ) + 1 ≤ (2 ^ q : ℝ) := by exact_mod_cast hnat
        linarith
      rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add,
        show k + 1 + i = i + k + 1 by omega]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    calc
      (∑' i : ℕ, ((d (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1))
          ≤ ∑' i : ℕ, (((2 ^ q : ℝ) - 1) / (radix q : ℝ) ^ (k + 1)) * ((radix q : ℝ)⁻¹) ^ i :=
            hsum_lhs.tsum_le_tsum hle hsum_rhs
      _ = (((2 ^ q : ℝ) - 1) / (radix q : ℝ) ^ (k + 1)) * (1 - (radix q : ℝ)⁻¹)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv]
      _ = (1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ k := by
            have hR : (radix q : ℝ) = (2 : ℝ) ^ q + 1 := by unfold radix; push_cast; rfl
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
            rw [pow_succ, hR]
            field_simp
            ring

private noncomputable def encodePhi {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (x : Fin q → ℝ) : ℝ :=
  (headNat s e₀ x : ℝ) + ∑' i : ℕ, ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1)

private lemma encodePhi_bounds {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (x : Fin q → ℝ) (k : ℕ) :
    let N := codeNat q k (headNat s e₀ x) (fun i : Fin k => digitAt s e₁ x i.1)
    (N : ℝ) / (radix q : ℝ) ^ k ≤ encodePhi s e₀ e₁ x ∧
    encodePhi s e₀ e₁ x ≤ ((N : ℝ) + 1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ k := by
  intro N
  have hsplit := (summable_digit_series (digitAt s e₁ x)).sum_add_tsum_nat_add k
  have hfin : ∑ i : Fin k, ((digitAt s e₁ x i.1 : ℕ) : ℝ) / (radix q : ℝ) ^ (i.1 + 1) =
      ∑ i ∈ Finset.range k, ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1)) k
  have hphi : encodePhi s e₀ e₁ x =
      (N : ℝ) / (radix q : ℝ) ^ k +
        ∑' i : ℕ, ((digitAt s e₁ x (i + k) : ℕ) : ℝ) / (radix q : ℝ) ^ (i + k + 1) := by
    rw [encodePhi, ← hsplit, ← add_assoc, codeNat_div_pow_eq, hfin]
  obtain ⟨ht0, ht1⟩ := tail_bound_radix (digitAt s e₁ x) k
  rw [hphi]
  constructor
  · linarith
  · have : (N : ℝ) / (radix q : ℝ) ^ k + (1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ k =
        ((N : ℝ) + 1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ k := by
      rw [← add_div]; ring_nf
    linarith

private noncomputable def cutPoint (q k M : ℕ) : ℝ :=
  ((M : ℝ) - 1 / (2 : ℝ) ^ (q + 1)) / (radix q : ℝ) ^ k

private lemma encodePhi_le_cutPoint_iff {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (k M : ℕ) (x : Fin q → ℝ) :
    encodePhi s e₀ e₁ x ≤ cutPoint q k M ↔
      codeNat q k (headNat s e₀ x) (fun i : Fin k => digitAt s e₁ x i.1) < M := by
  set N := codeNat q k (headNat s e₀ x) (fun i : Fin k => digitAt s e₁ x i.1)
  obtain ⟨hlo, hhi⟩ := encodePhi_bounds s e₀ e₁ x k
  have hRpos : (0 : ℝ) < (radix q : ℝ) ^ k := by unfold radix; positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hhalf : (1 : ℝ) / (2 : ℝ) ^ (q + 1) < 1 / (2 : ℝ) ^ q := by
    rw [pow_succ]
    have : (2 : ℝ) ^ q < (2 : ℝ) ^ q * 2 := by linarith
    exact one_div_lt_one_div_of_lt h2pos this
  constructor
  · intro hle
    by_contra hnot
    have hge : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_not_gt hnot
    have h1 : (M : ℝ) / (radix q : ℝ) ^ k ≤ cutPoint q k M :=
      le_trans (div_le_div_of_nonneg_right hge hRpos.le) (hlo.trans hle)
    rw [cutPoint, div_le_div_iff_of_pos_right hRpos] at h1
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ (q + 1) := by positivity
    linarith
  · intro hlt
    have hleN : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    refine hhi.trans ?_
    rw [cutPoint, div_le_div_iff_of_pos_right hRpos]
    linarith

private lemma encodePhi_mem_Ioc_cutPoint_iff {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (k n : ℕ) (d : Fin k → Fin (2 ^ q)) (x : Fin q → ℝ) :
    let M := codeNat q k n d
    (cutPoint q k M < encodePhi s e₀ e₁ x ∧ encodePhi s e₀ e₁ x ≤ cutPoint q k (M + 1)) ↔
      x ∈ boxOfPref s e₀ e₁ k n d := by
  intro M
  rw [← not_le, encodePhi_le_cutPoint_iff, encodePhi_le_cutPoint_iff, mem_boxOfPref_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have heq : codeNat q k (headNat s e₀ x) (fun i : Fin k => digitAt s e₁ x i.1) = M := by omega
    exact codeNat_injective q k heq
  · rintro ⟨hn, hd⟩
    rw [hn, hd]
    omega

private lemma preimage_Iic_cutPoint {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (k M : ℕ) :
    let F : Finset (ℕ × (Fin k → Fin (2 ^ q))) :=
      ((Finset.range M) ×ˢ Finset.univ).filter (fun w => codeNat q k w.1 w.2 < M)
    (encodePhi s e₀ e₁) ⁻¹' Set.Iic (cutPoint q k M) =
      ⋃ w ∈ F, boxOfPref s e₀ e₁ k w.1 w.2 := by
  intro F
  ext x
  simp only [mem_preimage, mem_Iic, encodePhi_le_cutPoint_iff, mem_iUnion, mem_boxOfPref_iff]
  constructor
  · intro hlt
    have hhead : headNat s e₀ x < M := by
      have hge := codeNat_ge_mul_pow q k (headNat s e₀ x) (fun i : Fin k => digitAt s e₁ x i.1)
      have hRge1 : 1 ≤ (radix q) ^ k := Nat.one_le_pow k (radix q) (Nat.succ_pos _)
      have : headNat s e₀ x ≤ headNat s e₀ x * (radix q) ^ k := Nat.le_mul_of_pos_right _ hRge1
      omega
    refine ⟨(headNat s e₀ x, fun i : Fin k => digitAt s e₁ x i.1), ?_, rfl, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    exact ⟨hhead, hlt⟩
  · rintro ⟨w, hw, h1, h2⟩
    simp only [F, Finset.mem_filter] at hw
    rw [h1, h2]
    exact hw.2

private lemma pairwiseDisjoint_boxOfPref {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (k : ℕ) :
    Set.PairwiseDisjoint (univ : Set (ℕ × (Fin k → Fin (2 ^ q))))
      (fun w => boxOfPref s e₀ e₁ k w.1 w.2) := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  rw [mem_boxOfPref_iff] at hx₁ hx₂
  apply hne
  exact Prod.ext (hx₁.1.symm.trans hx₂.1) (hx₁.2.symm.trans hx₂.2)

private lemma measurable_encodePhi {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) :
    Measurable (encodePhi s e₀ e₁) := by
  have hm_a0 : Measurable (fun x : Fin q → ℝ => fun j : Fin q => ⌊x j - s⌋) :=
    measurable_pi_lambda _ fun j =>
      Int.measurable_floor.comp ((measurable_pi_apply j).sub measurable_const)
  have hm_head : Measurable (headNat s e₀) :=
    (measurable_of_countable e₀).comp hm_a0
  have hm_bit : ∀ i : ℕ, Measurable (fun x : Fin q → ℝ => bitAt s x i) := fun i =>
    measurable_pi_lambda _ fun j => by
      have h1 : Measurable (fun x : Fin q → ℝ => ⌊Int.fract (x j - s) * (2 : ℝ) ^ (i + 1)⌋) :=
        Int.measurable_floor.comp
          ((measurable_fract.comp ((measurable_pi_apply j).sub measurable_const)).mul
            measurable_const)
      exact (measurable_of_countable
        (fun z : ℤ => (⟨z.toNat % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))).comp h1
  have hm_digit : ∀ i : ℕ, Measurable (fun x : Fin q → ℝ => digitAt s e₁ x i) := fun i =>
    (measurable_of_countable e₁).comp (hm_bit i)
  have hm_term : ∀ i : ℕ, Measurable (fun x : Fin q → ℝ =>
      ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1)) := fun i =>
    ((measurable_of_countable (fun d : Fin (2 ^ q) => ((d : ℕ) : ℝ))).comp (hm_digit i)).div_const _
  have hm_tsum : Measurable (fun x : Fin q → ℝ =>
      ∑' i : ℕ, ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1)) :=
    measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum (Finset.range N) fun i _ => hm_term i)
      (tendsto_pi_nhds.mpr fun x => (summable_digit_series (digitAt s e₁ x)).hasSum.tendsto_sum_nat)
  exact ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm_head).add hm_tsum

private noncomputable def decDigit (q : ℕ) (t : ℝ) (i : ℕ) : Fin (2 ^ q) :=
  let d := ⌊Int.fract t * (radix q : ℝ) ^ (i + 1)⌋.toNat % radix q
  if h : d < 2 ^ q then ⟨d, h⟩ else ⟨0, Nat.two_pow_pos q⟩

private noncomputable def decodePsi {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (t : ℝ) : Fin q → ℝ :=
  fun j => s + (e₀.symm ⌊t⌋.toNat j : ℝ) +
    ∑' i : ℕ, ((e₁.symm (decDigit q t i) j : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)

private lemma measurable_decodePsi {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) :
    Measurable (decodePsi s e₀ e₁) := by
  refine measurable_pi_lambda _ fun j => ?_
  have hm1 : Measurable (fun t : ℝ => s + (e₀.symm ⌊t⌋.toNat j : ℝ)) :=
    measurable_const.add
      ((measurable_of_countable (fun z : ℤ => (e₀.symm z.toNat j : ℝ))).comp Int.measurable_floor)
  have hm_dig : ∀ i : ℕ, Measurable (fun t : ℝ => decDigit q t i) := fun i => by
    have h1 : Measurable (fun t : ℝ => ⌊Int.fract t * (radix q : ℝ) ^ (i + 1)⌋) :=
      Int.measurable_floor.comp (measurable_fract.mul measurable_const)
    exact (measurable_of_countable (fun z : ℤ =>
      let d := z.toNat % radix q
      if h : d < 2 ^ q then (⟨d, h⟩ : Fin (2 ^ q)) else ⟨0, Nat.two_pow_pos q⟩)).comp h1
  have hm_term : ∀ i : ℕ, Measurable (fun t : ℝ =>
      ((e₁.symm (decDigit q t i) j : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) := fun i =>
    ((measurable_of_countable (fun d : Fin (2 ^ q) => ((e₁.symm d j : ℕ) : ℝ))).comp
      (hm_dig i)).div_const _
  have hsumm : ∀ t : ℝ, Summable (fun i : ℕ =>
      ((e₁.symm (decDigit q t i) j : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) := fun t => by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (summable_geometric_two.comp_injective Nat.succ_injective)
    have hle : ((e₁.symm (decDigit q t i) j : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (e₁.symm (decDigit q t i) j).2
    simpa [Function.comp_def, inv_pow, one_div] using
      div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (i + 1))
  have hm2 : Measurable (fun t : ℝ =>
      ∑' i : ℕ, ((e₁.symm (decDigit q t i) j : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) :=
    measurable_of_tendsto_metrizable
      (fun N => Finset.measurable_sum (Finset.range N) fun i _ => hm_term i)
      (tendsto_pi_nhds.mpr fun t => (hsumm t).hasSum.tendsto_sum_nat)
  exact hm1.add hm2

private lemma decodePsi_encodePhi {q : ℕ} (s : ℝ) (e₀ : (Fin q → ℤ) ≃ ℕ)
    (e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q)) (x : Fin q → ℝ) :
    decodePsi s e₀ e₁ (encodePhi s e₀ e₁ x) = x := by
  have htail0 := tail_bound_radix (digitAt s e₁ x) 0
  simp only [add_zero, pow_zero, div_one] at htail0
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hlt1 : 1 - 1 / (2 : ℝ) ^ q < 1 := by
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ q := by positivity
    linarith
  have hfloor : ⌊encodePhi s e₀ e₁ x⌋ = (headNat s e₀ x : ℤ) := by
    rw [encodePhi, Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith [htail0.1], by linarith [htail0.2]⟩
  have hfract : Int.fract (encodePhi s e₀ e₁ x) =
      ∑' i : ℕ, ((digitAt s e₁ x i : ℕ) : ℝ) / (radix q : ℝ) ^ (i + 1) := by
    rw [Int.fract, hfloor, encodePhi]
    push_cast
    ring
  have hdec : ∀ i : ℕ, decDigit q (encodePhi s e₀ e₁ x) i = digitAt s e₁ x i := by
    intro i
    have hsplit := (summable_digit_series (digitAt s e₁ x)).sum_add_tsum_nat_add (i + 1)
    set C := codeNat q (i + 1) 0 (fun m : Fin (i + 1) => digitAt s e₁ x m.1)
    have hRpos : (0 : ℝ) < (radix q : ℝ) ^ (i + 1) := by unfold radix; positivity
    have hsumC : ∑ m ∈ Finset.range (i + 1),
        ((digitAt s e₁ x m : ℕ) : ℝ) / (radix q : ℝ) ^ (m + 1) =
        (C : ℝ) / (radix q : ℝ) ^ (i + 1) := by
      have hc := codeNat_div_pow_eq q (i + 1) 0 (fun m : Fin (i + 1) => digitAt s e₁ x m.1)
      simp only [Nat.cast_zero, zero_add] at hc
      have hfin := Fin.sum_univ_eq_sum_range
        (fun m => ((digitAt s e₁ x m : ℕ) : ℝ) / (radix q : ℝ) ^ (m + 1)) (i + 1)
      rw [hc, hfin]
    have hmul : Int.fract (encodePhi s e₀ e₁ x) * (radix q : ℝ) ^ (i + 1) =
        (C : ℝ) +
          (∑' m : ℕ, ((digitAt s e₁ x (m + (i + 1)) : ℕ) : ℝ) /
            (radix q : ℝ) ^ (m + (i + 1) + 1)) * (radix q : ℝ) ^ (i + 1) := by
      rw [hfract, ← hsplit, add_mul, hsumC, div_mul_cancel₀ _ hRpos.ne']
    obtain ⟨ht0, ht1⟩ := tail_bound_radix (digitAt s e₁ x) (i + 1)
    have hmul_lo : (0 : ℝ) ≤
        (∑' m : ℕ, ((digitAt s e₁ x (m + (i + 1)) : ℕ) : ℝ) /
          (radix q : ℝ) ^ (m + (i + 1) + 1)) * (radix q : ℝ) ^ (i + 1) :=
      mul_nonneg ht0 hRpos.le
    have hmul_hi :
        (∑' m : ℕ, ((digitAt s e₁ x (m + (i + 1)) : ℕ) : ℝ) /
          (radix q : ℝ) ^ (m + (i + 1) + 1)) * (radix q : ℝ) ^ (i + 1) < 1 := by
      calc
        _ ≤ ((1 - 1 / (2 : ℝ) ^ q) / (radix q : ℝ) ^ (i + 1)) * (radix q : ℝ) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right ht1 hRpos.le
        _ = 1 - 1 / (2 : ℝ) ^ q := div_mul_cancel₀ _ hRpos.ne'
        _ < 1 := hlt1
    have hfl_i : ⌊Int.fract (encodePhi s e₀ e₁ x) * (radix q : ℝ) ^ (i + 1)⌋ = (C : ℤ) := by
      rw [hmul, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hmod_i : C % radix q = (digitAt s e₁ x i : ℕ) := by
      simp only [C, codeNat, Fin.val_last]
      rw [Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (show (digitAt s e₁ x i : ℕ) < radix q from
          Nat.lt_succ_of_lt (digitAt s e₁ x i).2)]
    simp only [decDigit, hfl_i, Int.toNat_natCast, hmod_i, (digitAt s e₁ x i).2, dite_true,
      Fin.eta]
  funext j
  simp only [decodePsi, hfloor, Int.toNat_natCast, headNat, Equiv.symm_apply_apply, hdec, digitAt]
  have htsum : (∑' i : ℕ, ((bitAt s x i j : ℕ) : ℝ) / (2 : ℝ) ^ (i + 1)) = Int.fract (x j - s) :=
    tsum_binary_eq_self (Int.fract_nonneg _) (Int.fract_lt_one _)
  rw [htsum]
  have := Int.floor_add_fract (x j - s)
  linarith

/-! ### Section 3: 1D quantile function and Skorokhod's theorem on `ℝ^q` -/

private noncomputable def quantile (ρ : Measure ℝ) (u : I) : ℝ :=
  if (u : ℝ) = 0 ∨ (u : ℝ) = 1 then 0 else sInf { t : ℝ | (u : ℝ) ≤ cdf ρ t }

private lemma quantile_le_iff (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {u : I} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) (x : ℝ) :
    quantile ρ u ≤ x ↔ (u : ℝ) ≤ cdf ρ x := by
  have hne : ¬ ((u : ℝ) = 0 ∨ (u : ℝ) = 1) := by
    push Not; exact ⟨hu0.ne', hu1.ne⟩
  simp only [quantile, if_neg hne]
  have hne_set : { t : ℝ | (u : ℝ) ≤ cdf ρ t }.Nonempty := by
    have htop := (tendsto_cdf_atTop ρ).eventually (Ioi_mem_nhds hu1)
    rw [Filter.eventually_atTop] at htop
    obtain ⟨M, hM⟩ := htop
    exact ⟨M, le_of_lt (hM M le_rfl)⟩
  have hbdd : BddBelow { t : ℝ | (u : ℝ) ≤ cdf ρ t } := by
    have hbot := (tendsto_cdf_atBot ρ).eventually (Iio_mem_nhds hu0)
    rw [Filter.eventually_atBot] at hbot
    obtain ⟨M, hM⟩ := hbot
    refine ⟨M, fun t ht => ?_⟩
    by_contra hlt
    exact not_lt_of_ge ht (hM t (le_of_not_ge hlt))
  constructor
  · intro hinf
    have hrc : ContinuousWithinAt (cdf ρ) (Ici x) x := (cdf ρ).right_continuous x
    have hge : ∀ᶠ y in 𝓝[>] x, (u : ℝ) ≤ cdf ρ y := by
      refine eventually_nhdsWithin_of_forall fun y (hy : x < y) => ?_
      have hlt : sInf { t : ℝ | (u : ℝ) ≤ cdf ρ t } < y := lt_of_le_of_lt hinf hy
      obtain ⟨t, ht, hty⟩ := (csInf_lt_iff hbdd hne_set).mp hlt
      exact le_trans ht (monotone_cdf ρ hty.le)
    have hrc' : Tendsto (cdf ρ) (𝓝[>] x) (𝓝 (cdf ρ x)) :=
      (continuousWithinAt_Ioi_iff_Ici.mpr hrc).tendsto
    exact ge_of_tendsto hrc' hge
  · intro hle
    exact csInf_le hbdd hle

private lemma measurable_quantile (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Measurable (quantile ρ) := by
  refine measurable_of_Iic fun x => ?_
  let A : Set I := { u : I | (u : ℝ) = 0 ∨ (u : ℝ) = 1 }
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun measurable_subtype_coe measurable_const).union
      (measurableSet_eq_fun measurable_subtype_coe measurable_const)
  have hsplit : quantile ρ ⁻¹' Iic x =
      (A ∩ (if (0 : ℝ) ≤ x then univ else ∅)) ∪
      (Aᶜ ∩ { u : I | (u : ℝ) ≤ cdf ρ x }) := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, A]
    by_cases h : (u : ℝ) = 0 ∨ (u : ℝ) = 1
    · rw [quantile, if_pos h]
      simp only [h, true_and, not_true_eq_false, false_and, or_false]
      split_ifs with hx
      · simp [hx]
      · simp [hx]
    · have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (fun he => h (Or.inl he.symm))
      have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun he => h (Or.inr he))
      simp only [h, false_and, not_false_eq_true, true_and, false_or]
      exact quantile_le_iff ρ hu0 hu1 x
  rw [hsplit]
  refine (hA.inter (by split_ifs <;> simp)).union
    (hA.compl.inter (measurableSet_le measurable_subtype_coe measurable_const))

private lemma map_quantile (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (volume : Measure I).map (quantile ρ) = ρ := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (measurable_quantile ρ) measurableSet_Iic]
  let A : Set I := { (0 : I), (1 : I) }
  have hA0 : (volume : Measure I) A = 0 := by
    have : A = {(0 : I)} ∪ {(1 : I)} := rfl
    rw [this]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hae : (quantile ρ ⁻¹' Iic x : Set I) =ᵐ[(volume : Measure I)]
      Iic (⟨cdf ρ x, cdf_nonneg ρ x, cdf_le_one ρ x⟩ : I) := by
    have hcompl : ∀ᵐ u ∂(volume : Measure I), u ∉ A := by
      rw [ae_iff]
      simpa using hA0
    filter_upwards [hcompl] with u hu
    have h0 : (u : ℝ) ≠ 0 := fun h => hu (Or.inl (Subtype.ext h))
    have h1 : (u : ℝ) ≠ 1 := fun h => hu (Or.inr (Subtype.ext h))
    have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 h0.symm
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 h1
    change (quantile ρ u ≤ x) = ((u : ℝ) ≤ cdf ρ x)
    exact propext (quantile_le_iff ρ hu0 hu1 x)
  rw [measure_congr hae, unitInterval.volume_Iic, ofReal_cdf]

private theorem skorokhod_rn {q : ℕ} (hq : 1 ≤ q)
    (μ : ℕ → ProbabilityMeasure (Fin q → ℝ)) (ν : ProbabilityMeasure (Fin q → ℝ))
    (hlim : Tendsto μ atTop (𝓝 ν)) :
    ∃ (Z : ℕ → I → Fin q → ℝ) (Y : I → Fin q → ℝ),
      (∀ n, Measurable (Z n)) ∧
      Measurable Y ∧
      (∀ n, (volume : Measure I).map (Z n) = (μ n : Measure (Fin q → ℝ))) ∧
      (volume : Measure I).map Y = (ν : Measure (Fin q → ℝ)) ∧
      ∀ᵐ u ∂(volume : Measure I), Tendsto (fun n => Z n u) atTop (𝓝 (Y u)) := by
  obtain ⟨s, hs⟩ := exists_shift_null_hyperplanes (ν : Measure (Fin q → ℝ))
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hinf : Infinite (Fin q → ℤ) := inferInstance
  have hcard : Cardinal.mk (Fin q → ℤ) = Cardinal.mk ℕ := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
  obtain ⟨e₀⟩ := Cardinal.eq.mp hcard
  let e₁ : (Fin q → Fin 2) ≃ Fin (2 ^ q) :=
    Fintype.equivFinOfCardEq (by simp)
  let Φ := encodePhi s e₀ e₁
  let Ψ := decodePsi s e₀ e₁
  have hmΦ : Measurable Φ := measurable_encodePhi s e₀ e₁
  have hmΨ : Measurable Ψ := measurable_decodePsi s e₀ e₁
  have hΨΦ : ∀ x, Ψ (Φ x) = x := decodePsi_encodePhi s e₀ e₁
  let lam : ℕ → Measure ℝ := fun n => (μ n : Measure (Fin q → ℝ)).map Φ
  let lam0 : Measure ℝ := (ν : Measure (Fin q → ℝ)).map Φ
  have hprob_lam : ∀ n, IsProbabilityMeasure (lam n) := fun n =>
    Measure.isProbabilityMeasure_map hmΦ.aemeasurable
  have hprob_lam0 : IsProbabilityMeasure lam0 :=
    Measure.isProbabilityMeasure_map hmΦ.aemeasurable
  let Z : ℕ → I → Fin q → ℝ := fun n u => Ψ (quantile (lam n) u)
  let Y : I → Fin q → ℝ := fun u => Ψ (quantile lam0 u)
  have hmZ : ∀ n, Measurable (Z n) := fun n => hmΨ.comp (measurable_quantile (lam n))
  have hmY : Measurable Y := hmΨ.comp (measurable_quantile lam0)
  have hlawZ : ∀ n, (volume : Measure I).map (Z n) = (μ n : Measure (Fin q → ℝ)) := fun n => by
    rw [show Z n = Ψ ∘ quantile (lam n) from rfl,
      ← Measure.map_map hmΨ (measurable_quantile (lam n)), map_quantile (lam n),
      Measure.map_map hmΨ hmΦ]
    have : Ψ ∘ Φ = id := funext hΨΦ
    rw [this, Measure.map_id]
  have hlawY : (volume : Measure I).map Y = (ν : Measure (Fin q → ℝ)) := by
    rw [show Y = Ψ ∘ quantile lam0 from rfl,
      ← Measure.map_map hmΨ (measurable_quantile lam0), map_quantile lam0,
      Measure.map_map hmΨ hmΦ]
    have : Ψ ∘ Φ = id := funext hΨΦ
    rw [this, Measure.map_id]
  have hcdf_conv : ∀ k M : ℕ,
      Tendsto (fun n => cdf (lam n) (cutPoint q k M)) atTop (𝓝 (cdf lam0 (cutPoint q k M))) := by
    intro k M
    let F : Finset (ℕ × (Fin k → Fin (2 ^ q))) :=
      ((Finset.range M) ×ˢ Finset.univ).filter (fun w => codeNat q k w.1 w.2 < M)
    have hdisj : Set.PairwiseDisjoint (F : Set (ℕ × (Fin k → Fin (2 ^ q))))
        (fun w => boxOfPref s e₀ e₁ k w.1 w.2) :=
      (pairwiseDisjoint_boxOfPref s e₀ e₁ k).subset (subset_univ _)
    have hmeas_box : ∀ w ∈ F, MeasurableSet (boxOfPref s e₀ e₁ k w.1 w.2) := fun w _ =>
      measurableSet_dyadicBox s k _
    have hpre : Φ ⁻¹' Iic (cutPoint q k M) = ⋃ w ∈ F, boxOfPref s e₀ e₁ k w.1 w.2 :=
      preimage_Iic_cutPoint s e₀ e₁ k M
    have hlam_eq : ∀ n, lam n (Iic (cutPoint q k M)) =
        ∑ w ∈ F, (μ n : Measure (Fin q → ℝ)) (boxOfPref s e₀ e₁ k w.1 w.2) := fun n => by
      rw [Measure.map_apply hmΦ measurableSet_Iic, hpre, measure_biUnion_finset hdisj hmeas_box]
    have hlam0_eq : lam0 (Iic (cutPoint q k M)) =
        ∑ w ∈ F, (ν : Measure (Fin q → ℝ)) (boxOfPref s e₀ e₁ k w.1 w.2) := by
      rw [Measure.map_apply hmΦ measurableSet_Iic, hpre, measure_biUnion_finset hdisj hmeas_box]
    have htend_enn : Tendsto (fun n => lam n (Iic (cutPoint q k M))) atTop
        (𝓝 (lam0 (Iic (cutPoint q k M)))) := by
      simp_rw [hlam_eq, hlam0_eq]
      refine tendsto_finsetSum F fun w _ => ?_
      exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
        (dyadicBox_null_frontier (ν : Measure (Fin q → ℝ)) s hs k _)
    have htend_real := (ENNReal.tendsto_toReal (measure_ne_top lam0 _)).comp htend_enn
    simpa only [Function.comp_def, cdf_eq_real, measureReal_def] using htend_real
  have hgood_range : ∀ (ρ : Measure (Fin q → ℝ)) [IsProbabilityMeasure ρ],
      ∀ᵐ u ∂(volume : Measure I), Φ (Ψ (quantile (ρ.map Φ) u)) = quantile (ρ.map Φ) u := by
    intro ρ _
    have : IsProbabilityMeasure (ρ.map Φ) := Measure.isProbabilityMeasure_map hmΦ.aemeasurable
    let badT : Set ℝ := { t : ℝ | Φ (Ψ t) ≠ t }
    have hbadT_meas : MeasurableSet badT :=
      (measurableSet_eq_fun (hmΦ.comp hmΨ) measurable_id).compl
    have hbadT_zero : (ρ.map Φ) badT = 0 := by
      rw [Measure.map_apply hmΦ hbadT_meas]
      have : Φ ⁻¹' badT = ∅ := by
        ext x; simp [badT, hΨΦ x]
      rw [this, measure_empty]
    rw [ae_iff]
    have hset : { u : I | ¬ Φ (Ψ (quantile (ρ.map Φ) u)) = quantile (ρ.map Φ) u } =
        quantile (ρ.map Φ) ⁻¹' badT := rfl
    rw [hset, ← Measure.map_apply (measurable_quantile (ρ.map Φ)) hbadT_meas, map_quantile]
    exact hbadT_zero
  have hae_Z : ∀ᵐ u ∂(volume : Measure I), ∀ n, Φ (Z n u) = quantile (lam n) u :=
    ae_all_iff.mpr fun n => hgood_range (μ n : Measure (Fin q → ℝ))
  have hae_Y : ∀ᵐ u ∂(volume : Measure I), Φ (Y u) = quantile lam0 u :=
    hgood_range (ν : Measure (Fin q → ℝ))
  let badU : Set I :=
    { (0 : I), (1 : I) } ∪
    ⋃ (k : ℕ) (M : ℕ), { u : I | (u : ℝ) = cdf lam0 (cutPoint q k M) }
  have hbadU_cnt : badU.Countable := by
    refine (Set.to_countable _).union (countable_iUnion fun k => countable_iUnion fun M => ?_)
    have hsub : { u : I | (u : ℝ) = cdf lam0 (cutPoint q k M) } ⊆
        { (⟨cdf lam0 (cutPoint q k M), cdf_nonneg _ _, cdf_le_one _ _⟩ : I) } := by
      intro u hu
      exact Subtype.ext hu
    exact (countable_singleton _).mono hsub
  have hae_badU : ∀ᵐ u ∂(volume : Measure I), u ∉ badU := by
    rw [ae_iff]
    simpa using hbadU_cnt.measure_zero (volume : Measure I)
  refine ⟨Z, Y, hmZ, hmY, hlawZ, hlawY, ?_⟩
  filter_upwards [hae_Z, hae_Y, hae_badU] with u huZ huY huBad
  have hu0 : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (fun h => huBad (Or.inl (Or.inl (Subtype.ext h.symm))))
  have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => huBad (Or.inl (Or.inr (Subtype.ext h))))
  have huNe : ∀ k M : ℕ, (u : ℝ) ≠ cdf lam0 (cutPoint q k M) := fun k M h =>
    huBad (Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨M, h⟩⟩))
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  let n0 := headNat s e₀ (Y u)
  let d0 : Fin k → Fin (2 ^ q) := fun i => digitAt s e₁ (Y u) i.1
  let M := codeNat q k n0 d0
  have hYbox : Y u ∈ boxOfPref s e₀ e₁ k n0 d0 :=
    (mem_boxOfPref_iff s e₀ e₁ k n0 d0 (Y u)).mpr ⟨rfl, rfl⟩
  have hY_Ioc : cutPoint q k M < Φ (Y u) ∧ Φ (Y u) ≤ cutPoint q k (M + 1) :=
    (encodePhi_mem_Ioc_cutPoint_iff s e₀ e₁ k n0 d0 (Y u)).mpr hYbox
  rw [huY] at hY_Ioc
  have hcdf_a : cdf lam0 (cutPoint q k M) < (u : ℝ) := by
    by_contra hle
    have hqle : quantile lam0 u ≤ cutPoint q k M :=
      (quantile_le_iff lam0 hu0 hu1 _).mpr (le_of_not_gt hle)
    exact not_lt_of_ge hqle hY_Ioc.1
  have hcdf_b : (u : ℝ) < cdf lam0 (cutPoint q k (M + 1)) := by
    have hle : (u : ℝ) ≤ cdf lam0 (cutPoint q k (M + 1)) :=
      (quantile_le_iff lam0 hu0 hu1 _).mp hY_Ioc.2
    exact lt_of_le_of_ne hle (huNe k (M + 1))
  have hev_a : ∀ᶠ n in atTop, cdf (lam n) (cutPoint q k M) < (u : ℝ) :=
    (hcdf_conv k M).eventually (gt_mem_nhds hcdf_a)
  have hev_b : ∀ᶠ n in atTop, (u : ℝ) < cdf (lam n) (cutPoint q k (M + 1)) :=
    (hcdf_conv k (M + 1)).eventually (lt_mem_nhds hcdf_b)
  obtain ⟨N, hN⟩ := (hev_a.and hev_b).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ha, hb⟩ := hN n hn
  have hq_lo : cutPoint q k M < quantile (lam n) u := by
    by_contra hle
    have := (quantile_le_iff (lam n) hu0 hu1 _).mp (le_of_not_gt hle)
    exact not_lt_of_ge this ha
  have hq_hi : quantile (lam n) u ≤ cutPoint q k (M + 1) :=
    (quantile_le_iff (lam n) hu0 hu1 _).mpr hb.le
  rw [← huZ n] at hq_lo hq_hi
  have hZbox : Z n u ∈ boxOfPref s e₀ e₁ k n0 d0 :=
    (encodePhi_mem_Ioc_cutPoint_iff s e₀ e₁ k n0 d0 (Z n u)).mp ⟨hq_lo, hq_hi⟩
  exact lt_of_le_of_lt (dist_le_of_mem_dyadicBox s k _ hZbox hYbox) hk

/-! ### Section 4: Kernel disintegration and coupling -/

private lemma joint_law_eq {p q : ℕ}
    (f : (Fin p → ℝ) → (Fin q → ℝ))
    (μ : ProbabilityMeasure (Fin p → ℝ))
    (Z : I → Fin q → ℝ) (hmZ : Measurable Z)
    (hZ : (volume : Measure I).map Z = (μ : Measure (Fin p → ℝ)).map f)
    (g : (Fin q → ℝ) → I → Fin p → ℝ) (hmg : Measurable (Function.uncurry g))
    (hg : ∀ y, (volume : Measure I).map (g y) =
      ProbabilityTheory.condDistrib id f (μ : Measure (Fin p → ℝ)) y) :
    ((volume : Measure I).prod (volume : Measure I)).map (fun ω => (Z ω.1, g (Z ω.1) ω.2)) =
      (μ : Measure (Fin p → ℝ)).map (fun x => (f x, x)) := by
  let κ : Kernel (Fin q → ℝ) (Fin p → ℝ) :=
    ProbabilityTheory.condDistrib id f (μ : Measure (Fin p → ℝ))
  have hm_pair : Measurable (fun ω : I × I => (Z ω.1, g (Z ω.1) ω.2)) :=
    (hmZ.comp measurable_fst).prodMk (hmg.comp ((hmZ.comp measurable_fst).prodMk measurable_snd))
  have hdis : (μ : Measure (Fin p → ℝ)).map (fun x => (f x, x)) =
      ((μ : Measure (Fin p → ℝ)).map f) ⊗ₘ κ :=
    (ProbabilityTheory.compProd_map_condDistrib (X := f) (Y := id)
      (μ := (μ : Measure (Fin p → ℝ))) aemeasurable_id).symm
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hm_pair hS, Measure.prod_apply (hm_pair hS), hdis,
    Measure.compProd_apply hS, ← hZ,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hmZ]
  refine lintegral_congr fun u => ?_
  have hSliceMeas : MeasurableSet (Prod.mk (Z u) ⁻¹' S) :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hpre : Prod.mk u ⁻¹' ((fun ω : I × I => (Z ω.1, g (Z ω.1) ω.2)) ⁻¹' S) =
      (g (Z u)) ⁻¹' (Prod.mk (Z u) ⁻¹' S) := rfl
  have hmg_u : Measurable (g (Z u)) := hmg.comp (measurable_const.prodMk measurable_id)
  rw [hpre, ← Measure.map_apply hmg_u hSliceMeas, hg (Z u)]

end MO392601

open MeasureTheory Filter
open scoped MeasureTheory Topology unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_392601.main := by
  intro p q _hp hq f hf μ ν hlim
  obtain ⟨Z, Y₀, hmZ, hmY₀, hlawZ, hlawY₀, hconv⟩ :=
    MO392601.skorokhod_rn hq (fun n => (μ n).map hf.measurable.aemeasurable) ν hlim
  have hlawZ' : ∀ n, (volume : Measure I).map (Z n) = (μ n : Measure (Fin p → ℝ)).map f := by
    intro n
    simpa [ProbabilityMeasure.toMeasure_map] using hlawZ n
  have hker_rep : ∀ n, ∃ g : (Fin q → ℝ) → I → Fin p → ℝ,
      Measurable (Function.uncurry g) ∧
      ∀ y, (volume : Measure I).map (g y) =
        ProbabilityTheory.condDistrib id f (μ n : Measure (Fin p → ℝ)) y := fun n =>
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval
      (ProbabilityTheory.condDistrib id f (μ n : Measure (Fin p → ℝ)))
  choose g hmg hg using hker_rep
  let P : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let X' : ℕ → I × I → Fin p → ℝ := fun n ω => g n (Z n ω.1) ω.2
  let Y' : I × I → Fin q → ℝ := fun ω => Y₀ ω.1
  have hmX' : ∀ n, Measurable (X' n) := fun n =>
    (hmg n).comp (((hmZ n).comp measurable_fst).prodMk measurable_snd)
  have hmY' : Measurable Y' := hmY₀.comp measurable_fst
  have hmPair : ∀ n, Measurable (fun ω : I × I => (Z n ω.1, X' n ω)) := fun n =>
    ((hmZ n).comp measurable_fst).prodMk (hmX' n)
  have hjoint : ∀ n, P.map (fun ω => (Z n ω.1, X' n ω)) =
      (μ n : Measure (Fin p → ℝ)).map (fun x => (f x, x)) := fun n =>
    MO392601.joint_law_eq f (μ n) (Z n) (hmZ n) (hlawZ' n) (g n) (hmg n) (hg n)
  have hm_fx : Measurable (fun x : Fin p → ℝ => (f x, x)) := hf.measurable.prodMk measurable_id
  have hlawX' : ∀ n, P.map (X' n) = (μ n : Measure (Fin p → ℝ)) := fun n => by
    have h1 : X' n = Prod.snd ∘ (fun ω => (Z n ω.1, X' n ω)) := rfl
    rw [h1, ← Measure.map_map measurable_snd (hmPair n),
      hjoint n, Measure.map_map measurable_snd hm_fx]
    simp [Function.comp_def]
  have hlawY' : P.map Y' = (ν : Measure (Fin q → ℝ)) := by
    rw [show Y' = Y₀ ∘ Prod.fst from rfl, ← Measure.map_map hmY₀ measurable_fst]
    simp [P, hlawY₀]
  have hae_eq : ∀ n, ∀ᵐ ω ∂P, f (X' n ω) = Z n ω.1 := by
    intro n
    rw [ae_iff]
    let bad : Set ((Fin q → ℝ) × (Fin p → ℝ)) := { z | f z.2 ≠ z.1 }
    have hbad_meas : MeasurableSet bad :=
      (measurableSet_eq_fun (hf.measurable.comp measurable_snd) measurable_fst).compl
    have hpre : { ω : I × I | ¬ f (X' n ω) = Z n ω.1 } =
        (fun ω => (Z n ω.1, X' n ω)) ⁻¹' bad := rfl
    rw [hpre, ← Measure.map_apply (hmPair n) hbad_meas,
      hjoint n, Measure.map_apply hm_fx hbad_meas]
    have hempty : (fun x : Fin p → ℝ => (f x, x)) ⁻¹' bad = ∅ := by
      ext x; simp [bad]
    rw [hempty, measure_empty]
  have hae_all : ∀ᵐ ω ∂P, ∀ n, f (X' n ω) = Z n ω.1 := ae_all_iff.mpr hae_eq
  have hae_conv : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω.1) atTop (𝓝 (Y₀ ω.1)) := by
    have hmp : MeasurePreserving Prod.fst P (volume : Measure I) :=
      measurePreserving_fst
    exact hmp.quasiMeasurePreserving.ae hconv
  refine ⟨I × I, inferInstance, P, inferInstance, X', Y', hmX', hmY', hlawX', hlawY', ?_⟩
  filter_upwards [hae_all, hae_conv] with ω hω_eq hω_conv
  simpa only [hω_eq, Y'] using hω_conv
