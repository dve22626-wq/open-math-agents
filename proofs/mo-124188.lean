import OMAStatements.S_mo_124188

/-!
For the first question of MathOverflow 124188, use independent fair signs. There are only
countably many eigenvalues among all the finite sign matrices after normalization.
Inner regularity gives a compact positive-area subset of the unit disk avoiding all of them.
Source: https://mathoverflow.net/questions/124188
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_124188
open scoped Topology ENNReal

private def signValue (b : Bool) : ℂ := if b then 1 else -1

private def signMatrix (n : ℕ) (b : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => signValue (b i j) / (Real.sqrt (n : ℝ) : ℂ)

private def possibleRoots : Set ℂ :=
  ⋃ (n : ℕ) (b : Fin n → Fin n → Bool), ↑(signMatrix n b).charpoly.roots.toFinset

private lemma countable_possibleRoots : possibleRoots.Countable := by
  exact Set.countable_iUnion fun n => Set.countable_iUnion fun b => Finset.finite_toSet _ |>.countable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124188.main) := by
  classical
  intro claim
  let μ := bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)
  obtain ⟨Ω, mΩ, P, B, hB, law, ind, hP⟩ := exists_iid (ℕ × ℕ) μ
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  let X : ℕ × ℕ → Ω → ℂ := fun i => signValue ∘ B i
  have hs : Measurable signValue := Measurable.of_discrete
  have hmean : (∫ ω, X (0,0) ω ∂P) = 0 := by
    change (∫ ω, (signValue ∘ B (0,0)) ω ∂P) = 0
    rw [(law (0,0)).integral_comp hs.aestronglyMeasurable]
    dsimp only [μ]
    rw [integral_bernoulliMeasure]
    norm_num [signValue, Complex.real_smul]
  have hone (b : Bool) : ‖signValue b‖ ^ 2 = 1 := by cases b <;> simp [signValue]
  have hsecond : (∫ ω, ‖X (0,0) ω‖ ^ 2 ∂P) = 1 := by
    simp [X, Function.comp_def, hone]
  let D := Metric.closedBall (0 : ℂ) 1
  have hD : 0 < volume (D \ possibleRoots) := by
    rw [measure_sdiff_null (countable_possibleRoots.measure_zero volume)]
    exact Metric.measure_closedBall_pos volume _ zero_lt_one
  obtain ⟨K, hKD, hK, hpos⟩ :=
    (Metric.isClosed_closedBall.measurableSet.diff countable_possibleRoots.measurableSet).exists_lt_isCompact hD
  have hsub : K ⊆ D := fun z hz => (hKD hz).1
  have mass_zero (n : ℕ) (ω : Ω) : spectralMass X n ω K = 0 := by
    let b : Fin n → Fin n → Bool := fun i j => B (i.val, j.val) ω
    have hroot (z : ℂ) (hz : z ∈ (signMatrix n b).charpoly.roots) : z ∈ possibleRoots :=
      Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨b, Multiset.mem_toFinset.mpr hz⟩⟩
    have hfilter : ((signMatrix n b).charpoly.roots.filter fun z => z ∈ K) = 0 :=
      Multiset.filter_eq_nil.mpr fun z hz hzk => (hKD hzk).2 (hroot z hz)
    change (((signMatrix n b).charpoly.roots.filter fun z => z ∈ K).card : ℝ) / n = 0
    simp [hfilter]
  have conv := claim Ω P X (fun i => hs.comp (hB i))
    (ind.comp (fun _ => signValue) (fun _ => hs))
    (fun i => ((law i).identDistrib (law (0,0))).comp hs) hmean hsecond K hK.isClosed
  obtain ⟨ω, hω⟩ := conv.exists
  have hunit : K ∩ Metric.closedBall (0 : ℂ) 1 = K := Set.inter_eq_left.mpr hsub
  simp only [mass_zero, hunit] at hω
  have hv : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' hK.measure_lt_top.ne
  exact (div_pos hv Real.pi_pos).ne' (tendsto_nhds_unique hω tendsto_const_nhds)
