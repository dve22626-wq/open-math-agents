import OMAStatements.S_mo_301406

/-!
For MathOverflow 301406 (Qi Dong), a degree threshold is equivalent to containing one of the
edge patterns in the statement. Inclusion–exclusion counts graphs avoiding a list of patterns.
The successive thresholds distinguish the size of the highest nonempty core.
Source: https://mathoverflow.net/questions/301406
-/

open Finset OMA.S_mo_301406

private theorem le_coreSize_iff {n k a : ℕ} (G : Graph n) (ha : 0 < a) :
    a ≤ coreSize G k ↔ ∃ S : Finset (Fin n), a ≤ S.card ∧
      ∀ v ∈ S, k ≤ (G ∩ star S v).card := by
  classical
  constructor
  · intro h
    by_contra hn
    have hb : coreSize G k ≤ a - 1 := by
      apply Finset.sup_le
      intro S hS
      have hgood := (Finset.mem_filter.mp hS).2
      have hnS : ¬ a ≤ S.card := fun hcard => hn ⟨S, hcard, hgood⟩
      omega
    omega
  · rintro ⟨S, hS, hgood⟩
    apply Finset.le_sup_of_le (b := S) _ hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩

private theorem has_pattern_iff {n k a : ℕ} (G : Graph n) (ha : 0 < a) :
    (∃ W ∈ patterns n k a, W ⊆ G) ↔ a ≤ coreSize G k := by
  classical
  rw [le_coreSize_iff G ha]
  constructor
  · rintro ⟨W, hW, hWG⟩
    rcases Finset.mem_biUnion.mp hW with ⟨S, hS, hW⟩
    rcases Finset.mem_image.mp hW with ⟨f, hf, rfl⟩
    refine ⟨S, (Finset.mem_filter.mp hS).2, ?_⟩
    intro v hv
    have hfv := (Fintype.mem_piFinset.mp hf) v
    rw [if_pos hv] at hfv
    rcases Finset.mem_powersetCard.mp hfv with ⟨hsub, hcard⟩
    rw [← hcard]
    apply Finset.card_le_card
    intro e he
    exact Finset.mem_inter.mpr ⟨hWG (Finset.mem_biUnion.mpr ⟨v, hv, he⟩), hsub he⟩
  · rintro ⟨S, hcard, hdeg⟩
    have hchoice (v : Fin n) : ∃ T : Graph n, T ⊆ G ∧
        T ∈ (if v ∈ S then (star S v).powersetCard k else {∅}) := by
      by_cases hv : v ∈ S
      · rcases Finset.exists_subset_card_eq (hdeg v hv) with ⟨T, hT, hTk⟩
        refine ⟨T, ?_, ?_⟩
        · intro e he
          exact (Finset.mem_inter.mp (hT he)).1
        · rw [if_pos hv]
          refine Finset.mem_powersetCard.mpr ⟨?_, hTk⟩
          intro e he
          exact (Finset.mem_inter.mp (hT he)).2
      · exact ⟨∅, Finset.empty_subset _, by simp [hv]⟩
    choose f hf using hchoice
    refine ⟨S.biUnion f, Finset.mem_biUnion.mpr ⟨S, ?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩
    · exact Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr (fun v => (hf v).2), rfl⟩
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨v, _, hfe⟩
      exact (hf v).1 hfe

private theorem weight_superset_sum {n : ℕ} (p : ℝ) (F : Graph n) :
    (∑ G : Graph n, if F ⊆ G then weight p G else 0) = p ^ F.card := by
  classical
  let R : Graph n := Finset.univ \ F
  have hdis (H : Graph n) (hH : H ⊆ R) : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro e he hh
    exact (Finset.mem_sdiff.mp (hH hh)).2 he
  have hsum : (∑ G ∈ (Finset.univ : Finset (Graph n)).filter (F ⊆ ·), weight p G) =
      ∑ H ∈ R.powerset, weight p (F ∪ H) := by
    symm
    apply Finset.sum_bij (fun H _ => F ∪ H)
    · intro H hH
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro H hH K hK heq
      have hFH := hdis H (Finset.mem_powerset.mp hH)
      have hFK := hdis K (Finset.mem_powerset.mp hK)
      ext e
      have hh : e ∈ F → e ∉ H := fun he => Finset.disjoint_left.mp hFH he
      have hk : e ∈ F → e ∉ K := fun he => Finset.disjoint_left.mp hFK he
      have hmem : e ∈ F ∪ H ↔ e ∈ F ∪ K := by rw [heq]
      simp only [Finset.mem_union] at hmem
      tauto
    · intro G hG
      have hsub := (Finset.mem_filter.mp hG).2
      refine ⟨G \ F, Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.sdiff_subset_sdiff_left F (Finset.subset_univ G)
      · exact Finset.union_sdiff_of_subset hsub
    · intro H hH
      rfl
  rw [← Finset.sum_filter, hsum]
  have hF : R.card = Fintype.card (Edge n) - F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
  calc
    (∑ H ∈ R.powerset, weight p (F ∪ H)) =
        ∑ H ∈ R.powerset, p ^ F.card *
          ((∏ e ∈ H, p) * ∏ e ∈ R \ H, (1 - p)) := by
      apply Finset.sum_congr rfl
      intro H hH
      have hsub := Finset.mem_powerset.mp hH
      have hcard := Finset.card_union_of_disjoint (hdis H hsub)
      simp only [weight, hcard, Finset.prod_const, Finset.card_sdiff_of_subset hsub, hF]
      rw [pow_add, Nat.sub_sub]
      ring
    _ = p ^ F.card * (∏ e ∈ R, (p + (1 - p))) := by
      rw [← Finset.mul_sum, Finset.prod_add]
    _ = p ^ F.card := by simp

private theorem avoid_eq_sum {n : ℕ} (p : ℝ) (F : Graph n) (bad : List (Graph n)) :
    avoid p F bad = ∑ G : Graph n,
      if F ⊆ G ∧ ∀ W ∈ bad, ¬ W ⊆ G then weight p G else 0 := by
  classical
  induction bad generalizing F with
  | nil => simp [avoid, weight_superset_sum]
  | cons W bad ih =>
    rw [avoid, ih, ih, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro G _
    simp only [List.mem_cons, forall_eq_or_imp, Finset.union_subset_iff]
    by_cases hW : W ⊆ G <;> by_cases hF : F ⊆ G <;>
      simp [hF, hW]

private theorem coreSize_antitone {n : ℕ} (G : Graph n) : Antitone (coreSize G) := by
  classical
  intro k l hkl
  apply Finset.sup_mono
  intro S hS
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
  exact hkl.trans ((Finset.mem_filter.mp hS).2 v hv)

private theorem coreSize_pos_order_bound {n k : ℕ} (G : Graph n)
    (hk : 0 < coreSize G k) : k ≤ Fintype.card (Edge n) := by
  classical
  obtain ⟨S, hcard, hS⟩ := (le_coreSize_iff G (a := 1) (by decide)).mp hk
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  exact (hS v hv).trans (Finset.card_le_univ _)

private theorem lastOrder_le_card {n : ℕ} (G : Graph n) :
    lastOrder G ≤ Fintype.card (Edge n) := by
  classical
  apply Finset.sup_le
  intro k hk
  exact coreSize_pos_order_bound G (Finset.mem_filter.mp hk).2

private theorem le_lastOrder_of_pos {n k : ℕ} (G : Graph n) (h : 0 < coreSize G k) :
    k ≤ lastOrder G := by
  classical
  apply Finset.le_sup (f := id) (b := k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
    (coreSize_pos_order_bound G h)), h⟩

private theorem lastOrder_eq_iff {n k m : ℕ} (G : Graph n) (hm : 0 < m) :
    (coreSize G k = m ∧ coreSize G (k + 1) = 0) ↔
      (k = lastOrder G ∧ coreSize G (lastOrder G) = m) := by
  classical
  constructor
  · rintro ⟨hsize, hnext⟩
    have hle : k ≤ lastOrder G := le_lastOrder_of_pos G (hsize ▸ hm)
    have hge : lastOrder G ≤ k := by
      apply Finset.sup_le
      intro l hl
      by_contra hn
      have hlt : k + 1 ≤ l := by simpa [id] using lt_of_not_ge hn
      have hmono := coreSize_antitone G hlt
      rw [hnext] at hmono
      exact (not_lt_of_ge hmono) (Finset.mem_filter.mp hl).2
    have heq := le_antisymm hle hge
    exact ⟨heq, heq ▸ hsize⟩
  · rintro ⟨rfl, hsize⟩
    refine ⟨hsize, Nat.eq_zero_of_not_pos fun h => ?_⟩
    have hle := le_lastOrder_of_pos G h
    omega

private theorem levelMass_eq_sum {n k m : ℕ} (p : ℝ) (hm : 0 < m) :
    levelMass n p k m = ∑ G : Graph n,
      if coreSize G k = m ∧ coreSize G (k + 1) = 0 then weight p G else 0 := by
  classical
  simp only [levelMass, avoid_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro G _
  have havoid (l a : ℕ) (ha : 0 < a) :
      (∀ W ∈ patterns n l a, ¬ W ⊆ G) ↔ coreSize G l < a := by
    rw [← not_le, ← has_pattern_iff G ha]
    simp
  have hbad :
      (∀ W ∈ patterns n k (m + 1) ∪ patterns n (k + 1) 1, ¬ W ⊆ G) ↔
        coreSize G k ≤ m ∧ coreSize G (k + 1) = 0 := by
    simp only [Finset.mem_union, or_imp, forall_and]
    rw [havoid k (m+1) (by omega), havoid (k+1) 1 (by decide)]
    omega
  simp only [Finset.empty_subset, true_and, List.mem_append, Finset.mem_toList, or_imp, forall_and]
  simp only [hbad, havoid k m hm]
  by_cases hn : coreSize G (k + 1) = 0
  · rcases lt_trichotomy (coreSize G k) m with hlt | heq | hgt
    · simp [hn, hlt, hlt.le, hlt.ne]
    · simp [hn, heq]
    · simp [hn, hgt.not_ge, hgt.not_gt, hgt.ne']
  · simp [hn]

theorem OMA.solution : type_of% @OMA.S_mo_301406.main := by
  classical
  intro n p _ _ m hm
  simp only [levelMass_eq_sum p hm, lastOrder_eq_iff _ hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G _
  by_cases h : coreSize G (lastOrder G) = m
  · simp only [h, and_true, if_true]
    rw [Finset.sum_eq_single (lastOrder G)]
    · simp
    · intro k _ hne
      simp [hne]
    · intro hn
      exact (False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (lastOrder_le_card G)))))
  · simp [h]
