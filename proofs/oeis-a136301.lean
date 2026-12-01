import OMAStatements.S_oeis_a136301

/-!
# Proof of OEIS A136301: Secret Santa row `2^n` vs Knuth parades `A371761(n + 1, k)`

1. Reindexing `σ ↦ τ = σ⁻¹` converts `H (2^n) (n + k)` (for `k ≥ 1`) into the count of
   permutations `τ` of `Fin (n + k + 1)` satisfying `i < τ i` for `i < k` and `τ i < i` for
   `k ≤ i`.
2. Decomposing `τ` into strictly increasing chains in `Fin k` and strictly decreasing chains in
   `Fin (n + 1)` yields a bijection with `Σ j, Surj (n + 1) j × Surj k j`.
3. Comparing the recurrence of `A (n + 1) k` with the two combinatorial identities for `Surj`
   shows `A n k = ∑ j ∈ Finset.range (n + 1), Surj n j * Surj k j` for all `n, k`.
-/

namespace OMA.P_oeis_a136301

open OMA.S_oeis_a136301

private abbrev SurjType (α β : Type*) :=
  { f : α → β // Function.Surjective f }

private def surjSet (m j : ℕ) : Finset (Fin m → Fin j) :=
  Finset.univ.filter Function.Surjective

private def Surj (m j : ℕ) : ℕ :=
  (surjSet m j).card

private lemma surj_eq_card (m j : ℕ) :
    Surj m j = Fintype.card (SurjType (Fin m) (Fin j)) := by
  unfold Surj surjSet
  rw [Fintype.card_subtype]

private lemma surj_card_congr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {m j : ℕ} (hm : Fintype.card α = m) (hj : Fintype.card β = j) :
    Fintype.card (SurjType α β) = Surj m j := by
  rw [surj_eq_card]
  let eα : α ≃ Fin m := Fintype.equivFinOfCardEq hm
  let eβ : β ≃ Fin j := Fintype.equivFinOfCardEq hj
  let e : SurjType α β ≃ SurjType (Fin m) (Fin j) :=
    { toFun := fun f => ⟨eβ ∘ f.1 ∘ eα.symm, eβ.surjective.comp (f.2.comp eα.symm.surjective)⟩
      invFun := fun g => ⟨eβ.symm ∘ g.1 ∘ eα, eβ.symm.surjective.comp (g.2.comp eα.surjective)⟩
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  exact Fintype.card_congr e

private lemma surj_zero_left (j : ℕ) : Surj 0 j = if j = 0 then 1 else 0 := by
  rw [surj_eq_card]
  cases j with
  | zero =>
      simp only [ite_true]
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨Fin.elim0, fun y => Fin.elim0 y⟩, fun ⟨f, _⟩ => ?_⟩
      ext x
      exact Fin.elim0 x
  | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨f, hf⟩ => ?_⟩
      obtain ⟨x, _⟩ := hf 0
      exact Fin.elim0 x

private lemma surj_zero_right (m : ℕ) : Surj (m + 1) 0 = 0 := by
  rw [surj_eq_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩

private lemma surj_lt {m j : ℕ} (hmj : m < j) : Surj m j = 0 := by
  rw [surj_eq_card, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hle := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin, Fintype.card_fin] at hle
  omega

private def finSnoc {n : ℕ} {β : Type*} (g : Fin n → β) (c : β) : Fin (n + 1) → β :=
  Fin.snoc (α := fun _ => β) g c

private lemma finSnoc_last {n : ℕ} {β : Type*} (g : Fin n → β) (c : β) :
    finSnoc g c (Fin.last n) = c :=
  Fin.snoc_last (α := fun _ => β) c g

private lemma finSnoc_castSucc {n : ℕ} {β : Type*} (g : Fin n → β) (c : β) (i : Fin n) :
    finSnoc g c i.castSucc = g i :=
  Fin.snoc_castSucc (α := fun _ => β) c g i

private lemma surj_succ_left (n j : ℕ) :
    Surj (n + 1) (j + 1) = (j + 1) * Surj n (j + 1) + (j + 1) * Surj n j := by
  rw [surj_eq_card, surj_eq_card, surj_eq_card]
  let e : SurjType (Fin (n + 1)) (Fin (j + 1)) ≃
      Fin (j + 1) × (SurjType (Fin n) (Fin (j + 1)) ⊕ SurjType (Fin n) (Fin j)) :=
    { toFun := fun ⟨f, hf⟩ =>
        let c := f (Fin.last n)
        if hc : ∃ i : Fin n, f i.castSucc = c then
          (c, Sum.inl ⟨fun i => f i.castSucc, fun y => by
            rcases eq_or_ne y c with rfl | hy
            · exact hc
            · obtain ⟨x, hx⟩ := hf y
              exact Fin.lastCases (fun hx' => absurd hx'.symm hy) (fun i hi => ⟨i, hi⟩) x hx⟩)
        else
          (c, Sum.inr ⟨fun i => (Equiv.swap c (Fin.last j) (f i.castSucc)).castPred (by
            intro hlast
            have hfc : f i.castSucc = c := by
              have h1 := congrArg (Equiv.swap c (Fin.last j)) hlast
              simpa using h1
            exact hc ⟨i, hfc⟩), fun y => by
            obtain ⟨x, hx⟩ := hf (Equiv.swap c (Fin.last j) y.castSucc)
            refine Fin.lastCases (fun hlast => ?_) (fun i hi => ⟨i, ?_⟩) x hx
            · have h1 := congrArg (Equiv.swap c (Fin.last j)) hlast
              change Equiv.swap c (Fin.last j) c = _ at h1
              rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
              exact False.elim ((Fin.castSucc_lt_last y).ne h1.symm)
            · apply Fin.ext
              simp only [Fin.coe_castPred, hi, Equiv.swap_apply_self, Fin.val_castSucc]⟩)
      invFun := fun p => match p with
        | (c, Sum.inl ⟨g, hg⟩) =>
            ⟨finSnoc g c, fun y => by
              rcases eq_or_ne c y with rfl | hy
              · exact ⟨Fin.last n, finSnoc_last g c⟩
              · obtain ⟨i, hi⟩ := hg y
                exact ⟨i.castSucc, by simp [finSnoc_castSucc, hi]⟩⟩
        | (c, Sum.inr ⟨g, hg⟩) =>
            ⟨finSnoc (fun i => Equiv.swap c (Fin.last j) (g i).castSucc) c, fun y => by
              rcases eq_or_ne c y with rfl | hy
              · exact ⟨Fin.last n, finSnoc_last _ c⟩
              · have hne : Equiv.swap c (Fin.last j) y ≠ Fin.last j := by
                  intro h
                  have h1 := congrArg (Equiv.swap c (Fin.last j)) h
                  simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
                  exact hy h1.symm
                obtain ⟨i, hi⟩ := hg ((Equiv.swap c (Fin.last j) y).castPred hne)
                refine ⟨i.castSucc, ?_⟩
                simp only [finSnoc_castSucc, hi, Fin.castSucc_castPred, Equiv.swap_apply_self]⟩
      left_inv := fun ⟨f, hf⟩ => by
        dsimp only
        by_cases hc : ∃ i : Fin n, f i.castSucc = f (Fin.last n)
        · rw [dif_pos hc]
          ext x
          refine Fin.lastCases ?_ ?_ x <;> simp [finSnoc_last, finSnoc_castSucc]
        · rw [dif_neg hc]
          ext x
          refine Fin.lastCases ?_ ?_ x
          · simp [finSnoc_last]
          · intro i
            simp only [finSnoc_castSucc, Fin.castSucc_castPred, Equiv.swap_apply_self]
      right_inv := fun p => match p with
        | (c, Sum.inl ⟨g, hg⟩) => by
            have hc : ∃ i : Fin n, finSnoc g c i.castSucc = finSnoc g c (Fin.last n) := by
              obtain ⟨i, hi⟩ := hg c
              rw [finSnoc_last]
              exact ⟨i, by simpa [finSnoc_castSucc] using hi⟩
            dsimp only
            rw [dif_pos hc]
            refine Prod.ext (finSnoc_last g c) ?_
            simp only [Sum.inl.injEq]
            apply Subtype.ext
            funext i
            exact finSnoc_castSucc g c i
        | (c, Sum.inr ⟨g, hg⟩) => by
            have hnc : ¬ ∃ i : Fin n,
                finSnoc (fun k => Equiv.swap c (Fin.last j) (g k).castSucc) c i.castSucc =
                  finSnoc (fun k => Equiv.swap c (Fin.last j) (g k).castSucc) c (Fin.last n) := by
              rintro ⟨i, hi⟩
              rw [finSnoc_last, finSnoc_castSucc] at hi
              have h1 := congrArg (Equiv.swap c (Fin.last j)) hi
              simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
              exact (Fin.castSucc_lt_last (g i)).ne h1
            dsimp only
            rw [dif_neg hnc]
            refine Prod.ext ?_ ?_
            · dsimp only
              exact finSnoc_last _ c
            · simp only [Sum.inr.injEq]
              apply Subtype.ext
              funext i
              apply Fin.ext
              simp only [Fin.coe_castPred, finSnoc_last, finSnoc_castSucc, Equiv.swap_apply_self,
                Fin.val_castSucc] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, mul_add]

private lemma choose_eq_card_nonempty_subsets (k s : ℕ) (hs : 1 ≤ s) (F : ℕ → ℕ) :
    Nat.choose k s * F s =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty ∧ T.card = s),
        F T.card := by
  have hsub :
      (Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty ∧ T.card = s)) =
        Finset.powersetCard s (Finset.univ : Finset (Fin k)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨Finset.card_pos.mp (by omega), h⟩
  rw [hsub]
  have hconst :
      ∀ T ∈ Finset.powersetCard s (Finset.univ : Finset (Fin k)), F T.card = F s := fun T hT => by
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma sum_nonempty_card_subsets (k : ℕ) (F : Finset (Fin k) → ℕ) :
    (∑ s ∈ Finset.Icc 1 k,
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty ∧ T.card = s), F T) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty), F T := by
  rw [← Finset.sum_biUnion]
  · congr 1
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, _, hT, _⟩; exact hT
    · intro hT
      refine ⟨T.card, ⟨Finset.card_pos.mpr hT, ?_⟩, hT, rfl⟩
      simpa using Finset.card_le_univ T
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    simp only [Finset.mem_filter] at hT₁ hT₂
    exact hne (hT₁.2.2.symm.trans hT₂.2.2)

private lemma sigma_surj_ext {α : Type*} {P : α → Type*} {a₁ a₂ : α} (h : a₁ = a₂)
    {b₁ : P a₁} {b₂ : P a₂} (hb : HEq b₁ b₂) :
    (⟨a₁, b₁⟩ : Σ a, P a) = ⟨a₂, b₂⟩ := by
  subst h
  cases eq_of_heq hb
  rfl

private lemma surj_succ_right_sum (k j : ℕ) :
    Surj k (j + 1) = ∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s) j := by
  have hsum :
      (∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s) j) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty), Surj (k - T.card) j := by
    rw [← sum_nonempty_card_subsets k (fun T => Surj (k - T.card) j)]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact choose_eq_card_nonempty_subsets k s (Finset.mem_Icc.mp hs).1 (fun t => Surj (k - t) j)
  rw [hsum, surj_eq_card]
  have hterm :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty), Surj (k - T.card) j) =
        Fintype.card (Σ T : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty)),
          SurjType {x : Fin k // x ∉ T.1} (Fin j)) := by
    rw [Fintype.card_sigma,
      Finset.sum_coe_sort (Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty))
        (fun T => Fintype.card (SurjType {x : Fin k // x ∉ T} (Fin j)))]
    refine Finset.sum_congr rfl fun T _ => ?_
    symm
    refine surj_card_congr ?_ (Fintype.card_fin j)
    rw [Fintype.card_subtype, Finset.filter_not, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hterm]
  let e : SurjType (Fin k) (Fin (j + 1)) ≃
      Σ T : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty)),
        SurjType {x : Fin k // x ∉ T.1} (Fin j) :=
    { toFun := fun ⟨f, hf⟩ =>
        let T := Finset.univ.filter (fun x : Fin k => f x = Fin.last j)
        have hT : T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty) := by
          obtain ⟨x, hx⟩ := hf (Fin.last j)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        ⟨⟨T, hT⟩, ⟨fun x => (f x.1).castPred (by
          intro hlast
          exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hlast⟩)),
          fun y => by
            obtain ⟨x, hx⟩ := hf y.castSucc
            have hmem : x ∉ T := by
              intro hmx
              have hfx := (Finset.mem_filter.mp hmx).2
              rw [hx] at hfx
              exact (Fin.castSucc_lt_last y).ne hfx
            refine ⟨⟨x, hmem⟩, ?_⟩
            apply Fin.ext
            simp [hx]⟩⟩
      invFun := fun ⟨T, ⟨g, hg⟩⟩ =>
        ⟨fun x => if hx : x ∈ T.1 then Fin.last j else (g ⟨x, hx⟩).castSucc, fun y => by
          refine Fin.lastCases ?_ ?_ y
          · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp T.2).2
            exact ⟨x, dif_pos hx⟩
          · intro y₀
            obtain ⟨⟨x, hx⟩, hgx⟩ := hg y₀
            exact ⟨x, by simp [hx, hgx]⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext x
        by_cases hx : f x = Fin.last j <;> simp [hx]
      right_inv := fun ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ => by
        have hTeq : Finset.univ.filter (fun x : Fin k =>
            (if hx : x ∈ T then Fin.last j else (g ⟨x, hx⟩).castSucc) = Fin.last j) = T := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hx
          · simp [hx]
          · simp [hx, (Fin.castSucc_lt_last _).ne]
        refine sigma_surj_ext (Subtype.ext hTeq) ?_
        have hsub : ∀ {T₁ T₂ : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty))}
            (h : T₁ = T₂)
            (g₁ : SurjType {x : Fin k // x ∉ T₁.1} (Fin j))
            (g₂ : SurjType {x : Fin k // x ∉ T₂.1} (Fin j)),
            (∀ x h₁ h₂, g₁.1 ⟨x, h₁⟩ = g₂.1 ⟨x, h₂⟩) → HEq g₁ g₂ := by
          intro T₁ T₂ h g₁ g₂ hfg
          subst h
          refine heq_of_eq ?_
          apply Subtype.ext
          funext ⟨x, hx⟩
          exact hfg x hx hx
        refine hsub (Subtype.ext hTeq) _ _ fun x h₁ h₂ => ?_
        apply Fin.ext
        simp only [Fin.coe_castPred]
        rw [dif_neg h₂]
        simp }
  exact Fintype.card_congr e

private lemma surj_collapse_sum (k j : ℕ) :
    (∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s + 1) j) =
      j * Surj k (j + 1) + j * Surj k j := by
  have hsum :
      (∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s + 1) j) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty),
          Surj (k - T.card + 1) j := by
    rw [← sum_nonempty_card_subsets k (fun T => Surj (k - T.card + 1) j)]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact choose_eq_card_nonempty_subsets k s (Finset.mem_Icc.mp hs).1 (fun t => Surj (k - t + 1) j)
  rw [hsum]
  have hterm :
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty),
          Surj (k - T.card + 1) j) =
        Fintype.card (Σ T : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty)),
          SurjType ({x : Fin k // x ∉ T.1} ⊕ Unit) (Fin j)) := by
    rw [Fintype.card_sigma,
      Finset.sum_coe_sort (Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty))
        (fun T => Fintype.card (SurjType ({x : Fin k // x ∉ T} ⊕ Unit) (Fin j)))]
    refine Finset.sum_congr rfl fun T _ => ?_
    symm
    refine surj_card_congr ?_ (Fintype.card_fin j)
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype, Finset.filter_not,
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hterm, surj_eq_card, surj_eq_card]
  let e : (Σ T : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty)),
        SurjType ({x : Fin k // x ∉ T.1} ⊕ Unit) (Fin j)) ≃
      Fin j × (SurjType (Fin k) (Fin (j + 1)) ⊕ SurjType (Fin k) (Fin j)) :=
    { toFun := fun ⟨T, ⟨g, hg⟩⟩ =>
          let c := g (Sum.inr ())
          if hc : ∃ x : {x : Fin k // x ∉ T.1}, g (Sum.inl x) = c then
            (c, Sum.inl ⟨fun x => if hx : x ∈ T.1 then Fin.last j else (g (Sum.inl ⟨x, hx⟩)).castSucc,
              fun y => by
                refine Fin.lastCases ?_ ?_ y
                · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp T.2).2
                  exact ⟨x, dif_pos hx⟩
                · intro y₀
                  rcases eq_or_ne y₀ c with rfl | hy
                  · obtain ⟨⟨x, hx⟩, hgx⟩ := hc
                    exact ⟨x, by simp [hx, hgx]⟩
                  · obtain ⟨z, hz⟩ := hg y₀
                    rcases z with x | ⟨⟩
                    · exact ⟨x.1, by simp [x.2, hz]⟩
                    · exact absurd hz.symm hy⟩)
          else
            (c, Sum.inr ⟨fun x => if hx : x ∈ T.1 then c else g (Sum.inl ⟨x, hx⟩),
              fun y => by
                rcases eq_or_ne y c with rfl | hy
                · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp T.2).2
                  exact ⟨x, dif_pos hx⟩
                · obtain ⟨z, hz⟩ := hg y
                  rcases z with x | ⟨⟩
                  · exact ⟨x.1, by simp [x.2, hz]⟩
                  · exact absurd hz.symm hy⟩)
      invFun := fun ⟨c, s⟩ =>
          match s with
          | Sum.inl ⟨h, hh⟩ =>
              let T := Finset.univ.filter (fun x : Fin k => h x = Fin.last j)
              have hT : T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty) := by
                obtain ⟨x, hx⟩ := hh (Fin.last j)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
              ⟨⟨T, hT⟩, ⟨fun z => match z with
                | Sum.inl x => (h x.1).castPred (by
                    intro hlast
                    exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hlast⟩))
                | Sum.inr () => c,
                fun y => by
                  rcases eq_or_ne y c with rfl | hy
                  · exact ⟨Sum.inr (), rfl⟩
                  · obtain ⟨x, hx⟩ := hh y.castSucc
                    have hmx : x ∉ T := by
                      intro hmem
                      have := (Finset.mem_filter.mp hmem).2
                      rw [hx] at this
                      exact (Fin.castSucc_lt_last y).ne this
                    exact ⟨Sum.inl ⟨x, hmx⟩, by apply Fin.ext; simp [hx]⟩⟩⟩
          | Sum.inr ⟨f, hf⟩ =>
              let T := Finset.univ.filter (fun x : Fin k => f x = c)
              have hT : T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty) := by
                obtain ⟨x, hx⟩ := hf c
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
              ⟨⟨T, hT⟩, ⟨fun z => match z with
                | Sum.inl x => f x.1
                | Sum.inr () => c,
                fun y => by
                  rcases eq_or_ne y c with rfl | hy
                  · exact ⟨Sum.inr (), rfl⟩
                  · obtain ⟨x, hx⟩ := hf y
                    have hmx : x ∉ T := by
                      intro hmem
                      have := (Finset.mem_filter.mp hmem).2
                      rw [hx] at this
                      exact hy this
                    exact ⟨Sum.inl ⟨x, hmx⟩, hx⟩⟩⟩
      left_inv := fun ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ => by
          have hpair_eq : ∀ {T₁ : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty))}
              (h : T₁.1 = T)
              (g₁ : SurjType ({x : Fin k // x ∉ T₁.1} ⊕ Unit) (Fin j)),
              (∀ x h₁ h₂, g₁.1 (Sum.inl ⟨x, h₁⟩) = g (Sum.inl ⟨x, h₂⟩)) →
              g₁.1 (Sum.inr ()) = g (Sum.inr ()) →
              (⟨T₁, g₁⟩ : Σ T : ↥(Finset.univ.filter (fun T : Finset (Fin k) => T.Nonempty)),
                SurjType ({x : Fin k // x ∉ T.1} ⊕ Unit) (Fin j)) = ⟨⟨T, hT⟩, ⟨g, hg⟩⟩ := by
            intro T₁ h g₁ hfg hunit
            have hT1 : T₁ = ⟨T, hT⟩ := Subtype.ext h
            subst hT1
            congr 1
            apply Subtype.ext
            funext z
            rcases z with ⟨x, hx⟩ | ⟨⟩
            · exact hfg x hx hx
            · exact hunit
          by_cases hc : ∃ x : {x : Fin k // x ∉ T}, g (Sum.inl x) = g (Sum.inr ())
          · dsimp only
            rw [dif_pos hc]
            dsimp only
            have hTeq : Finset.univ.filter (fun x : Fin k =>
                (if hx : x ∈ T then Fin.last j else (g (Sum.inl ⟨x, hx⟩)).castSucc) =
                  Fin.last j) = T := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with hx
              · simp [hx]
              · simp [hx, (Fin.castSucc_lt_last _).ne]
            refine hpair_eq hTeq _ (fun x h₁ h₂ => ?_) rfl
            apply Fin.ext
            simp only [Fin.coe_castPred]
            rw [dif_neg h₂]
            simp
          · dsimp only
            rw [dif_neg hc]
            dsimp only
            have hTeq : Finset.univ.filter (fun x : Fin k =>
                (if hx : x ∈ T then g (Sum.inr ()) else g (Sum.inl ⟨x, hx⟩)) =
                  g (Sum.inr ())) = T := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with hx
              · simp [hx]
              · simp only [hx, iff_false]
                intro hge
                exact hc ⟨⟨x, hx⟩, hge⟩
            refine hpair_eq hTeq _ (fun x h₁ h₂ => ?_) rfl
            dsimp only
            exact dif_neg h₂
      right_inv := fun ⟨c, s⟩ => by
          rcases s with ⟨h, hh⟩ | ⟨f, hf⟩
          · have hc : ∃ x : {x : Fin k // x ∉ Finset.univ.filter (fun x : Fin k => h x = Fin.last j)},
                (h x.1).castPred (by
                  intro hlast
                  exact x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, hlast⟩)) = c := by
              obtain ⟨x₀, hx₀⟩ := hh c.castSucc
              have hmx₀ : x₀ ∉ Finset.univ.filter (fun x : Fin k => h x = Fin.last j) := by
                intro hmem
                have := (Finset.mem_filter.mp hmem).2
                rw [hx₀] at this
                exact (Fin.castSucc_lt_last c).ne this
              refine ⟨⟨x₀, hmx₀⟩, ?_⟩
              apply Fin.ext
              simp [hx₀]
            simp only [dif_pos hc]
            ext
            · rfl
            · simp only [Sum.inl.injEq, Subtype.mk.injEq]
              funext x
              by_cases hx : h x = Fin.last j
              · simp [Finset.mem_filter, hx]
              · simp [Finset.mem_filter, hx]
          · have hnc : ¬ ∃ x : {x : Fin k // x ∉ Finset.univ.filter (fun x : Fin k => f x = c)},
                f x.1 = c := by
              rintro ⟨⟨x, hx⟩, hfx⟩
              exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩)
            simp only [dif_neg hnc]
            ext
            · rfl
            · simp only [Sum.inr.injEq, Subtype.mk.injEq]
              funext x
              by_cases hx : f x = c
              · simp [Finset.mem_filter, hx]
              · simp [Finset.mem_filter, hx] }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, mul_add]

private lemma sum_choose_surj (k j : ℕ) :
    (∑ r ∈ Finset.range (k + 1),
      Nat.choose (k + if 0 < r then 1 else 0) (r + 1) * Surj (k - r) j) =
        (j + 1) * Surj k (j + 1) + j * Surj k j := by
  cases k with
  | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, lt_self_iff_false, ↓reduceIte,
        zero_add, Nat.choose_zero_succ, zero_mul, Nat.sub_zero]
      rw [surj_zero_left (j + 1), surj_zero_left j]
      cases j <;> simp
  | succ k' =>
      set k := k' + 1
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.sub_zero]
      rw [Nat.choose_one_right]
      have hterm :
          ∀ r ∈ Finset.range k,
            Nat.choose (k + if 0 < r + 1 then 1 else 0) (r + 1 + 1) * Surj (k - (r + 1)) j =
              Nat.choose k (r + 2) * Surj (k - (r + 1)) j +
                Nat.choose k (r + 1) * Surj (k - (r + 1)) j := by
        intro r _
        simp only [Nat.succ_pos, ↓reduceIte, Nat.choose_succ_succ, add_mul]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hS1 :
          (∑ r ∈ Finset.range k, Nat.choose k (r + 2) * Surj (k - (r + 1)) j) + k * Surj k j =
            ∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s + 1) j := by
        have hIcc : Finset.Icc 1 k = Finset.image (· + 1) (Finset.range k) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, hk⟩; exact ⟨s - 1, by omega, by omega⟩
          · rintro ⟨r, hr, rfl⟩; omega
        rw [hIcc, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        rw [Finset.sum_range_succ' (f := fun r => Nat.choose k (r + 1) * Surj (k - (r + 1) + 1) j)]
        rw [show k = k' + 1 from rfl,
          Finset.sum_range_succ (fun r => Nat.choose (k' + 1) (r + 2) * Surj (k' + 1 - (r + 1)) j) k',
          Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero,
          Nat.choose_one_right, show k' + 1 - (0 + 1) + 1 = k' + 1 by omega]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        congr 2
        omega
      have hS2 :
          ∑ r ∈ Finset.range k, Nat.choose k (r + 1) * Surj (k - (r + 1)) j =
            ∑ s ∈ Finset.Icc 1 k, Nat.choose k s * Surj (k - s) j := by
        have hIcc : Finset.Icc 1 k = Finset.image (· + 1) (Finset.range k) := by
          ext s
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, hk⟩; exact ⟨s - 1, by omega, by omega⟩
          · rintro ⟨r, hr, rfl⟩; omega
        rw [hIcc, Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
      have hcomm :
          (∑ r ∈ Finset.range k, Nat.choose k (r + 2) * Surj (k - (r + 1)) j) +
              (∑ r ∈ Finset.range k, Nat.choose k (r + 1) * Surj (k - (r + 1)) j) +
              k * Surj k j =
            ((∑ r ∈ Finset.range k, Nat.choose k (r + 2) * Surj (k - (r + 1)) j) + k * Surj k j) +
              (∑ r ∈ Finset.range k, Nat.choose k (r + 1) * Surj (k - (r + 1)) j) := by
        ring
      rw [hcomm, hS1, hS2, surj_collapse_sum, surj_succ_right_sum]
      ring

private lemma A_eq_surj_sum (n k : ℕ) :
    A n k = ∑ j ∈ Finset.range (n + 1), Surj n j * Surj k j := by
  induction n generalizing k with
  | zero =>
      simp only [A]
      cases k with
      | zero => simp [surj_zero_left]
      | succ k => simp [surj_zero_right]
  | succ n ih =>
      simp only [A]
      have hsub :
          ∑ r ∈ Finset.range (k + 1),
            Nat.choose (k + if 0 < r then 1 else 0) (r + 1) * A n (k - r) =
            ∑ r ∈ Finset.range (k + 1),
              ∑ j ∈ Finset.range (n + 1),
                Surj n j * (Nat.choose (k + if 0 < r then 1 else 0) (r + 1) * Surj (k - r) j) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ih (k - r), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, Finset.sum_comm]
      have hinner :
          ∑ j ∈ Finset.range (n + 1),
            ∑ r ∈ Finset.range (k + 1),
              Surj n j * (Nat.choose (k + if 0 < r then 1 else 0) (r + 1) * Surj (k - r) j) =
            ∑ j ∈ Finset.range (n + 1),
              (Surj n j * ((j + 1) * Surj k (j + 1)) + Surj n j * (j * Surj k j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_choose_surj, mul_add]
      rw [hinner, Finset.sum_add_distrib]
      have hshift :
          ∑ j ∈ Finset.range (n + 1), Surj n j * ((j + 1) * Surj k (j + 1)) =
            ∑ j ∈ Finset.range (n + 2),
              (if j = 0 then 0 else j * Surj n (j - 1)) * Surj k j := by
        rw [Finset.sum_range_succ'
          (f := fun j => (if j = 0 then 0 else j * Surj n (j - 1)) * Surj k j)]
        simp only [↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        ring
      have hsecond :
          ∑ j ∈ Finset.range (n + 1), Surj n j * (j * Surj k j) =
            ∑ j ∈ Finset.range (n + 2), (j * Surj n j) * Surj k j := by
        rw [Finset.sum_range_succ (fun j => (j * Surj n j) * Surj k j) (n + 1)]
        rw [surj_lt (Nat.lt_succ_self n)]
        simp only [mul_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hshift, hsecond, ← Finset.sum_add_distrib]
      rw [Finset.sum_range_succ'
        (f := fun j => (if j = 0 then 0 else j * Surj n (j - 1)) * Surj k j +
          j * Surj n j * Surj k j)]
      rw [Finset.sum_range_succ' (f := fun j => Surj (n + 1) j * Surj k j)]
      simp only [↓reduceIte, zero_mul, add_zero, surj_zero_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [← add_mul, surj_succ_left]
      ring

private lemma testBit_two_pow_sub_one (n b : ℕ) :
    Nat.testBit (2 ^ n - 1) b = decide (b < n) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have heq : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by omega
      rw [heq]
      cases b with
      | zero => simp
      | succ b =>
          rw [Nat.testBit_succ, show (2 * (2 ^ n - 1) + 1) / 2 = 2 ^ n - 1 by omega, ih b]
          simp

private def TSet (n k : ℕ) : Finset (Equiv.Perm (Fin (n + k + 1))) :=
  Finset.univ.filter fun τ : Equiv.Perm (Fin (n + k + 1)) =>
    (∀ i : Fin (n + k + 1), i.val < k → i < τ i) ∧
    (∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i)

private lemma H_eq_TSet_card (n k : ℕ) (hk : 1 ≤ k) :
    H (2 ^ n) (n + k) = (TSet n k).card := by
  unfold H TSet
  refine Finset.card_bij (fun σ _ => σ⁻¹) (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ h => inv_injective h)
    (fun τ hτ => ⟨τ⁻¹, ?_, inv_inv τ⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rcases hσ with ⟨hder, hbit⟩
    have hinv_der : ∀ i : Fin (n + k + 1), σ⁻¹ i ≠ i := fun i hi =>
      hder i (Equiv.Perm.inv_eq_iff_eq.mp hi).symm
    have hmid : ∀ i : Fin (n + k + 1), 1 ≤ i.val → i.val ≤ n + k - 1 →
        (σ⁻¹ i < i ↔ k ≤ i.val) := by
      intro i hi1 hi2
      have hbi := hbit i hi1 hi2
      rw [testBit_two_pow_sub_one] at hbi
      have hiff : (∃ m : Fin (n + k + 1), m < i ∧ σ m = i) ↔ σ⁻¹ i < i := by
        constructor
        · rintro ⟨m, hm, hsm⟩
          have hm' : m = σ⁻¹ i := (Equiv.eq_symm_apply σ).mpr hsm
          rwa [← hm']
        · intro hlt
          exact ⟨σ⁻¹ i, hlt, Equiv.apply_symm_apply σ i⟩
      rw [hiff] at hbi
      have hnat : n + k - 1 - i.val < n ↔ k ≤ i.val := by omega
      simpa [decide_eq_true_eq, hnat] using hbi
    refine ⟨fun i hik => ?_, fun i hki => ?_⟩
    · by_cases hi0 : i.val = 0
      · have hi_zero : i = 0 := Fin.ext hi0
        subst hi_zero
        exact Fin.pos_iff_ne_zero.mpr (hinv_der 0)
      · have hi1 : 1 ≤ i.val := by omega
        have hi2 : i.val ≤ n + k - 1 := by omega
        have hnot : ¬ (σ⁻¹ i < i) := by
          rw [hmid i hi1 hi2]
          omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (hinv_der i).symm
    · by_cases hilast : i.val = n + k
      · exact lt_of_le_of_ne (Fin.mk_le_mk.mpr (by omega)) (hinv_der i)
      · have hi1 : 1 ≤ i.val := by omega
        have hi2 : i.val ≤ n + k - 1 := by omega
        exact (hmid i hi1 hi2).mpr hki
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rcases hτ with ⟨hlt, hgt⟩
    have hder : ∀ i : Fin (n + k + 1), τ i ≠ i := fun i => by
      by_cases hi : i.val < k
      · exact (hlt i hi).ne'
      · exact (hgt i (by omega)).ne
    refine ⟨fun i hi => hder i (Equiv.Perm.inv_eq_iff_eq.mp hi).symm, fun i hi1 hi2 => ?_⟩
    rw [testBit_two_pow_sub_one, decide_eq_true_eq]
    have hiff : (∃ m : Fin (n + k + 1), m < i ∧ τ⁻¹ m = i) ↔ τ i < i := by
      constructor
      · rintro ⟨m, hm, htm⟩
        have hm' : m = τ i := (Equiv.eq_symm_apply τ⁻¹).mpr htm
        rwa [← hm']
      · intro hlti
        exact ⟨τ i, hlti, Equiv.apply_symm_apply τ⁻¹ i⟩
    rw [hiff]
    have hnat : n + k - 1 - i.val < n ↔ k ≤ i.val := by omega
    rw [hnat]
    constructor
    · intro hlti
      by_contra hnot
      exact absurd hlti (not_lt.mpr (hlt i (by omega)).le)
    · intro hki
      exact hgt i hki

private def EU {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1))) : Finset (Fin k) :=
  Finset.univ.filter fun u : Fin k => k ≤ (τ ⟨u.val, by omega⟩).val

private def ED {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun d : Fin (n + 1) => (τ ⟨k + d.val, by omega⟩).val < k

private lemma EU_card_eq_ED_card {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1))) :
    (EU τ).card = (ED τ).card := by
  let S₁ : Finset (Fin (n + k + 1)) :=
    Finset.univ.filter fun i => i.val < k ∧ k ≤ (τ i).val
  let S₂ : Finset (Fin (n + k + 1)) :=
    Finset.univ.filter fun i => k ≤ i.val ∧ (τ i).val < k
  have h1 : (EU τ).card = S₁.card := by
    refine Finset.card_bij (fun u _ => ⟨u.val, by omega⟩) (fun u hu => ?_)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h)) (fun i hi => ?_)
    · simp only [EU, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u.isLt, hu⟩
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi.1⟩, by simpa [EU] using hi.2, Fin.ext rfl⟩
  have h2 : (ED τ).card = S₂.card := by
    refine Finset.card_bij (fun d _ => ⟨k + d.val, by omega⟩) (fun d hd => ?_)
      (fun a _ b _ h => Fin.ext (by have := Fin.mk.inj h; omega)) (fun i hi => ?_)
    · simp only [ED, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, hd⟩
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - k, by omega⟩, by simpa [ED, Nat.add_sub_of_le hi.1] using hi.2,
        Fin.ext (by dsimp; omega)⟩
  have hU₁ :
      (Finset.univ.filter fun i : Fin (n + k + 1) => i.val < k).card =
        (Finset.univ.filter fun i : Fin (n + k + 1) => i.val < k ∧ (τ i).val < k).card +
          S₁.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁]
      omega
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, S₁] at hi₁ hi₂
      omega
  have hU₂ :
      (Finset.univ.filter fun i : Fin (n + k + 1) => i.val < k).card =
        (Finset.univ.filter fun i : Fin (n + k + 1) => i.val < k ∧ (τ i).val < k).card +
          S₂.card := by
    have hbij :
        (Finset.univ.filter fun i : Fin (n + k + 1) => i.val < k).card =
          (Finset.univ.filter fun i : Fin (n + k + 1) => (τ i).val < k).card := by
      refine Finset.card_bij (fun y _ => τ⁻¹ y) (fun y hy => ?_)
        (fun a _ b _ h => τ.symm.injective h) (fun i hi => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa using hy
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨τ i, by simpa using hi, τ.symm_apply_apply i⟩
    rw [hbij, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₂]
      omega
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, S₂] at hi₁ hi₂
      omega
  rw [h1, h2]
  omega

private def exitDOfU {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i)
    (u : Fin k) : Fin (n + 1) :=
  let prev := τ⁻¹ ⟨u.val, by omega⟩
  if h : prev.val < k then
    exitDOfU τ hlt ⟨prev.val, h⟩
  else
    ⟨prev.val - k, by omega⟩
termination_by u.val
decreasing_by
  have hltp := hlt prev h
  have htp : τ prev = ⟨u.val, by omega⟩ := τ.apply_symm_apply _
  rw [htp] at hltp
  exact hltp

private def exitUOfD {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i)
    (d : Fin (n + 1)) : Fin k :=
  let prev := τ⁻¹ ⟨k + d.val, by omega⟩
  if h : k ≤ prev.val then
    exitUOfD τ hgt ⟨prev.val - k, by omega⟩
  else
    ⟨prev.val, by omega⟩
termination_by n + 1 - d.val
decreasing_by
  have hgtp := hgt prev h
  have htp : τ prev = ⟨k + d.val, by omega⟩ := τ.apply_symm_apply _
  rw [htp] at hgtp
  have hlt : k + d.val < prev.val := hgtp
  omega

private lemma exitDOfU_mem_ED {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i) (u : Fin k) :
    exitDOfU τ hlt u ∈ ED τ := by
  suffices hmain : ∀ m : ℕ, ∀ u : Fin k, u.val = m → exitDOfU τ hlt u ∈ ED τ from
    hmain u.val u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro u hu
      unfold exitDOfU
      dsimp only
      split_ifs with h
      · have hltp := hlt (τ⁻¹ ⟨u.val, by omega⟩) h
        have htp : τ (τ⁻¹ ⟨u.val, by omega⟩) = ⟨u.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp] at hltp
        exact ih _ (by rw [← hu]; exact hltp) ⟨_, h⟩ rfl
      · simp only [ED, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum : k + ((τ⁻¹ ⟨u.val, by omega⟩).val - k) = (τ⁻¹ ⟨u.val, by omega⟩).val := by
          omega
        have hfin : (⟨k + ((τ⁻¹ ⟨u.val, by omega⟩).val - k), by omega⟩ : Fin (n + k + 1)) =
            τ⁻¹ ⟨u.val, by omega⟩ := Fin.ext hsum
        have htp : τ (τ⁻¹ ⟨u.val, by omega⟩) = ⟨u.val, by omega⟩ := τ.apply_symm_apply _
        rw [hfin, htp]
        exact u.isLt

private lemma exitDOfU_surj {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i)
    {d : Fin (n + 1)} (hd : d ∈ ED τ) :
    ∃ u : Fin k, exitDOfU τ hlt u = d := by
  simp only [ED, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  refine ⟨⟨(τ ⟨k + d.val, by omega⟩).val, hd⟩, ?_⟩
  unfold exitDOfU
  dsimp only
  have hfin : (⟨(τ ⟨k + d.val, by omega⟩).val, by omega⟩ : Fin (n + k + 1)) =
      τ ⟨k + d.val, by omega⟩ := Fin.ext rfl
  have hprev : τ⁻¹ ⟨(τ ⟨k + d.val, by omega⟩).val, by omega⟩ = ⟨k + d.val, by omega⟩ := by
    rw [hfin]
    exact τ.symm_apply_apply _
  have hnot : ¬ ((τ⁻¹ ⟨(τ ⟨k + d.val, by omega⟩).val, by omega⟩).val < k) := by
    rw [hprev]
    dsimp
    omega
  rw [dif_neg hnot]
  ext
  have hv := congrArg Fin.val hprev
  dsimp at hv ⊢
  omega

private lemma exitUOfD_mem_EU {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i) (d : Fin (n + 1)) :
    exitUOfD τ hgt d ∈ EU τ := by
  induction hd : n + 1 - d.val using Nat.strong_induction_on generalizing d with
  | h m ih =>
      unfold exitUOfD
      dsimp only
      split_ifs with h
      · have hgtp := hgt (τ⁻¹ ⟨k + d.val, by omega⟩) h
        have htp : τ (τ⁻¹ ⟨k + d.val, by omega⟩) = ⟨k + d.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp] at hgtp
        have hlt : k + d.val < (τ⁻¹ ⟨k + d.val, by omega⟩).val := hgtp
        exact ih (n + 1 - ((τ⁻¹ ⟨k + d.val, by omega⟩).val - k)) (by omega)
          ⟨(τ⁻¹ ⟨k + d.val, by omega⟩).val - k, by omega⟩ rfl
      · simp only [EU, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfin : (⟨(τ⁻¹ ⟨k + d.val, by omega⟩).val, by omega⟩ : Fin (n + k + 1)) =
            τ⁻¹ ⟨k + d.val, by omega⟩ := Fin.ext rfl
        have htp : τ (τ⁻¹ ⟨k + d.val, by omega⟩) = ⟨k + d.val, by omega⟩ := τ.apply_symm_apply _
        rw [hfin, htp]
        dsimp
        omega

private lemma exitUOfD_surj {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i)
    {u : Fin k} (hu : u ∈ EU τ) :
    ∃ d : Fin (n + 1), exitUOfD τ hgt d = u := by
  simp only [EU, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine ⟨⟨(τ ⟨u.val, by omega⟩).val - k, by omega⟩, ?_⟩
  unfold exitUOfD
  dsimp only
  have hsum : k + ((τ ⟨u.val, by omega⟩).val - k) = (τ ⟨u.val, by omega⟩).val := by omega
  have hfin : (⟨k + ((τ ⟨u.val, by omega⟩).val - k), by omega⟩ : Fin (n + k + 1)) =
      τ ⟨u.val, by omega⟩ := Fin.ext hsum
  have hprev : τ⁻¹ ⟨k + ((τ ⟨u.val, by omega⟩).val - k), by omega⟩ = ⟨u.val, by omega⟩ := by
    rw [hfin]
    exact τ.symm_apply_apply _
  have hnot : ¬ (k ≤ (τ⁻¹ ⟨k + ((τ ⟨u.val, by omega⟩).val - k), by omega⟩).val) := by
    rw [hprev]
    dsimp
    omega
  rw [dif_neg hnot]
  ext
  have hv := congrArg Fin.val hprev
  dsimp at hv ⊢
  exact hv

private lemma apply_exitDOfU_le {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i) (u : Fin k) :
    τ ⟨k + (exitDOfU τ hlt u).val, by omega⟩ ≤ ⟨u.val, by omega⟩ := by
  suffices hmain : ∀ m : ℕ, ∀ u : Fin k, u.val = m →
      τ ⟨k + (exitDOfU τ hlt u).val, by omega⟩ ≤ ⟨u.val, by omega⟩ from
    hmain u.val u rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro u hu
      unfold exitDOfU
      dsimp only
      split_ifs with h
      · have hltp := hlt (τ⁻¹ ⟨u.val, by omega⟩) h
        have htp : τ (τ⁻¹ ⟨u.val, by omega⟩) = ⟨u.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp] at hltp
        have hih := ih _ (by rw [← hu]; exact hltp) ⟨_, h⟩ rfl
        exact le_trans hih (le_of_lt hltp)
      · have hsum : k + ((τ⁻¹ ⟨u.val, by omega⟩).val - k) = (τ⁻¹ ⟨u.val, by omega⟩).val := by
          omega
        have hfin : (⟨k + ((τ⁻¹ ⟨u.val, by omega⟩).val - k), by omega⟩ : Fin (n + k + 1)) =
            τ⁻¹ ⟨u.val, by omega⟩ := Fin.ext hsum
        have htp : τ (τ⁻¹ ⟨u.val, by omega⟩) = ⟨u.val, by omega⟩ := τ.apply_symm_apply _
        rw [hfin, htp]

private lemma le_apply_exitUOfD {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i) (d : Fin (n + 1)) :
    ⟨k + d.val, by omega⟩ ≤ τ ⟨(exitUOfD τ hgt d).val, by omega⟩ := by
  induction hd : n + 1 - d.val using Nat.strong_induction_on generalizing d with
  | h m ih =>
      unfold exitUOfD
      dsimp only
      split_ifs with h
      · have hgtp := hgt (τ⁻¹ ⟨k + d.val, by omega⟩) h
        have htp : τ (τ⁻¹ ⟨k + d.val, by omega⟩) = ⟨k + d.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp] at hgtp
        have hlt : k + d.val < (τ⁻¹ ⟨k + d.val, by omega⟩).val := hgtp
        have hih := ih (n + 1 - ((τ⁻¹ ⟨k + d.val, by omega⟩).val - k)) (by omega)
          ⟨(τ⁻¹ ⟨k + d.val, by omega⟩).val - k, by omega⟩ rfl
        have hsum : k + ((τ⁻¹ ⟨k + d.val, by omega⟩).val - k) = (τ⁻¹ ⟨k + d.val, by omega⟩).val := by
          omega
        have hfin : (⟨k + ((τ⁻¹ ⟨k + d.val, by omega⟩).val - k), by omega⟩ : Fin (n + k + 1)) =
            τ⁻¹ ⟨k + d.val, by omega⟩ := Fin.ext hsum
        rw [hfin] at hih
        exact le_trans (le_of_lt hgtp) hih
      · have hfin : (⟨(τ⁻¹ ⟨k + d.val, by omega⟩).val, by omega⟩ : Fin (n + k + 1)) =
            τ⁻¹ ⟨k + d.val, by omega⟩ := Fin.ext rfl
        rw [hfin]
        exact (τ.apply_symm_apply _).ge

private lemma exitDOfU_eq_step {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i) :
    ∀ u₂ u₁ : Fin k, u₁ < u₂ → exitDOfU τ hlt u₁ = exitDOfU τ hlt u₂ →
      (τ ⟨u₁.val, by omega⟩).val < k ∧ τ ⟨u₁.val, by omega⟩ ≤ ⟨u₂.val, by omega⟩ := by
  intro u₂
  suffices hmain : ∀ m : ℕ, ∀ u₂ : Fin k, u₂.val = m →
      ∀ u₁ : Fin k, u₁ < u₂ → exitDOfU τ hlt u₁ = exitDOfU τ hlt u₂ →
        (τ ⟨u₁.val, by omega⟩).val < k ∧ τ ⟨u₁.val, by omega⟩ ≤ ⟨u₂.val, by omega⟩ from
    hmain u₂.val u₂ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro u₂ hu₂ u₁ hu12 heq
      set prev₂ := τ⁻¹ ⟨u₂.val, by omega⟩
      by_cases hp2 : prev₂.val < k
      · have heq2 : exitDOfU τ hlt u₂ = exitDOfU τ hlt ⟨prev₂.val, hp2⟩ := by
          conv_lhs => unfold exitDOfU
          dsimp only
          exact dif_pos hp2
        have hltp2 := hlt prev₂ hp2
        have htp2 : τ prev₂ = ⟨u₂.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp2] at hltp2
        have hp2_lt : (⟨prev₂.val, hp2⟩ : Fin k) < u₂ := hltp2
        rcases lt_trichotomy u₁ ⟨prev₂.val, hp2⟩ with h1 | h1 | h1
        · obtain ⟨hk1, hle1⟩ := ih prev₂.val (by rw [← hu₂]; exact hp2_lt)
            ⟨prev₂.val, hp2⟩ rfl u₁ h1 (heq.trans heq2)
          exact ⟨hk1, le_trans hle1 (le_of_lt hp2_lt)⟩
        · have hfin : (⟨u₁.val, by omega⟩ : Fin (n + k + 1)) = prev₂ := by
            ext
            exact congrArg (Fin.val : Fin k → ℕ) h1
          rw [hfin, htp2]
          exact ⟨u₂.isLt, le_rfl⟩
        · obtain ⟨_, hle2⟩ := ih u₁.val (by rw [← hu₂]; exact hu12) u₁ rfl
            ⟨prev₂.val, hp2⟩ h1 (heq.trans heq2).symm
          have hle2' : τ prev₂ ≤ ⟨u₁.val, by omega⟩ := by
            convert hle2 using 2
          rw [htp2] at hle2'
          exact absurd hle2' (not_le_of_gt hu12)
      · have heq2 : exitDOfU τ hlt u₂ = ⟨prev₂.val - k, by omega⟩ := by
          conv_lhs => unfold exitDOfU
          dsimp only
          exact dif_neg hp2
        have hsum : k + (exitDOfU τ hlt u₂).val = prev₂.val := by
          rw [heq2]
          dsimp
          omega
        have hfin : (⟨k + (exitDOfU τ hlt u₂).val, by omega⟩ : Fin (n + k + 1)) = prev₂ :=
          Fin.ext hsum
        have hle := apply_exitDOfU_le τ hlt u₁
        have hfin' : (⟨k + (exitDOfU τ hlt u₁).val, by omega⟩ : Fin (n + k + 1)) = prev₂ :=
          Fin.ext (by dsimp; rw [heq]; exact hsum)
        have htp2 : τ prev₂ = ⟨u₂.val, by omega⟩ := τ.apply_symm_apply _
        rw [hfin', htp2] at hle
        exact absurd hle (not_le_of_gt hu12)

private lemma exitUOfD_eq_step {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i) :
    ∀ d₂ d₁ : Fin (n + 1), d₂ < d₁ → exitUOfD τ hgt d₁ = exitUOfD τ hgt d₂ →
      k ≤ (τ ⟨k + d₁.val, by omega⟩).val ∧
        ⟨k + d₂.val, by omega⟩ ≤ τ ⟨k + d₁.val, by omega⟩ := by
  intro d₂
  induction hd₂ : n + 1 - d₂.val using Nat.strong_induction_on generalizing d₂ with
  | h m ih =>
      intro d₁ hd21 heq
      set prev₂ := τ⁻¹ ⟨k + d₂.val, by omega⟩
      by_cases hp2 : k ≤ prev₂.val
      · have heq2 : exitUOfD τ hgt d₂ = exitUOfD τ hgt ⟨prev₂.val - k, by omega⟩ := by
          conv_lhs => unfold exitUOfD
          dsimp only
          exact dif_pos hp2
        have hgtp2 := hgt prev₂ hp2
        have htp2 : τ prev₂ = ⟨k + d₂.val, by omega⟩ := τ.apply_symm_apply _
        rw [htp2] at hgtp2
        have hp2_gt : d₂ < ⟨prev₂.val - k, by omega⟩ := by
          change d₂.val < prev₂.val - k
          have : k + d₂.val < prev₂.val := hgtp2
          omega
        rcases lt_trichotomy ⟨prev₂.val - k, by omega⟩ d₁ with h1 | h1 | h1
        · have hdec : n + 1 - (prev₂.val - k) < m := by
            have hlt_n : prev₂.val - k < n + 1 := by omega
            change d₂.val < prev₂.val - k at hp2_gt
            rw [← hd₂]
            omega
          obtain ⟨hk1, hle1⟩ := ih (n + 1 - (prev₂.val - k)) hdec
            ⟨prev₂.val - k, by omega⟩ rfl d₁ h1 (heq.trans heq2)
          refine ⟨hk1, le_trans ?_ hle1⟩
          exact Fin.mk_le_mk.mpr (by change d₂.val < prev₂.val - k at hp2_gt; dsimp; omega)
        · have hfin : (⟨k + d₁.val, by omega⟩ : Fin (n + k + 1)) = prev₂ := by
            ext
            have := congrArg Fin.val h1
            dsimp at this ⊢
            omega
          rw [hfin, htp2]
          exact ⟨by dsimp; omega, le_rfl⟩
        · obtain ⟨_, hle2⟩ := ih (n + 1 - d₁.val) (by omega) d₁ rfl
            ⟨prev₂.val - k, by omega⟩ h1 (heq.trans heq2).symm
          have hfin : (⟨k + (prev₂.val - k), by omega⟩ : Fin (n + k + 1)) = prev₂ :=
            Fin.ext (by dsimp; omega)
          rw [hfin, htp2] at hle2
          have hlt21 : (⟨k + d₂.val, by omega⟩ : Fin (n + k + 1)) < ⟨k + d₁.val, by omega⟩ := by
            change k + d₂.val < k + d₁.val
            omega
          exact absurd hle2 (not_le_of_gt hlt21)
      · have heq2 : exitUOfD τ hgt d₂ = ⟨prev₂.val, by omega⟩ := by
          conv_lhs => unfold exitUOfD
          dsimp only
          exact dif_neg hp2
        have hfin' : (⟨(exitUOfD τ hgt d₁).val, by omega⟩ : Fin (n + k + 1)) = prev₂ :=
          Fin.ext (by have hv := congrArg Fin.val (heq.trans heq2); dsimp at hv ⊢; exact hv)
        have htp2 : τ prev₂ = ⟨k + d₂.val, by omega⟩ := τ.apply_symm_apply _
        have hle := le_apply_exitUOfD τ hgt d₁
        rw [hfin', htp2] at hle
        change k + d₁.val ≤ k + d₂.val at hle
        omega

private def fibA {k j : ℕ} (α : Fin k → Fin j) (s : Fin j) : Finset (Fin k) :=
  Finset.univ.filter fun u => α u = s

private lemma fibA_nonempty {k j : ℕ} (α : SurjType (Fin k) (Fin j)) (s : Fin j) :
    (fibA α.1 s).Nonempty := by
  obtain ⟨u, hu⟩ := α.2 s
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

private def fibB {n j : ℕ} (β : Fin (n + 1) → Fin j) (r : Fin j) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun d => β d = r

private lemma fibB_nonempty {n j : ℕ} (β : SurjType (Fin (n + 1)) (Fin j)) (r : Fin j) :
    (fibB β.1 r).Nonempty := by
  obtain ⟨d, hd⟩ := β.2 r
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

private def EU_of {k j : ℕ} (α : SurjType (Fin k) (Fin j)) : Finset (Fin k) :=
  Finset.univ.image fun s : Fin j => (fibA α.1 s).max' (fibA_nonempty α s)

private def ED_of {n j : ℕ} (β : SurjType (Fin (n + 1)) (Fin j)) : Finset (Fin (n + 1)) :=
  Finset.univ.image fun r : Fin j => (fibB β.1 r).min' (fibB_nonempty β r)

private lemma EU_of_card {k j : ℕ} (α : SurjType (Fin k) (Fin j)) :
    (EU_of α).card = j := by
  unfold EU_of
  rw [Finset.card_image_of_injective]
  · simp
  · intro s₁ s₂ h
    dsimp only at h
    have hmem₁ := (fibA α.1 s₁).max'_mem (fibA_nonempty α s₁)
    have hmem₂ := (fibA α.1 s₂).max'_mem (fibA_nonempty α s₂)
    rw [h] at hmem₁
    have h1 := (Finset.mem_filter.mp hmem₁).2
    have h2 := (Finset.mem_filter.mp hmem₂).2
    exact h1.symm.trans h2

private lemma ED_of_card {n j : ℕ} (β : SurjType (Fin (n + 1)) (Fin j)) :
    (ED_of β).card = j := by
  unfold ED_of
  rw [Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h
    dsimp only at h
    have hmem₁ := (fibB β.1 r₁).min'_mem (fibB_nonempty β r₁)
    have hmem₂ := (fibB β.1 r₂).min'_mem (fibB_nonempty β r₂)
    rw [h] at hmem₁
    have h1 := (Finset.mem_filter.mp hmem₁).2
    have h2 := (Finset.mem_filter.mp hmem₂).2
    exact h1.symm.trans h2

private lemma filter_gt_min'_below_max' {ι : Type*} [LinearOrder ι]
    (S : Finset ι) {u : ι} (hu : u ∈ S) (ha : (S.filter (u < ·)).Nonempty) :
    let m := (S.filter (u < ·)).min' ha
    m ∈ S ∧ u < m ∧ ∃ hb : (S.filter (· < m)).Nonempty, (S.filter (· < m)).max' hb = u := by
  intro m
  have hm_mem : m ∈ S.filter (u < ·) := (S.filter (u < ·)).min'_mem ha
  have hmS : m ∈ S := (Finset.mem_filter.mp hm_mem).1
  have hum : u < m := (Finset.mem_filter.mp hm_mem).2
  have hb : (S.filter (· < m)).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, hum⟩⟩
  refine ⟨hmS, hum, hb, ?_⟩
  apply le_antisymm
  · have hmax_mem := (S.filter (· < m)).max'_mem hb
    have hmaxS := (Finset.mem_filter.mp hmax_mem).1
    have hmax_lt := (Finset.mem_filter.mp hmax_mem).2
    by_contra hgt
    have hgt' := lt_of_not_ge hgt
    have hm_le := (S.filter (u < ·)).min'_le _ (Finset.mem_filter.mpr ⟨hmaxS, hgt'⟩)
    exact absurd hmax_lt (not_lt_of_ge hm_le)
  · exact (S.filter (· < m)).le_max' u (Finset.mem_filter.mpr ⟨hu, hum⟩)

private lemma filter_lt_max'_above_min' {ι : Type*} [LinearOrder ι]
    (S : Finset ι) {v : ι} (hv : v ∈ S) (hb : (S.filter (· < v)).Nonempty) :
    let m := (S.filter (· < v)).max' hb
    m ∈ S ∧ m < v ∧ ∃ ha : (S.filter (m < ·)).Nonempty, (S.filter (m < ·)).min' ha = v := by
  intro m
  have hm_mem : m ∈ S.filter (· < v) := (S.filter (· < v)).max'_mem hb
  have hmS : m ∈ S := (Finset.mem_filter.mp hm_mem).1
  have hmv : m < v := (Finset.mem_filter.mp hm_mem).2
  have ha : (S.filter (m < ·)).Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hmv⟩⟩
  refine ⟨hmS, hmv, ha, ?_⟩
  apply le_antisymm
  · exact (S.filter (m < ·)).min'_le v (Finset.mem_filter.mpr ⟨hv, hmv⟩)
  · have hmin_mem := (S.filter (m < ·)).min'_mem ha
    have hminS := (Finset.mem_filter.mp hmin_mem).1
    have hm_min := (Finset.mem_filter.mp hmin_mem).2
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    have hle_max := (S.filter (· < v)).le_max' _ (Finset.mem_filter.mpr ⟨hminS, hlt'⟩)
    exact absurd hm_min (not_lt_of_ge hle_max)

private lemma finset_max'_congr {ι : Type*} [LinearOrder ι] {S₁ S₂ : Finset ι}
    (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : S₁.max' h₁ = S₂.max' h₂ := by
  subst hS; rfl

private lemma finset_min'_congr {ι : Type*} [LinearOrder ι] {S₁ S₂ : Finset ι}
    (hS : S₁ = S₂) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : S₁.min' h₁ = S₂.min' h₂ := by
  subst hS; rfl

private def permOfSurjFwd {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j))
    (eU : Fin j ≃o EU_of α) (eD : Fin j ≃o ED_of β)
    (i : Fin (n + k + 1)) : Fin (n + k + 1) :=
  if hi : i.val < k then
    let u : Fin k := ⟨i.val, hi⟩
    let s := α.1 u
    let above := (fibA α.1 s).filter (u < ·)
    if ha : above.Nonempty then
      ⟨(above.min' ha).val, by omega⟩
    else
      have hu_mem : u ∈ EU_of α := by
        refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
        apply le_antisymm
        · have hmax_mem := (fibA α.1 s).max'_mem (fibA_nonempty α s)
          by_contra hlt
          exact ha ⟨_, Finset.mem_filter.mpr ⟨hmax_mem, lt_of_not_ge hlt⟩⟩
        · exact (fibA α.1 s).le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
      let r := eU.symm ⟨u, hu_mem⟩
      ⟨k + ((fibB β.1 r).max' (fibB_nonempty β r)).val, by omega⟩
  else
    let d : Fin (n + 1) := ⟨i.val - k, by omega⟩
    let r := β.1 d
    let below := (fibB β.1 r).filter (· < d)
    if hb : below.Nonempty then
      ⟨k + (below.max' hb).val, by omega⟩
    else
      have hd_mem : d ∈ ED_of β := by
        refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩
        apply le_antisymm
        · exact (fibB β.1 r).min'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩)
        · have hmin_mem := (fibB β.1 r).min'_mem (fibB_nonempty β r)
          by_contra hlt
          exact hb ⟨_, Finset.mem_filter.mpr ⟨hmin_mem, lt_of_not_ge hlt⟩⟩
      let s := eD.symm ⟨d, hd_mem⟩
      ⟨((fibA α.1 s).min' (fibA_nonempty α s)).val, by omega⟩

private def permOfSurjBwd {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j))
    (eU : Fin j ≃o EU_of α) (eD : Fin j ≃o ED_of β)
    (i : Fin (n + k + 1)) : Fin (n + k + 1) :=
  if hi : i.val < k then
    let u : Fin k := ⟨i.val, hi⟩
    let s := α.1 u
    let below := (fibA α.1 s).filter (· < u)
    if hb : below.Nonempty then
      ⟨(below.max' hb).val, by omega⟩
    else
      ⟨k + (eD s).1.val, by omega⟩
  else
    let d : Fin (n + 1) := ⟨i.val - k, by omega⟩
    let r := β.1 d
    let above := (fibB β.1 r).filter (d < ·)
    if ha : above.Nonempty then
      ⟨k + (above.min' ha).val, by omega⟩
    else
      ⟨(eU r).1.val, by omega⟩

private def permOfSurjAux {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j))
    (eU : Fin j ≃o EU_of α) (eD : Fin j ≃o ED_of β) :
    Equiv.Perm (Fin (n + k + 1)) :=
  { toFun := permOfSurjFwd β α eU eD
    invFun := permOfSurjBwd β α eU eD
    left_inv := fun i => by
      by_cases hi : i.val < k
      · set u : Fin k := ⟨i.val, hi⟩
        set s := α.1 u
        have hu_mem : u ∈ fibA α.1 s := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        by_cases ha : ((fibA α.1 s).filter (u < ·)).Nonempty
        · have hfwd : permOfSurjFwd β α eU eD i =
              ⟨(((fibA α.1 s).filter (u < ·)).min' ha).val, by omega⟩ := by
            unfold permOfSurjFwd
            rw [dif_pos hi]
            exact dif_pos ha
          rw [hfwd]
          obtain ⟨hmS, _, hb, hmax⟩ := filter_gt_min'_below_max' (fibA α.1 s) hu_mem ha
          have hm_lt : (((fibA α.1 s).filter (u < ·)).min' ha).val < k := Fin.isLt _
          have hs_eq : α.1 (((fibA α.1 s).filter (u < ·)).min' ha) = s :=
            (Finset.mem_filter.mp hmS).2
          unfold permOfSurjBwd
          rw [dif_pos hm_lt]
          dsimp only
          have hb' : ((fibA α.1 (α.1 (((fibA α.1 s).filter (u < ·)).min' ha))).filter
              (· < ((fibA α.1 s).filter (u < ·)).min' ha)).Nonempty := by
            rwa [hs_eq]
          rw [dif_pos hb']
          ext
          dsimp
          rw [finset_max'_congr (by rw [hs_eq]) hb' hb, hmax]
        · have hu_mem_eu : u ∈ EU_of α := by
            refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, ?_⟩
            apply le_antisymm
            · have hmax_mem := (fibA α.1 s).max'_mem (fibA_nonempty α s)
              by_contra hlt
              exact ha ⟨_, Finset.mem_filter.mpr ⟨hmax_mem, lt_of_not_ge hlt⟩⟩
            · exact (fibA α.1 s).le_max' u hu_mem
          set r := eU.symm ⟨u, hu_mem_eu⟩
          set d₀ := (fibB β.1 r).max' (fibB_nonempty β r)
          have hfwd : permOfSurjFwd β α eU eD i = ⟨k + d₀.val, by omega⟩ := by
            unfold permOfSurjFwd
            rw [dif_pos hi]
            exact dif_neg ha
          rw [hfwd]
          have hnot_lt : ¬ (k + d₀.val < k) := by omega
          unfold permOfSurjBwd
          rw [dif_neg hnot_lt]
          dsimp only
          have hd₀_val : (⟨k + d₀.val - k, by omega⟩ : Fin (n + 1)) = d₀ := Fin.ext (by dsimp; omega)
          have hr_eq : β.1 ⟨k + d₀.val - k, by omega⟩ = r := by
            rw [hd₀_val]
            exact (Finset.mem_filter.mp ((fibB β.1 r).max'_mem (fibB_nonempty β r))).2
          have hna : ¬ ((fibB β.1 (β.1 ⟨k + d₀.val - k, by omega⟩)).filter
              (⟨k + d₀.val - k, by omega⟩ < ·)).Nonempty := by
            rw [hr_eq, hd₀_val]
            rintro ⟨w, hw⟩
            have hw' := Finset.mem_filter.mp hw
            have hle := (fibB β.1 r).le_max' w hw'.1
            exact absurd hw'.2 (not_lt_of_ge hle)
          rw [dif_neg hna]
          ext
          dsimp
          rw [hr_eq]
          dsimp [r]
          simp [u]
      · set d : Fin (n + 1) := ⟨i.val - k, by omega⟩
        set r := β.1 d
        have hd_mem : d ∈ fibB β.1 r := Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩
        by_cases hb : ((fibB β.1 r).filter (· < d)).Nonempty
        · have hfwd : permOfSurjFwd β α eU eD i =
              ⟨k + (((fibB β.1 r).filter (· < d)).max' hb).val, by omega⟩ := by
            unfold permOfSurjFwd
            rw [dif_neg hi]
            exact dif_pos hb
          rw [hfwd]
          obtain ⟨hmS, _, ha, hmin⟩ := filter_lt_max'_above_min' (fibB β.1 r) hd_mem hb
          set m := ((fibB β.1 r).filter (· < d)).max' hb
          have hnot_lt : ¬ (k + m.val < k) := by omega
          unfold permOfSurjBwd
          rw [dif_neg hnot_lt]
          dsimp only
          have hm_val : (⟨k + m.val - k, by omega⟩ : Fin (n + 1)) = m := Fin.ext (by dsimp; omega)
          have hr_eq : β.1 ⟨k + m.val - k, by omega⟩ = r := by
            rw [hm_val]
            exact (Finset.mem_filter.mp hmS).2
          have ha' : ((fibB β.1 (β.1 ⟨k + m.val - k, by omega⟩)).filter
              (⟨k + m.val - k, by omega⟩ < ·)).Nonempty := by
            rw [hr_eq, hm_val]
            exact ha
          rw [dif_pos ha']
          ext
          dsimp
          rw [finset_min'_congr (by rw [hr_eq, hm_val]) ha' ha, hmin]
          dsimp [d]
          omega
        · have hd_mem_ed : d ∈ ED_of β := by
            refine Finset.mem_image.mpr ⟨r, Finset.mem_univ r, ?_⟩
            apply le_antisymm
            · exact (fibB β.1 r).min'_le d hd_mem
            · have hmin_mem := (fibB β.1 r).min'_mem (fibB_nonempty β r)
              by_contra hlt
              exact hb ⟨_, Finset.mem_filter.mpr ⟨hmin_mem, lt_of_not_ge hlt⟩⟩
          set s := eD.symm ⟨d, hd_mem_ed⟩
          set u₀ := (fibA α.1 s).min' (fibA_nonempty α s)
          have hfwd : permOfSurjFwd β α eU eD i = ⟨u₀.val, by omega⟩ := by
            unfold permOfSurjFwd
            rw [dif_neg hi]
            exact dif_neg hb
          rw [hfwd]
          have hlt : u₀.val < k := Fin.isLt u₀
          unfold permOfSurjBwd
          rw [dif_pos hlt]
          dsimp only
          have hs_eq : α.1 u₀ = s :=
            (Finset.mem_filter.mp ((fibA α.1 s).min'_mem (fibA_nonempty α s))).2
          have hnb : ¬ ((fibA α.1 (α.1 u₀)).filter (· < u₀)).Nonempty := by
            rw [hs_eq]
            rintro ⟨w, hw⟩
            have hw' := Finset.mem_filter.mp hw
            have hle := (fibA α.1 s).min'_le w hw'.1
            exact absurd hw'.2 (not_lt_of_ge hle)
          rw [dif_neg hnb]
          ext
          dsimp
          rw [hs_eq]
          dsimp [s]
          simp only [OrderIso.apply_symm_apply]
          dsimp [d]
          omega
    right_inv := fun i => by
      by_cases hi : i.val < k
      · set u : Fin k := ⟨i.val, hi⟩
        set s := α.1 u
        have hu_mem : u ∈ fibA α.1 s := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
        by_cases hb : ((fibA α.1 s).filter (· < u)).Nonempty
        · have hbwd : permOfSurjBwd β α eU eD i =
              ⟨(((fibA α.1 s).filter (· < u)).max' hb).val, by omega⟩ := by
            unfold permOfSurjBwd
            rw [dif_pos hi]
            exact dif_pos hb
          rw [hbwd]
          obtain ⟨hmS, _, ha, hmin⟩ := filter_lt_max'_above_min' (fibA α.1 s) hu_mem hb
          have hm_lt : (((fibA α.1 s).filter (· < u)).max' hb).val < k := Fin.isLt _
          have hs_eq : α.1 (((fibA α.1 s).filter (· < u)).max' hb) = s :=
            (Finset.mem_filter.mp hmS).2
          unfold permOfSurjFwd
          rw [dif_pos hm_lt]
          dsimp only
          have ha' : ((fibA α.1 (α.1 (((fibA α.1 s).filter (· < u)).max' hb))).filter
              (((fibA α.1 s).filter (· < u)).max' hb < ·)).Nonempty := by
            rwa [hs_eq]
          rw [dif_pos ha']
          ext
          dsimp
          rw [finset_min'_congr (by rw [hs_eq]) ha' ha, hmin]
        · set d₀ : Fin (n + 1) := (eD s).1
          have hbwd : permOfSurjBwd β α eU eD i = ⟨k + d₀.val, by omega⟩ := by
            unfold permOfSurjBwd
            rw [dif_pos hi]
            exact dif_neg hb
          rw [hbwd]
          have hnot_lt : ¬ (k + d₀.val < k) := by omega
          unfold permOfSurjFwd
          rw [dif_neg hnot_lt]
          dsimp only
          have hd₀_val : (⟨k + d₀.val - k, by omega⟩ : Fin (n + 1)) = d₀ := Fin.ext (by dsimp; omega)
          have hd₀_ED : d₀ ∈ ED_of β := (eD s).2
          obtain ⟨r, -, hr_eq_d₀⟩ := Finset.mem_image.mp hd₀_ED
          have hr_eq : β.1 ⟨k + d₀.val - k, by omega⟩ = r := by
            rw [hd₀_val, ← hr_eq_d₀]
            exact (Finset.mem_filter.mp ((fibB β.1 r).min'_mem (fibB_nonempty β r))).2
          have hnb : ¬ ((fibB β.1 (β.1 ⟨k + d₀.val - k, by omega⟩)).filter
              (· < ⟨k + d₀.val - k, by omega⟩)).Nonempty := by
            rw [hr_eq, hd₀_val, ← hr_eq_d₀]
            rintro ⟨w, hw⟩
            have hw' := Finset.mem_filter.mp hw
            have hle := (fibB β.1 r).min'_le w hw'.1
            exact absurd hw'.2 (not_lt_of_ge hle)
          rw [dif_neg hnb]
          have hs_back : ∀ y : ED_of β, y.1 = d₀ → eD.symm y = s := fun y hy => by
            have hsub : y = eD s := Subtype.ext hy
            rw [hsub, OrderIso.symm_apply_apply]
          have hmin_congr : ∀ {s₁ s₂ : Fin j} (_ : s₁ = s₂)
              (h₁ : (fibA α.1 s₁).Nonempty) (h₂ : (fibA α.1 s₂).Nonempty),
              ((fibA α.1 s₁).min' h₁).val = ((fibA α.1 s₂).min' h₂).val := by
            intro s₁ s₂ hs _ _
            subst hs
            rfl
          ext
          dsimp
          refine (hmin_congr (hs_back _ hd₀_val) _ (fibA_nonempty α s)).trans ?_
          change ((fibA α.1 s).min' (fibA_nonempty α s)).val = u.val
          apply Fin.val_eq_of_eq
          apply le_antisymm
          · exact (fibA α.1 s).min'_le u hu_mem
          · have hmin_mem := (fibA α.1 s).min'_mem (fibA_nonempty α s)
            by_contra hlt
            exact hb ⟨_, Finset.mem_filter.mpr ⟨hmin_mem, lt_of_not_ge hlt⟩⟩
      · set d : Fin (n + 1) := ⟨i.val - k, by omega⟩
        set r := β.1 d
        have hd_mem : d ∈ fibB β.1 r := Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩
        by_cases ha : ((fibB β.1 r).filter (d < ·)).Nonempty
        · have hbwd : permOfSurjBwd β α eU eD i =
              ⟨k + (((fibB β.1 r).filter (d < ·)).min' ha).val, by omega⟩ := by
            unfold permOfSurjBwd
            rw [dif_neg hi]
            exact dif_pos ha
          rw [hbwd]
          obtain ⟨hmS, _, hb, hmax⟩ := filter_gt_min'_below_max' (fibB β.1 r) hd_mem ha
          set m := ((fibB β.1 r).filter (d < ·)).min' ha
          have hnot_lt : ¬ (k + m.val < k) := by omega
          unfold permOfSurjFwd
          rw [dif_neg hnot_lt]
          dsimp only
          have hm_val : (⟨k + m.val - k, by omega⟩ : Fin (n + 1)) = m := Fin.ext (by dsimp; omega)
          have hr_eq : β.1 ⟨k + m.val - k, by omega⟩ = r := by
            rw [hm_val]
            exact (Finset.mem_filter.mp hmS).2
          have hb' : ((fibB β.1 (β.1 ⟨k + m.val - k, by omega⟩)).filter
              (· < ⟨k + m.val - k, by omega⟩)).Nonempty := by
            rw [hr_eq, hm_val]
            exact hb
          rw [dif_pos hb']
          ext
          dsimp
          rw [finset_max'_congr (by rw [hr_eq, hm_val]) hb' hb, hmax]
          dsimp [d]
          omega
        · set u₀ : Fin k := (eU r).1
          have hbwd : permOfSurjBwd β α eU eD i = ⟨u₀.val, by omega⟩ := by
            unfold permOfSurjBwd
            rw [dif_neg hi]
            exact dif_neg ha
          rw [hbwd]
          have hlt : u₀.val < k := Fin.isLt u₀
          unfold permOfSurjFwd
          rw [dif_pos hlt]
          dsimp only
          have hu₀_EU : u₀ ∈ EU_of α := (eU r).2
          obtain ⟨s, -, hs_eq_u₀⟩ := Finset.mem_image.mp hu₀_EU
          have hs_eq : α.1 u₀ = s := by
            rw [← hs_eq_u₀]
            exact (Finset.mem_filter.mp ((fibA α.1 s).max'_mem (fibA_nonempty α s))).2
          have hna : ¬ ((fibA α.1 (α.1 u₀)).filter (u₀ < ·)).Nonempty := by
            rw [hs_eq, ← hs_eq_u₀]
            rintro ⟨w, hw⟩
            have hw' := Finset.mem_filter.mp hw
            have hle := (fibA α.1 s).le_max' w hw'.1
            exact absurd hw'.2 (not_lt_of_ge hle)
          rw [dif_neg hna]
          have hr_back : ∀ y : EU_of α, y.1 = u₀ → eU.symm y = r := fun y hy => by
            have hsub : y = eU r := Subtype.ext hy
            rw [hsub, OrderIso.symm_apply_apply]
          have hmax_congr : ∀ {r₁ r₂ : Fin j} (_ : r₁ = r₂)
              (h₁ : (fibB β.1 r₁).Nonempty) (h₂ : (fibB β.1 r₂).Nonempty),
              k + ((fibB β.1 r₁).max' h₁).val = k + ((fibB β.1 r₂).max' h₂).val := by
            intro r₁ r₂ hr _ _
            subst hr
            rfl
          ext
          dsimp
          refine (hmax_congr (hr_back _ rfl) _ (fibB_nonempty β r)).trans ?_
          have hd_max : (fibB β.1 r).max' (fibB_nonempty β r) = d := by
            apply le_antisymm
            · have hmax_mem := (fibB β.1 r).max'_mem (fibB_nonempty β r)
              by_contra hlt
              exact ha ⟨_, Finset.mem_filter.mpr ⟨hmax_mem, lt_of_not_ge hlt⟩⟩
            · exact (fibB β.1 r).le_max' d hd_mem
          rw [hd_max]
          dsimp [d]
          omega }

private abbrev permOfSurj {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j)) :
    Equiv.Perm (Fin (n + k + 1)) :=
  permOfSurjAux β α ((EU_of α).orderIsoOfFin (EU_of_card α)) ((ED_of β).orderIsoOfFin (ED_of_card β))

private lemma permOfSurj_mem_TSet {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j)) :
    permOfSurj β α ∈ TSet n k := by
  simp only [TSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i hik => ?_, fun i hki => ?_⟩
  · change i < (permOfSurj β α).1 i
    dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
    rw [dif_pos hik]
    split_ifs with ha
    · have hm := ((fibA α.1 (α.1 ⟨i.val, hik⟩)).filter (⟨i.val, hik⟩ < ·)).min'_mem ha
      exact (Finset.mem_filter.mp hm).2
    · exact Fin.mk_lt_mk.mpr (by omega)
  · change (permOfSurj β α).1 i < i
    have hnot : ¬ (i.val < k) := by omega
    dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
    rw [dif_neg hnot]
    split_ifs with hb
    · have hm := ((fibB β.1 (β.1 ⟨i.val - k, by omega⟩)).filter (· < ⟨i.val - k, by omega⟩)).max'_mem hb
      have hlt : (Finset.max' _ hb).val < i.val - k := (Finset.mem_filter.mp hm).2
      exact Fin.mk_lt_mk.mpr (by omega)
    · exact Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Fin.isLt _) hki)

private lemma permOfSurj_EU_ED {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j)) :
    EU (permOfSurj β α) = EU_of α ∧ ED (permOfSurj β α) = ED_of β := by
  constructor
  · ext u
    simp only [EU, Finset.mem_filter, Finset.mem_univ, true_and, EU_of, Finset.mem_image]
    change k ≤ ((permOfSurj β α).1 ⟨u.val, by omega⟩).val ↔
      ∃ s : Fin j, (fibA α.1 s).max' (fibA_nonempty α s) = u
    dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
    rw [dif_pos u.isLt]
    split_ifs with ha
    · constructor
      · intro hge
        change k ≤ (((fibA α.1 (α.1 u)).filter (u < ·)).min' ha).val at hge
        have hlt := Fin.isLt (((fibA α.1 (α.1 u)).filter (u < ·)).min' ha)
        omega
      · rintro ⟨s, hs⟩
        have hsu : s = α.1 u := by
          rw [← hs]
          exact ((Finset.mem_filter.mp ((fibA α.1 s).max'_mem (fibA_nonempty α s))).2).symm
        exfalso
        obtain ⟨w, hw⟩ := ha
        have hw' := Finset.mem_filter.mp hw
        rw [← hsu, ← hs] at hw'
        exact absurd hw'.2 (not_lt_of_ge ((fibA α.1 s).le_max' w hw'.1))
    · constructor
      · intro _
        refine ⟨α.1 u, ?_⟩
        apply le_antisymm
        · have hmax := (fibA α.1 (α.1 u)).max'_mem (fibA_nonempty α (α.1 u))
          by_contra hlt
          exact ha ⟨_, Finset.mem_filter.mpr ⟨hmax, lt_of_not_ge hlt⟩⟩
        · exact (fibA α.1 (α.1 u)).le_max' u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
      · intro _; dsimp; omega
  · ext d
    simp only [ED, Finset.mem_filter, Finset.mem_univ, true_and, ED_of, Finset.mem_image]
    have hnot : ¬ (k + d.val < k) := by omega
    change ((permOfSurj β α).1 ⟨k + d.val, by omega⟩).val < k ↔
      ∃ r : Fin j, (fibB β.1 r).min' (fibB_nonempty β r) = d
    dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
    rw [dif_neg hnot]
    have hd_val : (⟨k + d.val - k, by omega⟩ : Fin (n + 1)) = d := Fin.ext (by dsimp; omega)
    simp only [hd_val]
    split_ifs with hb
    · constructor
      · intro hlt; dsimp at hlt; omega
      · rintro ⟨r, hr⟩
        have hrd : r = β.1 d := by
          rw [← hr]
          exact ((Finset.mem_filter.mp ((fibB β.1 r).min'_mem (fibB_nonempty β r))).2).symm
        exfalso
        obtain ⟨w, hw⟩ := hb
        have hw' := Finset.mem_filter.mp hw
        rw [← hrd, ← hr] at hw'
        exact absurd hw'.2 (not_lt_of_ge ((fibB β.1 r).min'_le w hw'.1))
    · constructor
      · intro _
        refine ⟨β.1 d, ?_⟩
        apply le_antisymm
        · exact (fibB β.1 (β.1 d)).min'_le d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩)
        · have hmin := (fibB β.1 (β.1 d)).min'_mem (fibB_nonempty β (β.1 d))
          by_contra hlt
          exact hb ⟨_, Finset.mem_filter.mpr ⟨hmin, lt_of_not_ge hlt⟩⟩
      · intro _; exact Fin.isLt ((fibA α.1 _).min' (fibA_nonempty α _))

private lemma exitDOfU_permOfSurj {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < (permOfSurj β α) i) (u : Fin k) :
    exitDOfU (permOfSurj β α) hlt u =
      ((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).1 := by
  induction hu : u.val using Nat.strong_induction_on generalizing u with
  | h m ih =>
      unfold exitDOfU
      dsimp only
      set prev := (permOfSurj β α)⁻¹ ⟨u.val, by omega⟩
      have hprev_eq : prev = (permOfSurj β α).symm ⟨u.val, by omega⟩ := rfl
      change (if h : prev.val < k then exitDOfU (permOfSurj β α) hlt ⟨prev.val, h⟩
        else ⟨prev.val - k, by omega⟩) = _
      have hsymm : (permOfSurj β α).symm ⟨u.val, by omega⟩ =
          if hb : ((fibA α.1 (α.1 u)).filter (· < u)).Nonempty then
            ⟨(Finset.max' _ hb).val, by omega⟩
          else
            ⟨k + ((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).1.val, by omega⟩ := by
        dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
        exact dif_pos u.isLt
      by_cases hb : ((fibA α.1 (α.1 u)).filter (· < u)).Nonempty
      · simp only [dif_pos hb] at hsymm
        have hprev : prev = ⟨(Finset.max' _ hb).val, by omega⟩ := hprev_eq.trans hsymm
        have hlt_prev : prev.val < k := by rw [hprev]; exact Fin.isLt (Finset.max' _ hb)
        rw [dif_pos hlt_prev]
        have hmem := ((fibA α.1 (α.1 u)).filter (· < u)).max'_mem hb
        have hlt_u : ((fibA α.1 (α.1 u)).filter (· < u)).max' hb < u :=
          (Finset.mem_filter.mp hmem).2
        have hα_eq : α.1 (((fibA α.1 (α.1 u)).filter (· < u)).max' hb) = α.1 u :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        have hfin : (⟨prev.val, hlt_prev⟩ : Fin k) =
            ((fibA α.1 (α.1 u)).filter (· < u)).max' hb :=
          Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; exact hv)
        rw [hfin]
        have hih := ih _ (by rw [← hu]; exact hlt_u)
          (((fibA α.1 (α.1 u)).filter (· < u)).max' hb) rfl
        rw [hα_eq] at hih
        exact hih
      · simp only [dif_neg hb] at hsymm
        have hprev : prev = ⟨k + ((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).1.val, by omega⟩ :=
          hprev_eq.trans hsymm
        have hnot_lt : ¬ (prev.val < k) := by rw [hprev]; dsimp; omega
        rw [dif_neg hnot_lt]
        exact Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; omega)

private lemma exitUOfD_permOfSurj {n k j : ℕ}
    (β : SurjType (Fin (n + 1)) (Fin j)) (α : SurjType (Fin k) (Fin j))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → (permOfSurj β α) i < i) (d : Fin (n + 1)) :
    exitUOfD (permOfSurj β α) hgt d =
      ((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1 := by
  induction hd : n + 1 - d.val using Nat.strong_induction_on generalizing d with
  | h m ih =>
      unfold exitUOfD
      dsimp only
      set prev := (permOfSurj β α)⁻¹ ⟨k + d.val, by omega⟩
      have hprev_eq : prev = (permOfSurj β α).symm ⟨k + d.val, by omega⟩ := rfl
      change (if h : k ≤ prev.val then exitUOfD (permOfSurj β α) hgt ⟨prev.val - k, by omega⟩
        else ⟨prev.val, by omega⟩) = _
      have hsymm : (permOfSurj β α).symm ⟨k + d.val, by omega⟩ =
          if ha : ((fibB β.1 (β.1 d)).filter (d < ·)).Nonempty then
            ⟨k + (Finset.min' _ ha).val, by omega⟩
          else
            ⟨((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1.val, by omega⟩ := by
        change permOfSurjBwd β α ((EU_of α).orderIsoOfFin (EU_of_card α))
            ((ED_of β).orderIsoOfFin (ED_of_card β)) ⟨k + d.val, by omega⟩ = _
        unfold permOfSurjBwd
        dsimp only
        have hnot : ¬ (k + d.val < k) := by omega
        rw [dif_neg hnot]
        suffices hgen : ∀ d' : Fin (n + 1), d' = d →
            (if ha : ((fibB β.1 (β.1 d')).filter (d' < ·)).Nonempty then
              (⟨k + (Finset.min' _ ha).val, by omega⟩ : Fin (n + k + 1))
            else ⟨((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d')).1.val, by omega⟩) =
            (if ha : ((fibB β.1 (β.1 d)).filter (d < ·)).Nonempty then
              (⟨k + (Finset.min' _ ha).val, by omega⟩ : Fin (n + k + 1))
            else ⟨((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1.val, by omega⟩) from
          hgen ⟨k + d.val - k, by omega⟩ (Fin.ext (by dsimp; omega))
        rintro d' rfl
        rfl
      by_cases ha : ((fibB β.1 (β.1 d)).filter (d < ·)).Nonempty
      · simp only [dif_pos ha] at hsymm
        have hprev : prev = ⟨k + (Finset.min' _ ha).val, by omega⟩ := hprev_eq.trans hsymm
        have hle_prev : k ≤ prev.val := by rw [hprev]; dsimp; omega
        rw [dif_pos hle_prev]
        have hmem := ((fibB β.1 (β.1 d)).filter (d < ·)).min'_mem ha
        have hgt_d : d < ((fibB β.1 (β.1 d)).filter (d < ·)).min' ha :=
          (Finset.mem_filter.mp hmem).2
        have hβ_eq : β.1 (((fibB β.1 (β.1 d)).filter (d < ·)).min' ha) = β.1 d :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
        have hval : (⟨prev.val - k, by omega⟩ : Fin (n + 1)) =
            ((fibB β.1 (β.1 d)).filter (d < ·)).min' ha :=
          Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; omega)
        rw [hval]
        have hih := ih (n + 1 - (((fibB β.1 (β.1 d)).filter (d < ·)).min' ha).val) (by
          have : d.val < (((fibB β.1 (β.1 d)).filter (d < ·)).min' ha).val := hgt_d
          omega)
          (((fibB β.1 (β.1 d)).filter (d < ·)).min' ha) rfl
        rw [hβ_eq] at hih
        exact hih
      · simp only [dif_neg ha] at hsymm
        have hprev : prev = ⟨((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1.val, by omega⟩ :=
          hprev_eq.trans hsymm
        have hnot_le : ¬ (k ≤ prev.val) := by
          rw [hprev]
          exact Nat.not_le_of_lt (Fin.isLt ((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1)
        rw [dif_neg hnot_le]
        exact Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; exact hv)

private lemma orderIsoOfFin_symm_val_eq {ι : Type*} [LinearOrder ι]
    {S₁ S₂ : Finset ι} (hS : S₁ = S₂) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hc₁ : S₁.card = m₁) (hc₂ : S₂.card = m₂) {x : ι} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    ((S₁.orderIsoOfFin hc₁).symm ⟨x, hx₁⟩).val = ((S₂.orderIsoOfFin hc₂).symm ⟨x, hx₂⟩).val := by
  subst hS
  subst hm
  rfl

private abbrev toBeta {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hgt : ∀ i : Fin (n + k + 1), k ≤ i.val → τ i < i) :
    SurjType (Fin (n + 1)) (Fin (EU τ).card) :=
  let eU := (EU τ).orderIsoOfFin rfl
  ⟨fun d => eU.symm ⟨exitUOfD τ hgt d, exitUOfD_mem_EU τ hgt d⟩, fun r => by
    obtain ⟨d, hd⟩ := exitUOfD_surj τ hgt (eU r).2
    refine ⟨d, ?_⟩
    apply eU.injective
    apply Subtype.ext
    simpa using hd⟩

private abbrev toAlpha {n k : ℕ} (τ : Equiv.Perm (Fin (n + k + 1)))
    (hlt : ∀ i : Fin (n + k + 1), i.val < k → i < τ i) :
    SurjType (Fin k) (Fin (EU τ).card) :=
  let eD := (ED τ).orderIsoOfFin (EU_card_eq_ED_card τ).symm
  ⟨fun u => eD.symm ⟨exitDOfU τ hlt u, exitDOfU_mem_ED τ hlt u⟩, fun s => by
    obtain ⟨u, hu⟩ := exitDOfU_surj τ hlt (eD s).2
    refine ⟨u, ?_⟩
    apply eD.injective
    apply Subtype.ext
    simpa using hu⟩

private theorem TSet_card_eq_surj_sum (n k : ℕ) :
    (TSet n k).card = ∑ j ∈ Finset.range (n + 2), Surj (n + 1) j * Surj k j := by
  rw [← Fintype.card_coe (TSet n k)]
  have hrhs :
      (∑ j ∈ Finset.range (n + 2), Surj (n + 1) j * Surj k j) =
        Fintype.card (Σ j : Fin (n + 2),
          SurjType (Fin (n + 1)) (Fin j.1) × SurjType (Fin k) (Fin j.1)) := by
    rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_prod, surj_eq_card, surj_eq_card]
  rw [hrhs]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨τ, hτ⟩ =>
        have hτ' := (Finset.mem_filter.mp hτ).2
        have hj_le : (EU τ).card < n + 2 := by
          have hle : (ED τ).card ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
            Finset.card_le_univ _
          rw [Finset.card_univ, Fintype.card_fin, ← EU_card_eq_ED_card τ] at hle
          omega
        ⟨⟨(EU τ).card, hj_le⟩, (toBeta τ hτ'.2, toAlpha τ hτ'.1)⟩
      invFun := fun ⟨j, β, α⟩ => ⟨permOfSurj β α, permOfSurj_mem_TSet β α⟩
      left_inv := fun ⟨τ, hτ⟩ => by
        apply Subtype.ext
        apply Equiv.ext
        intro i
        dsimp only
        have hτ' := (Finset.mem_filter.mp hτ).2
        let hlt := hτ'.1
        let hgt := hτ'.2
        set j := (EU τ).card
        have hj_ed : (ED τ).card = j := (EU_card_eq_ED_card τ).symm
        set eU := (EU τ).orderIsoOfFin rfl
        set eD := (ED τ).orderIsoOfFin hj_ed
        set β := toBeta τ hτ'.2
        set α := toAlpha τ hτ'.1
        change (permOfSurj β α).1 i = τ i
        by_cases hi : i.val < k
        · set u : Fin k := ⟨i.val, hi⟩
          have hu_fin : (⟨u.val, by omega⟩ : Fin (n + k + 1)) = i := Fin.ext rfl
          dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
          rw [dif_pos hi]
          by_cases hu_eu : (τ i).val < k
          · set u' : Fin k := ⟨(τ i).val, hu_eu⟩
            have hlt_uu' : u < u' := hlt i hi
            have hex_eq : exitDOfU τ hlt u' = exitDOfU τ hlt u := by
              conv_lhs => unfold exitDOfU
              dsimp only
              have hfin : (⟨u'.val, by omega⟩ : Fin (n + k + 1)) = τ i := Fin.ext rfl
              have hprev : τ⁻¹ ⟨u'.val, by omega⟩ = i := by
                rw [hfin]
                exact τ.symm_apply_apply i
              have hlt_p : (τ⁻¹ ⟨u'.val, by omega⟩).val < k := by rw [hprev]; exact hi
              rw [dif_pos hlt_p]
              have hu_eq : (⟨(τ⁻¹ ⟨u'.val, by omega⟩).val, hlt_p⟩ : Fin k) = u :=
                Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; exact hv)
              rw [hu_eq]
            have hu'_mem : u' ∈ (fibA α.1 (α.1 u)).filter (u < ·) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u', ?_⟩, hlt_uu'⟩
              simp only [α]
              congr 1
              exact Subtype.ext hex_eq
            have ha : ((fibA α.1 (α.1 u)).filter (u < ·)).Nonempty := ⟨u', hu'_mem⟩
            rw [dif_pos ha]
            have hmin_eq : ((fibA α.1 (α.1 u)).filter (u < ·)).min' ha = u' := by
              apply le_antisymm
              · exact Finset.min'_le _ u' hu'_mem
              · have hm_mem := Finset.min'_mem _ ha
                have hm_f := Finset.mem_filter.mp hm_mem
                have hm_α : α.1 (Finset.min' _ ha) = α.1 u :=
                  (Finset.mem_filter.mp hm_f.1).2
                have hm_ex : exitDOfU τ hlt (Finset.min' _ ha) = exitDOfU τ hlt u := by
                  have := congrArg (fun x => (eD x).1) hm_α
                  simpa [α] using this
                obtain ⟨_, hle⟩ := exitDOfU_eq_step τ hlt (Finset.min' _ ha) u hm_f.2 hm_ex.symm
                exact hle
            ext
            dsimp
            rw [hmin_eq]
          · have hki : k ≤ (τ i).val := by omega
            have hna : ¬ ((fibA α.1 (α.1 u)).filter (u < ·)).Nonempty := by
              rintro ⟨w, hw⟩
              have hw' := Finset.mem_filter.mp hw
              have hw_α : α.1 w = α.1 u := (Finset.mem_filter.mp hw'.1).2
              have hw_ex : exitDOfU τ hlt w = exitDOfU τ hlt u := by
                have := congrArg (fun x => (eD x).1) hw_α
                simpa [α] using this
              obtain ⟨hlt_k, _⟩ := exitDOfU_eq_step τ hlt w u hw'.2 hw_ex.symm
              exact absurd hlt_k (by rw [hu_fin]; omega)
            rw [dif_neg hna]
            set d' : Fin (n + 1) := ⟨(τ i).val - k, by omega⟩
            have hd'_val : k + d'.val = (τ i).val := by dsimp [d']; omega
            have hEU_eq : EU_of α = EU τ := by
              ext w
              simp only [EU_of, Finset.mem_image, EU, Finset.mem_filter]
              constructor
              · rintro ⟨s, -, hs⟩
                set m := (fibA α.1 s).max' (fibA_nonempty α s)
                have hm_eq_w : m = w := hs
                by_contra hlt_k
                have hfin_mw : (⟨m.val, by omega⟩ : Fin (n + k + 1)) = ⟨w.val, by omega⟩ :=
                  Fin.ext (congrArg (fun x : Fin k => x.val) hm_eq_w)
                have hlt_k' : (τ ⟨m.val, by omega⟩).val < k := by
                  rw [hfin_mw]
                  exact Nat.lt_of_not_ge (fun hle => hlt_k ⟨Finset.mem_univ w, hle⟩)
                set m' : Fin k := ⟨(τ ⟨m.val, by omega⟩).val, hlt_k'⟩
                have hm_lt : m < m' := hlt ⟨m.val, by omega⟩ m.isLt
                have hm_ex : exitDOfU τ hlt m' = exitDOfU τ hlt m := by
                  conv_lhs => unfold exitDOfU
                  dsimp only
                  have hfin : (⟨m'.val, by omega⟩ : Fin (n + k + 1)) = τ ⟨m.val, by omega⟩ :=
                    Fin.ext rfl
                  have hprev : τ⁻¹ ⟨m'.val, by omega⟩ = ⟨m.val, by omega⟩ := by
                    rw [hfin]
                    exact τ.symm_apply_apply _
                  have hlt_p : (τ⁻¹ ⟨m'.val, by omega⟩).val < k := by
                    rw [hprev]; exact m.isLt
                  rw [dif_pos hlt_p]
                  have hm_eq : (⟨(τ⁻¹ ⟨m'.val, by omega⟩).val, hlt_p⟩ : Fin k) = m :=
                    Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; exact hv)
                  rw [hm_eq]
                have hm'_in : m' ∈ fibA α.1 s := by
                  simp only [fibA, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hm_s : α.1 m = s := by
                    have hmem := (fibA α.1 s).max'_mem (fibA_nonempty α s)
                    simp only [fibA, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                    exact hmem
                  rw [← hm_s]
                  simp only [α]
                  congr 1
                  exact Subtype.ext hm_ex
                exact absurd hm_lt (not_lt_of_ge ((fibA α.1 s).le_max' m' hm'_in))
              · intro hw
                refine ⟨α.1 w, Finset.mem_univ _, ?_⟩
                apply le_antisymm
                · have hm_mem := (fibA α.1 (α.1 w)).max'_mem (fibA_nonempty α (α.1 w))
                  have hm_α : α.1 ((fibA α.1 (α.1 w)).max' (fibA_nonempty α (α.1 w))) = α.1 w := by
                    simp only [fibA, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
                    exact hm_mem
                  by_contra hlt_w
                  have hw_lt : w < (fibA α.1 (α.1 w)).max' (fibA_nonempty α (α.1 w)) :=
                    lt_of_not_ge hlt_w
                  have hw_ex : exitDOfU τ hlt ((fibA α.1 (α.1 w)).max' (fibA_nonempty α (α.1 w))) =
                      exitDOfU τ hlt w := by
                    have := congrArg (fun x => (eD x).1) hm_α
                    simpa [α] using this
                  obtain ⟨hlt_k, _⟩ := exitDOfU_eq_step τ hlt _ w hw_lt hw_ex.symm
                  have hkw : k ≤ (τ ⟨w.val, by omega⟩).val := hw.2
                  omega
                · exact (fibA α.1 (α.1 w)).le_max' w
                    (by simp only [fibA, Finset.mem_filter, Finset.mem_univ, true_and])
            have hu_eu_of : u ∈ EU_of α := by
              rw [hEU_eq]
              simpa [EU, hu_fin] using hki
            have hr_eq : (((EU_of α).orderIsoOfFin (EU_of_card α)).symm ⟨u, hu_eu_of⟩).val =
                (eU.symm ⟨u, by simpa [EU, hu_fin] using hki⟩).val :=
              orderIsoOfFin_symm_val_eq hEU_eq rfl (EU_of_card α) rfl hu_eu_of _
            have hr_fin : ((EU_of α).orderIsoOfFin (EU_of_card α)).symm ⟨u, hu_eu_of⟩ =
                eU.symm ⟨u, by simpa [EU, hu_fin] using hki⟩ := Fin.ext hr_eq
            set r := eU.symm ⟨u, by simpa [EU, hu_fin] using hki⟩
            have hd'_mem : d' ∈ fibB β.1 r := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ d', ?_⟩
              have hex_d' : exitUOfD τ hgt d' = u := by
                unfold exitUOfD
                dsimp only
                have hfin : (⟨k + d'.val, by omega⟩ : Fin (n + k + 1)) = τ i := Fin.ext hd'_val
                have hprev : τ⁻¹ ⟨k + d'.val, by omega⟩ = i := by
                  rw [hfin]
                  exact τ.symm_apply_apply i
                have hnot : ¬ (k ≤ (τ⁻¹ ⟨k + d'.val, by omega⟩).val) := by
                  rw [hprev]; omega
                rw [dif_neg hnot]
                exact Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; exact hv)
              simp only [β, r]
              congr 1
              exact Subtype.ext hex_d'
            have hmax_eq : (fibB β.1 r).max' (fibB_nonempty β r) = d' := by
              apply le_antisymm
              · have hm_mem := (fibB β.1 r).max'_mem (fibB_nonempty β r)
                have hm_β : β.1 ((fibB β.1 r).max' (fibB_nonempty β r)) = r :=
                  (Finset.mem_filter.mp hm_mem).2
                have hm_ex : exitUOfD τ hgt ((fibB β.1 r).max' (fibB_nonempty β r)) = u := by
                  have := congrArg (fun x => (eU x).1) hm_β
                  simpa [β, r, eU] using this
                have hle := le_apply_exitUOfD τ hgt ((fibB β.1 r).max' (fibB_nonempty β r))
                have hfin_u :
                    (⟨(exitUOfD τ hgt ((fibB β.1 r).max' (fibB_nonempty β r))).val, by omega⟩ :
                      Fin (n + k + 1)) = i :=
                  Fin.ext (by dsimp; rw [hm_ex])
                rw [hfin_u] at hle
                change k + ((fibB β.1 r).max' (fibB_nonempty β r)).val ≤ (τ i).val at hle
                change ((fibB β.1 r).max' (fibB_nonempty β r)).val ≤ d'.val
                omega
              · exact (fibB β.1 r).le_max' d' hd'_mem
            have hmax_congr : ∀ {r₁ r₂ : Fin j} (_ : r₁ = r₂)
                (h₁ : (fibB β.1 r₁).Nonempty) (h₂ : (fibB β.1 r₂).Nonempty),
                ((fibB β.1 r₁).max' h₁).val = ((fibB β.1 r₂).max' h₂).val := by
              intro r₁ r₂ hr _ _; subst hr; rfl
            ext
            dsimp
            rw [hmax_congr hr_fin _ (fibB_nonempty β r), hmax_eq]
            exact hd'_val
        · set d : Fin (n + 1) := ⟨i.val - k, by omega⟩
          have hd_fin : (⟨k + d.val, by omega⟩ : Fin (n + k + 1)) = i :=
            Fin.ext (by dsimp [d]; omega)
          dsimp only [permOfSurj, permOfSurjAux, permOfSurjFwd, permOfSurjBwd]
          rw [dif_neg hi]
          by_cases hd_ed : k ≤ (τ i).val
          · set d' : Fin (n + 1) := ⟨(τ i).val - k, by omega⟩
            have hd'_val : k + d'.val = (τ i).val := by dsimp [d']; omega
            have hlt_dd' : d' < d := by
              have hlti := hgt i (by omega)
              have hlti' : (τ i).val < i.val := hlti
              change d'.val < d.val
              dsimp [d', d]
              omega
            have hex_eq : exitUOfD τ hgt d' = exitUOfD τ hgt d := by
              conv_lhs => unfold exitUOfD
              dsimp only
              have hfin : (⟨k + d'.val, by omega⟩ : Fin (n + k + 1)) = τ i := Fin.ext hd'_val
              have hprev : τ⁻¹ ⟨k + d'.val, by omega⟩ = i := by
                rw [hfin]
                exact τ.symm_apply_apply i
              have hle_p : k ≤ (τ⁻¹ ⟨k + d'.val, by omega⟩).val := by rw [hprev]; omega
              rw [dif_pos hle_p]
              have hd_eq : (⟨(τ⁻¹ ⟨k + d'.val, by omega⟩).val - k, by omega⟩ : Fin (n + 1)) = d :=
                Fin.ext (by have hv := congrArg Fin.val hprev; dsimp [d] at hv ⊢; omega)
              rw [hd_eq]
            have hd'_mem : d' ∈ (fibB β.1 (β.1 d)).filter (· < d) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d', ?_⟩, hlt_dd'⟩
              simp only [β]
              congr 1
              exact Subtype.ext hex_eq
            have hb : ((fibB β.1 (β.1 d)).filter (· < d)).Nonempty := ⟨d', hd'_mem⟩
            rw [dif_pos hb]
            have hmax_eq : ((fibB β.1 (β.1 d)).filter (· < d)).max' hb = d' := by
              apply le_antisymm
              · have hm_mem := Finset.max'_mem _ hb
                have hm_f := Finset.mem_filter.mp hm_mem
                have hm_β : β.1 (Finset.max' _ hb) = β.1 d :=
                  (Finset.mem_filter.mp hm_f.1).2
                have hm_ex : exitUOfD τ hgt (Finset.max' _ hb) = exitUOfD τ hgt d := by
                  have := congrArg (fun x => (eU x).1) hm_β
                  simpa [β] using this
                obtain ⟨_, hle⟩ := exitUOfD_eq_step τ hgt (Finset.max' _ hb) d hm_f.2 hm_ex.symm
                rw [hd_fin] at hle
                change k + (Finset.max' _ hb).val ≤ (τ i).val at hle
                change (Finset.max' _ hb).val ≤ d'.val
                omega
              · exact Finset.le_max' _ d' hd'_mem
            ext
            dsimp
            rw [hmax_eq]
            exact hd'_val
          · have hlt_k : (τ i).val < k := by omega
            have hnb : ¬ ((fibB β.1 (β.1 d)).filter (· < d)).Nonempty := by
              rintro ⟨w, hw⟩
              have hw' := Finset.mem_filter.mp hw
              have hw_β : β.1 w = β.1 d := (Finset.mem_filter.mp hw'.1).2
              have hw_ex : exitUOfD τ hgt w = exitUOfD τ hgt d := by
                have := congrArg (fun x => (eU x).1) hw_β
                simpa [β] using this
              obtain ⟨hge_k, _⟩ := exitUOfD_eq_step τ hgt w d hw'.2 hw_ex.symm
              rw [hd_fin] at hge_k
              omega
            rw [dif_neg hnb]
            set u' : Fin k := ⟨(τ i).val, hlt_k⟩
            have hED_eq : ED_of β = ED τ := by
              ext w
              simp only [ED_of, Finset.mem_image, ED, Finset.mem_filter]
              constructor
              · rintro ⟨r, -, hr⟩
                set m := (fibB β.1 r).min' (fibB_nonempty β r)
                have hm_eq_w : m = w := hr
                by_contra hge_k
                have hfin_mw : (⟨k + m.val, by omega⟩ : Fin (n + k + 1)) =
                    ⟨k + w.val, by omega⟩ :=
                  Fin.ext (by have := congrArg (fun x : Fin (n + 1) => x.val) hm_eq_w; dsimp; omega)
                have hge_k' : k ≤ (τ ⟨k + m.val, by omega⟩).val := by
                  rw [hfin_mw]
                  exact Nat.le_of_not_lt (fun hlt => hge_k ⟨Finset.mem_univ w, hlt⟩)
                set m' : Fin (n + 1) :=
                  ⟨(τ ⟨k + m.val, by omega⟩).val - k, by omega⟩
                have hm_gt : m' < m := by
                  have hltm := hgt ⟨k + m.val, by omega⟩ (by dsimp; omega)
                  have hltm' : (τ ⟨k + m.val, by omega⟩).val < k + m.val := hltm
                  change m'.val < m.val
                  dsimp [m']
                  omega
                have hm_ex : exitUOfD τ hgt m' = exitUOfD τ hgt m := by
                  conv_lhs => unfold exitUOfD
                  dsimp only
                  have hfin : (⟨k + m'.val, by omega⟩ : Fin (n + k + 1)) =
                      τ ⟨k + m.val, by omega⟩ := Fin.ext (by dsimp [m']; omega)
                  have hprev : τ⁻¹ ⟨k + m'.val, by omega⟩ = ⟨k + m.val, by omega⟩ := by
                    rw [hfin]
                    exact τ.symm_apply_apply _
                  have hle_p : k ≤ (τ⁻¹ ⟨k + m'.val, by omega⟩).val := by
                    rw [hprev]; dsimp; omega
                  rw [dif_pos hle_p]
                  have hm_eq : (⟨(τ⁻¹ ⟨k + m'.val, by omega⟩).val - k, by omega⟩ : Fin (n + 1)) =
                      m := Fin.ext (by have hv := congrArg Fin.val hprev; dsimp at hv ⊢; omega)
                  rw [hm_eq]
                have hm'_in : m' ∈ fibB β.1 r := by
                  simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and]
                  have hm_r : β.1 m = r := by
                    have hmem := (fibB β.1 r).min'_mem (fibB_nonempty β r)
                    simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                    exact hmem
                  rw [← hm_r]
                  simp only [β]
                  congr 1
                  exact Subtype.ext hm_ex
                exact absurd hm_gt (not_lt_of_ge ((fibB β.1 r).min'_le m' hm'_in))
              · intro hw
                refine ⟨β.1 w, Finset.mem_univ _, ?_⟩
                apply le_antisymm
                · exact (fibB β.1 (β.1 w)).min'_le w
                    (by simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and])
                · have hm_mem := (fibB β.1 (β.1 w)).min'_mem (fibB_nonempty β (β.1 w))
                  have hm_β : β.1 ((fibB β.1 (β.1 w)).min' (fibB_nonempty β (β.1 w))) = β.1 w := by
                    simp only [fibB, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
                    exact hm_mem
                  by_contra hgt_w
                  have hw_gt : (fibB β.1 (β.1 w)).min' (fibB_nonempty β (β.1 w)) < w :=
                    lt_of_not_ge hgt_w
                  have hw_ex : exitUOfD τ hgt ((fibB β.1 (β.1 w)).min' (fibB_nonempty β (β.1 w))) =
                      exitUOfD τ hgt w := by
                    have := congrArg (fun x => (eU x).1) hm_β
                    simpa [β] using this
                  obtain ⟨hge_k, _⟩ := exitUOfD_eq_step τ hgt _ w hw_gt hw_ex.symm
                  have hkw : (τ ⟨k + w.val, by omega⟩).val < k := hw.2
                  omega
            have hd_ed_of : d ∈ ED_of β := by
              rw [hED_eq]
              simpa [ED, hd_fin] using hlt_k
            have hs_eq : (((ED_of β).orderIsoOfFin (ED_of_card β)).symm ⟨d, hd_ed_of⟩).val =
                (eD.symm ⟨d, by simpa [ED, hd_fin] using hlt_k⟩).val :=
              orderIsoOfFin_symm_val_eq hED_eq rfl (ED_of_card β) hj_ed hd_ed_of _
            have hs_fin : ((ED_of β).orderIsoOfFin (ED_of_card β)).symm ⟨d, hd_ed_of⟩ =
                eD.symm ⟨d, by simpa [ED, hd_fin] using hlt_k⟩ := Fin.ext hs_eq
            set s := eD.symm ⟨d, by simpa [ED, hd_fin] using hlt_k⟩
            have hu'_mem : u' ∈ fibA α.1 s := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u', ?_⟩
              have hex_u' : exitDOfU τ hlt u' = d := by
                unfold exitDOfU
                dsimp only
                have hfin : (⟨u'.val, by omega⟩ : Fin (n + k + 1)) = τ i := Fin.ext rfl
                have hprev : τ⁻¹ ⟨u'.val, by omega⟩ = i := by
                  rw [hfin]
                  exact τ.symm_apply_apply i
                have hnot : ¬ ((τ⁻¹ ⟨u'.val, by omega⟩).val < k) := by rw [hprev]; exact hi
                rw [dif_neg hnot]
                exact Fin.ext (by have hv := congrArg Fin.val hprev; dsimp [d] at hv ⊢; omega)
              simp only [α, s]
              congr 1
              exact Subtype.ext hex_u'
            have hmin_eq : (fibA α.1 s).min' (fibA_nonempty α s) = u' := by
              apply le_antisymm
              · exact (fibA α.1 s).min'_le u' hu'_mem
              · have hm_mem := (fibA α.1 s).min'_mem (fibA_nonempty α s)
                have hm_α : α.1 ((fibA α.1 s).min' (fibA_nonempty α s)) = s :=
                  (Finset.mem_filter.mp hm_mem).2
                have hm_ex : exitDOfU τ hlt ((fibA α.1 s).min' (fibA_nonempty α s)) = d := by
                  have := congrArg (fun x => (eD x).1) hm_α
                  simpa [α, s, eD] using this
                have hle := apply_exitDOfU_le τ hlt ((fibA α.1 s).min' (fibA_nonempty α s))
                have hfin_d :
                    (⟨k + (exitDOfU τ hlt ((fibA α.1 s).min' (fibA_nonempty α s))).val, by omega⟩ :
                      Fin (n + k + 1)) = i :=
                  Fin.ext (by dsimp; rw [hm_ex]; exact congrArg Fin.val hd_fin)
                rw [hfin_d] at hle
                exact hle
            have hmin_congr : ∀ {s₁ s₂ : Fin j} (_ : s₁ = s₂)
                (h₁ : (fibA α.1 s₁).Nonempty) (h₂ : (fibA α.1 s₂).Nonempty),
                ((fibA α.1 s₁).min' h₁).val = ((fibA α.1 s₂).min' h₂).val := by
              intro s₁ s₂ hs _ _; subst hs; rfl
            ext
            dsimp
            rw [hmin_congr hs_fin _ (fibA_nonempty α s), hmin_eq]
      right_inv := fun ⟨j, β, α⟩ => by
        obtain ⟨hEU, hED⟩ := permOfSurj_EU_ED β α
        have hj_eq : (EU (permOfSurj β α)).card = j.1 := by
          rw [hEU, EU_of_card]
        have hj_fin : (⟨(EU (permOfSurj β α)).card, by omega⟩ : Fin (n + 2)) = j :=
          Fin.ext hj_eq
        refine sigma_surj_ext hj_fin ?_
        have hpair :
            ∀ {j₁ j₂ : Fin (n + 2)} (hj : j₁ = j₂)
              (p₁ : SurjType (Fin (n + 1)) (Fin j₁.1) × SurjType (Fin k) (Fin j₁.1))
              (p₂ : SurjType (Fin (n + 1)) (Fin j₂.1) × SurjType (Fin k) (Fin j₂.1)),
              (∀ d, (p₁.1.1 d).val = (p₂.1.1 d).val) →
              (∀ u, (p₁.2.1 u).val = (p₂.2.1 u).val) → HEq p₁ p₂ := by
          intro j₁ j₂ hj p₁ p₂ h1 h2
          subst hj
          refine heq_of_eq ?_
          ext x
          · exact h1 x
          · exact h2 x
        refine hpair hj_fin _ _ (fun d => ?_) (fun u => ?_)
        · dsimp only
          have hmem := permOfSurj_mem_TSet β α
          have hgt := (Finset.mem_filter.mp hmem).2.2
          have hex : exitUOfD (permOfSurj β α) hgt d =
              ((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1 :=
            exitUOfD_permOfSurj β α hgt d
          have hval :
              (((EU (permOfSurj β α)).orderIsoOfFin rfl).symm
                ⟨exitUOfD (permOfSurj β α) hgt d, exitUOfD_mem_EU _ hgt d⟩).val =
              (((EU_of α).orderIsoOfFin (EU_of_card α)).symm
                ⟨((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).1,
                  ((EU_of α).orderIsoOfFin (EU_of_card α) (β.1 d)).2⟩).val := by
            rw [orderIsoOfFin_symm_val_eq hEU hj_eq rfl (EU_of_card α) _
              (hEU ▸ exitUOfD_mem_EU _ hgt d)]
            congr 2
            exact Subtype.ext hex
          rw [hval, OrderIso.symm_apply_apply]
        · dsimp only
          have hmem := permOfSurj_mem_TSet β α
          have hlt := (Finset.mem_filter.mp hmem).2.1
          have hex : exitDOfU (permOfSurj β α) hlt u =
              ((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).1 :=
            exitDOfU_permOfSurj β α hlt u
          have hj_ed : (ED (permOfSurj β α)).card = (EU (permOfSurj β α)).card :=
            (EU_card_eq_ED_card (permOfSurj β α)).symm
          have hval :
              (((ED (permOfSurj β α)).orderIsoOfFin hj_ed).symm
                ⟨exitDOfU (permOfSurj β α) hlt u, exitDOfU_mem_ED _ hlt u⟩).val =
              (((ED_of β).orderIsoOfFin (ED_of_card β)).symm
                ⟨((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).1,
                  ((ED_of β).orderIsoOfFin (ED_of_card β) (α.1 u)).2⟩).val := by
            rw [orderIsoOfFin_symm_val_eq hED hj_eq hj_ed (ED_of_card β) _
              (hED ▸ exitDOfU_mem_ED _ hlt u)]
            congr 2
            exact Subtype.ext hex
          rw [hval, OrderIso.symm_apply_apply] }

end OMA.P_oeis_a136301

open OMA.P_oeis_a136301 in
theorem OMA.solution : type_of% @OMA.S_oeis_a136301.main := by
  intro n k hk
  rw [H_eq_TSet_card n k hk, TSet_card_eq_surj_sum n k, A_eq_surj_sum (n + 1) k]
