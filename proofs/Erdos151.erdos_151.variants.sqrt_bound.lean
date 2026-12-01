import FormalConjectures.ErdosProblems.«151»

/-! The square-root bound for clique transversals. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  let key (s : Finset (Fin n)) (hs : n.sqrt ≤ #s) (ht : G.IsCliqueTransversal sᶜ) :
      G.cliqueTransversalNumber ≤ n - n.sqrt :=
    calc G.cliqueTransversalNumber ≤ #sᶜ := csInf_le' ⟨sᶜ, ht, rfl⟩
      _ ≤ _ := by rw [card_compl, Fintype.card_fin]; omega
  by_cases h : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · have ⟨v, hv⟩ := h
    refine key _ hv fun t ht => by_contra fun hm => ?_
    simp at hm
    exact G.irrefl (hm v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => hm w hw)
      (subset_insert v t) (by simp)))
  · push Not at h
    have ⟨s, hs⟩ := G.maximumIndepSet_exists
    refine key s (by
      have := (card_le_card (s := univ) fun w _ => by
        by_contra hw; simp at hw
        exact (hw w ((hs.isMaximalIndepSet s).2 (Set.Pairwise.insert hs.isIndepSet fun v hv _ =>
          ⟨fun h' => (hw v hv).2 h'.symm, (hw v hv).2⟩) (by simp) (by simp))).1 rfl).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (h v))
      simp at this; nlinarith [Nat.sqrt_le n]) fun t ht => ?_
    simp
    by_contra! h
    have ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 ht.2
    exact hs.isIndepSet (h a ha) (h b hb) hab (ht.1.1 ha hb hab)
