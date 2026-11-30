import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1

-- Step opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H1: hypothesis H1 of reduction opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1

/-! F is empty. With no directed cycles of length 1, 2, 3 and no non-adjacent pair, the arc relation is irreflexive, asymmetric, total and transitive (a non-transitive triple would close a 3-cycle), so along any directed cycle c 0 has an arc to every later vertex, and the closing arc gives a loop or a digon. -/

namespace OMA.H1Aux
open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

theorem noLoop {V : Type} (G : Digraph V)
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) (v : V) :
    ¬ G.Adj v v := by
  intro hv
  apply h 1 (fun _ => v) (by norm_num)
  refine ⟨le_refl _, ?_, ?_⟩
  · intro i j _
    exact Subsingleton.elim i j
  · intro _
    exact hv

theorem asymm {V : Type} (G : Digraph V)
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) (a b : V)
    (hab : G.Adj a b) (hba : G.Adj b a) : False := by
  have hne : a ≠ b := by
    rintro rfl
    exact noLoop G h a hab
  apply h 2 ![a, b] (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact hne hij
    · exact hne hij.symm
  · intro i
    fin_cases i <;> simp <;> assumption

theorem compl {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (h0 : orderedNonEdges G = 0) (a b : V) (hab : a ≠ b) : G.Adj a b ∨ G.Adj b a := by
  unfold orderedNonEdges at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have := h0 (Finset.mem_univ (a, b))
  by_contra hc
  exact this ⟨hab, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩

theorem trans {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (h0 : orderedNonEdges G = 0) (a b d : V) (hab : G.Adj a b) (hbd : G.Adj b d) :
    G.Adj a d := by
  have hab' : a ≠ b := by
    rintro rfl
    exact noLoop G h a hab
  have hbd' : b ≠ d := by
    rintro rfl
    exact noLoop G h b hbd
  have had' : a ≠ d := by
    rintro rfl
    exact asymm G h a b hab hbd
  rcases compl G h0 a d had' with hh | hda
  · exact hh
  · exfalso
    apply h 3 ![a, b, d] (by norm_num)
    refine ⟨by norm_num, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hab' hij
      · exact had' hij
      · exact hab' hij.symm
      · exact hbd' hij
      · exact had' hij.symm
      · exact hbd' hij.symm
    · intro i
      fin_cases i <;> simp <;> assumption

theorem noCycle {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (h : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c)
    (h0 : orderedNonEdges G = 0) (m : ℕ) (c : Fin m → V) : ¬ IsDirectedCycle G c := by
  rintro ⟨hm, _, hstep⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have step : ∀ (k : ℕ) (hk : k + 1 < n + 1),
      G.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, hk⟩) := by
    intro k hk
    have hs := hstep ⟨k, by omega⟩
    have e : finRotate (n + 1) ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
      ext
      rw [coe_finRotate_of_ne_last]
      intro hl
      rw [Fin.ext_iff, Fin.val_last] at hl
      simp at hl
      omega
    rwa [e] at hs
  have path : ∀ (k : ℕ) (hk : k + 1 < n + 1), G.Adj (c 0) (c ⟨k + 1, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact step 0 hk
    | succ k ih =>
      intro hk
      exact trans G h h0 _ _ _ (ih (by omega)) (step (k + 1) hk)
  have hback := hstep (Fin.last n)
  rw [finRotate_last] at hback
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact noLoop G h (c 0) hback
  · have hp := path (n - 1) (by omega)
    have e : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext
      simp
      omega
    rw [e] at hp
    exact asymm G h _ _ hp hback

theorem ofDelete {V : Type} (G : Digraph V) (m : ℕ) (c : Fin m → V)
    (hc : IsDirectedCycle (deleteArcs G ∅) c) : IsDirectedCycle G c :=
  ⟨hc.1, hc.2.1, fun i => (hc.2.2 i).1⟩

end OMA.H1Aux

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H1 := by
  intro V _ _ G _ hcyc h0
  refine ⟨∅, by simp, ?_, by simp⟩
  intro m c hc
  exact OMA.H1Aux.noCycle G hcyc h0 m c (OMA.H1Aux.ofDelete G m c hc)
