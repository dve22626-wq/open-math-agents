import FormalConjectures.WrittenOnTheWallII.GraphConjecture91
-- Original refutation by @Deldor14, with an earlier refactor by @MMexicann.
-- The twelve-vertex counterexample is from @thatoneguy006.

open SimpleGraph Finset

universe u

namespace OMA.Sq
abbrev V := ULift.{u} (Fin 12)
def edges : List (Fin 12 × Fin 12) :=
  [(0,1),(1,2),(2,3),(3,0),(3,4),(4,5),(5,6),(6,7),(7,4),(7,8),(8,9),(8,10),(8,11),(9,10),(9,11),(10,11)]
def graph : SimpleGraph V.{u} where
  Adj x y := (x.down, y.down) ∈ edges ∨ (y.down, x.down) ∈ edges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by decide⟩
instance : DecidableRel graph.{u}.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
def ten : Finset V.{u} := univ.filter fun v => v.down.val < 10
def sq (k : Fin 2) (i : Fin 4) : V.{u} := ⟨![![0,1,2,3], ![4,5,6,7]] k i⟩
def blk (k : Fin 3) : Finset V.{u} :=
  (![({0,1,2,3} : Finset (Fin 12)), {4,5,6,7}, {8,9,10,11}] k).map Equiv.ulift.symm.toEmbedding
def wt (v : V.{u}) : ℕ := ![2,2,2,3,3,2,2,3,2,1,1,1] v.down

lemma hconn : graph.{u}.Connected := by
  have st : ∀ i : Fin 11, graph.{0}.Adj ⟨i.castSucc⟩ ⟨i.succ⟩ := by decide
  have rc (i : Fin 12) : graph.{u}.Reachable ⟨0⟩ ⟨i⟩ := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (show graph.{u}.Adj _ _ from st i).reachable
  exact ⟨fun x y => (rc x.down).symm.trans (rc y.down)⟩

lemma hbip : 10 ≤ b graph.{u} := by
  have hb : (graph.induce (ten.{u} : Set V)).IsBipartite :=
    (induce_isBipartite_iff_exists_coloring graph ten).mpr ⟨fun v => Fin.ofNat 2 v.down.val, by decide⟩
  have h : 10 ≤ graph.{u}.largestInducedBipartiteSubgraphSize :=
    le_csSup ⟨12, fun _ ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩ ⟨ten, hb, by decide⟩
  unfold b; exact_mod_cast h

lemma havg : l graph.{u} ≤ 2 := by
  have bd (v : V.{u}) : indepNeighborsCard graph v ≤ wt v := by
    unfold indepNeighborsCard; rw [indep_num_eq_computable]
    exact (by decide : ∀ w : V, (graph.induce (graph.neighborSet w)).computable_indep_num ≤ wt w) v
  have hs : (↑(∑ v : V.{u}, indepNeighborsCard graph v) : ℝ) ≤ 24 := by
    exact_mod_cast (sum_le_sum fun v _ => bd v).trans (by decide)
  unfold l averageIndepNeighbors indepNeighbors; rw [← Nat.cast_sum]
  change (↑(∑ v : V.{u}, indepNeighborsCard graph v) : ℝ) / 12 ≤ 2; linarith

lemma hfor : graph.{u}.largestInducedForestSize ≤ 8 := csSup_le' fun k ⟨s, hs, hsk⟩ => by
  subst hsk
  have nocyc {n : ℕ} (hn : 3 ≤ n) (f : Fin n → V.{u}) (hf : Function.Injective f)
      (he : ∀ i j, (cycleGraph n).Adj i j → graph.Adj (f i) (f j))
      (hm : ∀ i, f i ∈ s) : False :=
    isAcyclic_iff_free_cycleGraph.mp hs _ hn
      ⟨⟨⟨fun i => ⟨f i, hm i⟩, fun h => he _ _ h⟩, fun _ _ h => hf (congrArg Subtype.val h)⟩⟩
  let pc (j : Fin 3) := s ∩ blk j
  have sqC (k : Fin 2) : (pc k.castSucc).card ≤ 3 := by
    by_contra! h
    have e : pc k.castSucc = blk k.castSucc := eq_of_subset_of_card_le inter_subset_right
      (by rw [(by decide : ∀ k : Fin 2, (blk k.castSucc : Finset V.{u}).card = 4) k]; exact h)
    have hmem : ∀ i, sq k i ∈ (blk k.castSucc : Finset V.{u}) := by fin_cases k <;> decide
    refine nocyc (by decide) (sq k) ?_ ?_ fun i => (mem_inter.mp (e.symm ▸ hmem i)).1
    all_goals fin_cases k <;> decide +kernel
  have h2 : (pc 2).card ≤ 2 := by
    by_contra! h
    obtain ⟨r, hr, hr3⟩ := exists_subset_card_eq h
    let e := (equivFinOfCardEq hr3).symm
    let f : Fin 3 ↪ V.{u} := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hin (i : Fin 3) : f i ∈ pc 2 := hr (e i).property
    have hadj : ∀ x ∈ (blk 2 : Finset V.{u}), ∀ y ∈ blk 2, x ≠ y → graph.Adj x y := by decide
    exact nocyc (by decide) f f.injective
      (fun i j h => hadj _ (mem_inter.mp (hin i)).2 _ (mem_inter.mp (hin j)).2 (f.injective.ne h.ne))
      fun i => (mem_inter.mp (hin i)).1
  have ht : s ⊆ pc 0 ∪ pc 1 ∪ pc 2 := fun x hx => by
    simpa [pc, hx, or_assoc] using (by decide : ∀ x : V.{u}, x ∈ blk 0 ∨ x ∈ blk 1 ∨ x ∈ blk 2) x
  have : (pc 0).card ≤ 3 := sqC 0; have : (pc 1).card ≤ 3 := sqC 1
  have := card_le_card ht; have := card_union_le (pc 0) (pc 1)
  have := card_union_le (pc 0 ∪ pc 1) (pc 2); omega

end OMA.Sq

open OMA.Sq in
theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture91.conjecture91 := by
  intro allG
  have claim := allG graph hconn
  have hc : (⌈l graph⌉ : ℝ) ≤ 2 := by exact_mod_cast Int.ceil_le.mpr (by simpa using havg)
  have hf : (graph.largestInducedForestSize : ℝ) ≤ 8 := by exact_mod_cast hfor
  have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg graph.largestInducedForestSize : (0 : ℝ) ≤ _)
  linarith [hbip]
