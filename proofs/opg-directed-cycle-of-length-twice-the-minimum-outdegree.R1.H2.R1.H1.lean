import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1
import Mathlib

/-!
# Proof of opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1.H1
-/

namespace OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

theorem solution_aux :
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 := by
  intro V _ _ G _ k hO _ hk hk1
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · refine ⟨fun _ => Classical.arbitrary V, fun a b _ => by ext; omega, ?_⟩
    intro i
    exact Fin.elim0 i
  · have hex : ∀ v : V, ∃ w : V, G.Adj v w := by
      intro v
      have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card :=
        lt_of_lt_of_le Nat.zero_lt_one (hk v)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    let v₀ : V := Classical.arbitrary V
    obtain ⟨v₁, h01⟩ := hex v₀
    obtain ⟨v₂, h12⟩ := hex v₁
    have hne01 : v₀ ≠ v₁ := fun h => hO v₀ v₀ (h ▸ h01) (h ▸ h01)
    have hne12 : v₁ ≠ v₂ := fun h => hO v₁ v₁ (h ▸ h12) (h ▸ h12)
    have hne02 : v₀ ≠ v₂ := fun h => hO v₀ v₁ h01 (h ▸ h12)
    refine ⟨![v₀, v₁, v₂], ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro i
      fin_cases i
      · exact h01
      · exact h12

end OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 :=
  OMA.P_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1_H1.solution_aux
