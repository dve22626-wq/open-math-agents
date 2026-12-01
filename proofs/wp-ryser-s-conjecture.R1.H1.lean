import OMAReductions.R_wp_ryser_s_conjecture_R1

-- Step wp-ryser-s-conjecture.R1.H1: hypothesis H1 of reduction wp-ryser-s-conjecture.R1

/-! Take M = H (a matching by hypothesis) and T = the part-0 vertex of each edge: T meets every edge and |T| <= |H| <= (r-1)|H|. -/

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R1.H1 := by
  intro r hr V _ _ part H hpart hdisj
  classical
  let i0 : Fin r := ⟨0, by omega⟩
  refine ⟨H.biUnion (fun e => e.filter (fun v => part v = i0)), ?_, H, subset_rfl, hdisj, ?_⟩
  · intro e he
    obtain ⟨v, ⟨hv, hpv⟩, _⟩ := hpart e he i0
    exact ⟨v, Finset.mem_inter.2 ⟨hv, Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hv, hpv⟩⟩⟩⟩
  · calc (H.biUnion (fun e => e.filter (fun v => part v = i0))).card
        ≤ ∑ e ∈ H, (e.filter (fun v => part v = i0)).card := Finset.card_biUnion_le
      _ = ∑ e ∈ H, 1 := by
          apply Finset.sum_congr rfl
          intro e he
          obtain ⟨v, ⟨hv, hpv⟩, huniq⟩ := hpart e he i0
          rw [Finset.card_eq_one]
          refine ⟨v, ?_⟩
          ext w
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hw, hpw⟩; exact huniq w ⟨hw, hpw⟩
          · rintro rfl; exact ⟨hv, hpv⟩
      _ = H.card := by simp
      _ ≤ (r - 1) * H.card := Nat.le_mul_of_pos_left _ (by omega)
