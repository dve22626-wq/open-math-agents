import OMAStatements.S_mo_507754

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  classical
  let m := Monoid.exponent G
  have hm : 0 < m := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  let emb : G ↪ F := ⟨fun g => g.val.val, fun x y h => Subtype.ext (Units.ext h)⟩
  let roots := (nthRoots m (1 : F)).toFinset
  have hsub : Finset.univ.map emb ⊆ roots := by
    intro x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (mem_nthRoots hm).mpr
    exact congrArg (fun t : G => t.val.val) (Monoid.pow_exponent_eq_one g)
  have hbound : Fintype.card G ≤ m := calc
    Fintype.card G = (Finset.univ.map emb).card := by simp
    _ ≤ roots.card := Finset.card_le_card hsub
    _ ≤ _ := Multiset.toFinset_card_le _
    _ ≤ m := card_nthRoots _ _
  have heq : m = Fintype.card G :=
    Nat.le_antisymm (Nat.le_of_dvd Fintype.card_pos Group.exponent_dvd_card) hbound
  obtain ⟨t, ht⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := G))
  have ht' : orderOf t = Fintype.card G := ht.trans heq
  refine ⟨t, ht', fun i => ?_⟩
  split_ifs with hi
  · have hall (g : G) : g.val.val ^ i = (1 : F) := by
      exact congrArg (fun t : G => t.val.val)
        (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_card (x := g)).trans hi))
    simp [hall]
  · have hn : t.val.val ^ i ≠ (1 : F) := by
      intro h
      have hti : t ^ i = 1 := Subtype.ext (Units.ext h)
      exact hi (ht' ▸ (orderOf_dvd_of_pow_eq_one hti))
    let S : F := ∑ g : G, g.val.val ^ i
    have hinv : t.val.val ^ i * S = S := by
      calc
        t.val.val ^ i * S = ∑ g : G, ((t*g).val.val : F) ^ i := by
          simp [S, Finset.mul_sum, mul_pow]
        _ = S := Equiv.sum_comp (Equiv.mulLeft t) (fun g : G => g.val.val ^ i)
    change S = 0
    exact (mul_eq_zero.mp (show (t.val.val ^ i - 1) * S = 0 by linear_combination hinv)).resolve_left
      (sub_ne_zero.mpr hn)
