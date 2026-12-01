import OMAStatements.S_mo_103383

open OMA.S_mo_103383

theorem OMA.solution : type_of% @OMA.S_mo_103383.main := by
  intro d x N hN
  have hR : (0 : ℝ) < N := by exact_mod_cast hN
  let v (k : ℕ) (i : Fin d) := Int.fract ((k : ℝ) * x i) * N
  have vnon (k i) : 0 ≤ v k i := mul_nonneg (Int.fract_nonneg _) hR.le
  have vlt (k i) : v k i < N := mul_lt_of_lt_one_left hR (Int.fract_lt_one _)
  let box (k : Fin (N^d + 1)) (i : Fin d) : Fin N :=
    ⟨⌊v k i⌋₊, (Nat.floor_lt (vnon k i)).mpr (vlt k i)⟩
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp only [Fintype.card_fun, Fintype.card_fin]; omega)
  obtain ⟨k, l, hkl, hbox⟩ : ∃ k l : Fin (N^d+1), k < l ∧ box k = box l := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  let q := l.val - k.val
  have hl : l.val ≤ N^d := by have := l.isLt; omega
  have hkn : k.val < l.val := hkl
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [q]; omega,
    le_trans (Nat.sub_le _ _) hl⟩, ?_⟩⟩
  intro i
  have hc := congrArg Fin.val (congrFun hbox i)
  change ⌊v k i⌋₊ = ⌊v l i⌋₊ at hc
  have he : ⌊v l i⌋ = ⌊v k i⌋ := by
    have hh : (⌊v l i⌋₊ : ℤ) = (⌊v k i⌋₊ : ℤ) := by exact_mod_cast hc.symm
    rwa [Int.natCast_floor_eq_floor (vnon l i), Int.natCast_floor_eq_floor (vnon k i)] at hh
  have hd := Int.abs_sub_lt_one_of_floor_eq_floor he
  let z := ⌊(l.val : ℝ) * x i⌋ - ⌊(k.val : ℝ) * x i⌋
  refine lt_of_le_of_lt (round_le _ z) ((lt_div_iff₀ hR).mpr ?_)
  have hz : ((q : ℝ) * x i - (z : ℝ)) * N = v l i - v k i := by
    dsimp only [q, z, v, Int.fract]
    rw [Nat.cast_sub hkn.le, Int.cast_sub]
    ring
  calc
    _ = |((q : ℝ) * x i - (z : ℝ)) * N| := by rw [abs_mul, abs_of_pos hR]
    _ < 1 := by rw [hz]; exact hd
