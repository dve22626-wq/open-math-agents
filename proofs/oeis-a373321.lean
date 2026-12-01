import OMAStatements.S_oeis_a373321

/- Eric Angelini and Jean-Marc Falcoz give the conjecture and the 22 cuts in A373321.
   The high-digit weight estimate and the exhaustive smaller cases below give completeness.
   https://oeis.org/A373321 -/
open OMA.S_oeis_a373321

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem three_bound (n : ℕ) (hn : n < 1000) (b : Bool) :
    (threeDigits n b).sum ≤ 450 := by
  have units : ∀ i : Fin 10, (unit i.val).sum ≤ 88 := by decide +kernel
  have tens : ∀ i : Fin 100, ∀ b : Bool, (twoDigits i.val b).sum ≤ 300 := by decide +kernel
  have hu := units ⟨n / 100, by omega⟩
  have ht := tens ⟨n % 100, by omega⟩ b
  simp only at hu ht
  unfold threeDigits
  split_ifs <;> simp_all only [List.sum_append, List.sum_cons, List.sum_nil] <;> omega

private theorem letters_bound (s : String) : (letters s).sum ≤ 26 * s.length := by
  have h := List.sum_le_card_nsmul (letters s) 26 (by
    intro a ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact min_le_left _ _)
  simpa [letters, Nat.mul_comm, String.length_toList] using h

private theorem group_low (s : ℕ → String) (n : ℕ) (hn : n < 1000) :
    (group s n 0).sum ≤ 450 ∧ (group s n 1).sum ≤ 501 := by
  have one : (threeDigits 1 true).sum ≤ 450 := by decide
  have h := three_bound n hn true
  have h' := three_bound n hn false
  by_cases z : n = 0 <;> by_cases o : n = 1 <;> simp [group, z, o, mille] <;> omega

private theorem group_bound (s : ℕ → String) (hs : ∀ k ≥ 2, (s k).length ≤ 20 * (k + 1))
    (n k : ℕ) (hn : n < 1000) : (group s n k).sum ≤ 2000 * (k + 1) := by
  obtain ⟨h0,h1⟩ := group_low s n hn
  rcases k with _ | _ | k
  · exact h0.trans (by decide)
  · exact h1.trans (by decide)
  have one : (threeDigits 1 true).sum ≤ 450 := by decide
  have hw := three_bound n hn true
  have hl := letters_bound (s (k+2))
  have hk := hs (k+2) (by omega)
  by_cases z : n = 0 <;> by_cases o : n = 1 <;> simp [group,z,o] <;> omega

private theorem spell_bound (s : ℕ → String) (hs : ∀ k ≥ 2, (s k).length ≤ 20 * (k + 1))
    (n k : ℕ) : (spelling s n k).sum ≤ 2000 * (k + 1) * n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [spelling]
    split_ifs with hz
    · simp [hz]
    have hg := group_bound s hs (n % 1000) k (by omega)
    have hq := ih (n/1000) (by omega) (k+1)
    rw [List.sum_append]
    by_cases small : n / 1000 = 0
    · rw [small] at hq
      have hn : 1 ≤ n := by omega
      calc
        _ ≤ 0 + 2000*(k+1) := Nat.add_le_add (by simpa [small] using hq) hg
        _ = 2000*(k+1)*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hn
    · have hsize : 2 * (n / 1000) + 1 ≤ n := by omega
      calc
        _ ≤ 2000 * (k+1+1) * (n/1000) + 2000 * (k+1) := Nat.add_le_add hq hg
        _ ≤ (2000 * (k+1)) * (2*(n/1000)+1) := by nlinarith [Nat.zero_le (k*(n/1000))]
        _ ≤ _ := Nat.mul_le_mul_left _ hsize

private theorem low_form (s : ℕ → String) (n : ℕ) (hn : n < 1000) :
    spelling s n 0 = threeDigits n true := by
  by_cases z : n = 0
  · subst n
    rw [spelling, if_pos rfl]
    rfl
  · rw [spelling, if_neg z, Nat.div_eq_of_lt hn, spelling, if_pos rfl, List.nil_append,
        Nat.mod_eq_of_lt hn]
    simp [group,z]

private theorem large_weight (s : ℕ → String) (hs : ∀ k ≥ 2, (s k).length ≤ 20 * (k + 1))
    (n : ℕ) (hn : 1000 ≤ n) : (spelling s n 0).sum < n := by
  have ha := (group_low s (n % 1000) (by omega)).1
  have hb := (group_low s ((n/1000) % 1000) (by omega)).2
  have hc := spell_bound s hs (n/1000/1000) 2
  rw [spelling, if_neg (by omega), spelling, if_neg (by omega)]
  norm_num only [List.sum_append, Nat.reduceAdd, Nat.reduceMul] at *
  omega

private def hit (w : List ℕ) (n : ℕ) : Bool :=
  (List.range (w.length+1)).any fun i => Nat.dist (w.take i).sum (w.drop i).sum == n

private theorem hit_spec (w : List ℕ) (n : ℕ) : hit w n = true ↔
    ∃ i ≤ w.length, Nat.dist (w.take i).sum (w.drop i).sum = n := by
  simp [hit]
private def block (a : ℕ) : Bool :=
  (List.range 25).all fun j =>
    let n := a+j
    n == 0 || (hit (threeDigits n true) n == listed.contains n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_blocks (i : Fin 19) : block (25*i.val) = true := by
  fin_cases i <;> decide +kernel

private theorem small_table (n : ℕ) (hn : n ≤ 450) (hp : 0 < n) :
    hit (threeDigits n true) n = true ↔ n ∈ listed := by
  have h := checked_blocks ⟨n/25, by omega⟩
  have e := List.all_eq_true.mp h (n%25) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change (25*(n/25)+n%25 == 0 || (hit (threeDigits (25*(n/25)+n%25) true) (25*(n/25)+n%25)
    == listed.contains (25*(n/25)+n%25))) = true at e
  rw [show 25*(n/25)+n%25=n by omega] at e
  simp [Nat.ne_of_gt hp] at e
  rw [e]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro s hs n hn
  by_cases small : n ≤ 450
  · rw [low_form s n (by omega), ← hit_spec]
    exact small_table n small hn
  · have hnlist : n ∉ listed := by simp [listed]; omega
    rw [iff_false_intro hnlist, iff_false]
    rintro ⟨i, _, hi⟩
    let w := spelling s n 0
    have hsum : (w.take i).sum + (w.drop i).sum = w.sum := by rw [← List.sum_append, List.take_append_drop]
    have hd : n ≤ w.sum := by change Nat.dist (w.take i).sum (w.drop i).sum = n at hi; unfold Nat.dist at hi; omega
    by_cases h : n < 1000
    · have hlow : w.sum ≤ 450 := by dsimp [w]; rw [low_form s n h]; exact three_bound n h true
      omega
    · have := large_weight s hs n (by omega)
      exact (Nat.not_lt_of_ge hd) this
