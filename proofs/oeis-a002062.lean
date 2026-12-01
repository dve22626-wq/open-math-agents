import OMAStatements.S_oeis_a002062
open OMA.S_oeis_a002062
private lemma luc (m : ℕ) : lucas (m + 1) = Nat.fib (m + 2) + Nat.fib m ∧
    lucas (m + 2) = Nat.fib (m + 3) + Nat.fib (m + 1) := by
  induction m with
  | zero => norm_num [lucas, Nat.fib]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [lucas, ih.2, ih.1, Nat.fib_add_two (n := m + 2), Nat.fib_add_two (n := m)]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a002062.main := by
  intro n
  have h := Nat.fib_add_two (n := n + 1)
  simp only [A002062, A006355, A066982, (luc n).2]
  push_cast
  norm_num only [Nat.add_assoc] at h
  omega
