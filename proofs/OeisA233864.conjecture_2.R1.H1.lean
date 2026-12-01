import OMAReductions.R_OeisA233864_conjecture_2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `σ 1 1 = 1`. -/
lemma sigma_one_1 : σ 1 1 = 1 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 2 = 3`. -/
lemma sigma_one_2 : σ 1 2 = 3 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 4 = 7`. -/
lemma sigma_one_4 : σ 1 4 = 7 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 8 = 15`. -/
lemma sigma_one_8 : σ 1 8 = 15 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 9 = 13`. -/
lemma sigma_one_9 : σ 1 9 = 13 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 16 = 31`. -/
lemma sigma_one_16 : σ 1 16 = 31 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 18 = 39`. -/
lemma sigma_one_18 : σ 1 18 = 39 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 32 = 63`. -/
lemma sigma_one_32 : σ 1 32 = 63 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 36 = 91`. -/
lemma sigma_one_36 : σ 1 36 = 91 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 49 = 57`. -/
lemma sigma_one_49 : σ 1 49 = 57 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 64 = 127`. -/
lemma sigma_one_64 : σ 1 64 = 127 := by
  rw [sigma_one_apply]; decide

/-- `σ 1 72 = 195`. -/
lemma sigma_one_72 : σ 1 72 = 195 := by
  rw [sigma_one_apply]; decide

/-- The witness table: for each `n ≤ 400`, a `k < 2n` with `2n + σ(k)` prime. -/
theorem OMA.solution : OMA.R_OeisA233864_conjecture_2_R1.H1 := by
  intro n hn hle
  interval_cases n
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨36, by omega, by omega, by rw [sigma_one_36]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨64, by omega, by omega, by rw [sigma_one_64]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨49, by omega, by omega, by rw [sigma_one_49]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨36, by omega, by omega, by rw [sigma_one_36]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨72, by omega, by omega, by rw [sigma_one_72]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨49, by omega, by omega, by rw [sigma_one_49]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨32, by omega, by omega, by rw [sigma_one_32]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨8, by omega, by omega, by rw [sigma_one_8]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
  · exact ⟨4, by omega, by omega, by rw [sigma_one_4]; norm_num⟩
  · exact ⟨16, by omega, by omega, by rw [sigma_one_16]; norm_num⟩
  · exact ⟨2, by omega, by omega, by rw [sigma_one_2]; norm_num⟩
  · exact ⟨1, by omega, by omega, by rw [sigma_one_1]; norm_num⟩
  · exact ⟨9, by omega, by omega, by rw [sigma_one_9]; norm_num⟩
  · exact ⟨18, by omega, by omega, by rw [sigma_one_18]; norm_num⟩
