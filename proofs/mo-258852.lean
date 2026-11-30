import OMAStatements.S_mo_258852
import Mathlib

-- Problem: mo-258852. Counterexample m = 160, n = 53: 2^214 + 1 divides 2^642 + 1, and the largest prime
-- factor P = 37866809061660057264219253397 of 2^642 + 1 divides 2^214 + 1.  P is prime by a chain of
-- Lucas certificates; the other eight factors of 2^642 + 1 are all below P, which bounds every prime divisor.

namespace OMA.Sonnet_mo258852
open OMA.S_mo_258852

lemma lp (n : ℕ) (a : ZMod n) (fs : List ℕ) (h : fs.prod = n - 1) (h1 : a ^ (n - 1) = 1)
    (h2 : ∀ q ∈ fs, q.Prime ∧ a ^ ((n - 1) / q) ≠ 1) : n.Prime :=
  lucas_primality n a h1 fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.1 hq).dvd_prod_iff.1 (h ▸ hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (h2 r hr).1).1 hqr
    exact (h2 q hr).2

lemma q1 : Nat.Prime 1653701519 :=
  lp _ 7 [2, 7, 19, 23, 137, 1973] (by norm_num) (by reduce_mod_char) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 100000 in
lemma q2 : Nat.Prime 143675413657196977 :=
  lp _ 5 [2, 2, 2, 2, 3, 3, 547, 1103, 1653701519] (by norm_num) (by reduce_mod_char) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact q1 | norm_num, by reduce_mod_char; decide⟩

set_option maxRecDepth 100000 in
lemma q3 : Nat.Prime 37866809061660057264219253397 :=
  lp _ 3 [2, 2, 19, 107, 353, 91813, 143675413657196977] (by norm_num) (by reduce_mod_char) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by first | exact q2 | norm_num, by reduce_mod_char; decide⟩
end OMA.Sonnet_mo258852

open OMA.Sonnet_mo258852 OMA.S_mo_258852 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258852.main) := fun H => by
  have hP : IsGreatest {q : ℕ | q.Prime ∧ q ∣ term 160} 37866809061660057264219253397 :=
    ⟨⟨q3, by decide +kernel⟩, fun q ⟨hq, hd⟩ => by
      rw [show term 160 = 2761218489699424389505 * 92878358660705627641 * 192343993140277293096491917 *
        87251820842149 * 157500130135806013 * 3396103766435902981 * 166125681371619629161 *
        1260176658389613436649482957 * 37866809061660057264219253397 by decide +kernel] at hd
      simp only [hq.dvd_mul, or_assoc] at hd
      rcases hd with h | h | h | h | h | h | h | h | h <;> exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)⟩
  exact absurd (H 160 53 (by norm_num) (by norm_num) (by decide +kernel) _ hP (by decide +kernel)) (by decide +kernel)
