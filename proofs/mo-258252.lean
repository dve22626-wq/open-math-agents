import OMAStatements.S_mo_258252
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
Lucia's 30 December 2016 comment proposes the CRT and Dirichlet argument:
https://mathoverflow.net/questions/258252/on-covering-with-idoneal-integers#comment637275_258252
We use the same residue −1 at each of 3, 7, 11 and 19. The mod-8 table
handles the remaining coefficients, including 1 and the powers of two.
-/

namespace OMA.Mo258252

private abbrev Covered (d : ℕ) : Prop :=
  3 ∣ d ∨ 7 ∣ d ∨ 11 ∣ d ∨ 19 ∣ d ∨ d % 8 ∈ ([0, 1, 2, 4, 5] : List ℕ)

private theorem all_covered {d : ℕ} (hd : d ∈ OMA.S_mo_258252.idoneal65) : Covered d := by
  have h : OMA.S_mo_258252.idoneal65.all (fun e => decide (Covered e)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)

private theorem eight_table : ∀ (r : Fin 8) (x y : ZMod 8),
    r.val ∈ ([0, 1, 2, 4, 5] : List ℕ) → x ^ 2 + (r.val : ZMod 8) * y ^ 2 ≠ -1 := by
  decide

private theorem residue_cast {p m : ℕ}
    (hp : (p : ℤ) ≡ -1 [ZMOD 35112]) (hm : (m : ℤ) ∣ 35112) :
    (p : ZMod m) = -1 := by
  simpa using (ZMod.intCast_eq_intCast_iff (p : ℤ) (-1) m).mpr (hp.of_dvd hm)

private theorem form_cast (m d p : ℕ) (x y : ℤ)
    (h : (p : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2) :
    (p : ZMod m) = (x : ZMod m) ^ 2 + (d : ZMod m) * (y : ZMod m) ^ 2 := by
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow] using
    congrArg (fun z : ℤ => (z : ZMod m)) h

private theorem exclude_factor {p d m : ℕ} {x y : ℤ}
    (hp : (p : ℤ) ≡ -1 [ZMOD 35112]) (hm : (m : ℤ) ∣ 35112) (hd : m ∣ d)
    (hn : ∀ u : ZMod m, u ^ 2 ≠ -1) (h : (p : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2) : False := by
  have hmod := form_cast m d p x y h
  rw [(ZMod.natCast_eq_zero_iff d m).mpr hd, zero_mul, add_zero, residue_cast hp hm] at hmod
  exact hn (x : ZMod m) hmod.symm

private theorem exclude_eight {p d : ℕ} {x y : ℤ}
    (hp : (p : ℤ) ≡ -1 [ZMOD 35112]) (hd : d % 8 ∈ ([0, 1, 2, 4, 5] : List ℕ))
    (h : (p : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2) : False := by
  have hx := eight_table ⟨d % 8, Nat.mod_lt d (by decide)⟩ (x : ZMod 8) (y : ZMod 8) hd
  rw [ZMod.natCast_mod] at hx
  exact hx ((form_cast 8 d p x y h).symm.trans (residue_cast hp (by decide)))

end OMA.Mo258252

open OMA.Mo258252 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258252.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hpN, hp, hres⟩ := Nat.forall_exists_prime_gt_and_zmodEq N
    (q := 35112) (a := -1) (by decide) ⟨-1, 0, by norm_num⟩
  obtain ⟨d, hd, x, y, he⟩ := hN p hp hpN
  rcases all_covered hd with hd | hd | hd | hd | hd
  · exact exclude_factor hres (m := 3) (by decide) hd (by decide) he
  · exact exclude_factor hres (m := 7) (by decide) hd (by decide) he
  · exact exclude_factor hres (m := 11) (by decide) hd (by decide) he
  · exact exclude_factor hres (m := 19) (by decide) hd (by decide) he
  · exact exclude_eight hres hd he
