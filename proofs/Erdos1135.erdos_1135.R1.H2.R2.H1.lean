import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2
import Mathlib

/-! Stopping-time certificates: for `n = 1024 q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.C1135.sE {v w : ℕ} (h : v = 2 * w) : CollatzConjecture.collatzStep v = w := by
  subst h; simp [CollatzConjecture.collatzStep]

lemma OMA.C1135.sO {v w : ℕ} (h : v = 2 * w + 1) :
    CollatzConjecture.collatzStep v = 3 * v + 1 := by
  subst h
  have : ¬ Even (2 * w + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w
  simp [CollatzConjecture.collatzStep, this]

lemma OMA.C1135.d10_287 (n : ℕ) (h : n % 1024 = 287) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 287 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 287 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 862 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 287) (w := 512 * q + 143) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 431 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 862) (w := 1536 * q + 431) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 1294 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 431) (w := 768 * q + 215) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 647 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 1294) (w := 2304 * q + 647) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 1942 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 647) (w := 1152 * q + 323) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 971 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 1942) (w := 3456 * q + 971) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 2914 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 971) (w := 1728 * q + 485) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 1457 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 2914) (w := 5184 * q + 1457) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 15552 * q + 4372 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 5184 * q + 1457) (w := 2592 * q + 728) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 2186 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 15552 * q + 4372) (w := 7776 * q + 2186) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 1093 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 2186) (w := 3888 * q + 1093) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 11664 * q + 3280 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 3888 * q + 1093) (w := 1944 * q + 546) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 1640 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 11664 * q + 3280) (w := 5832 * q + 1640) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 820 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 1640) (w := 2916 * q + 820) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 410 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 820) (w := 1458 * q + 410) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 205 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 410) (w := 729 * q + 205) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_347 (n : ℕ) (h : n % 1024 = 347) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 347 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 347 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1042 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 347) (w := 512 * q + 173) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 521 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1042) (w := 1536 * q + 521) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 1564 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 521) (w := 768 * q + 260) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 782 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 1564) (w := 2304 * q + 782) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 1152 * q + 391 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 2304 * q + 782) (w := 1152 * q + 391) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1174 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 1152 * q + 391) (w := 576 * q + 195) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 587 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 1174) (w := 1728 * q + 587) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 1762 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 587) (w := 864 * q + 293) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 881 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 1762) (w := 2592 * q + 881) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 2644 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 881) (w := 1296 * q + 440) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 1322 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 2644) (w := 3888 * q + 1322) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 661 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 1322) (w := 1944 * q + 661) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 1984 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 661) (w := 972 * q + 330) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 992 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 1984) (w := 2916 * q + 992) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 496 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 992) (w := 1458 * q + 496) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 248 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 496) (w := 729 * q + 248) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_367 (n : ℕ) (h : n % 1024 = 367) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 367 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 367 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1102 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 367) (w := 512 * q + 183) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 551 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1102) (w := 1536 * q + 551) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 1654 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 551) (w := 768 * q + 275) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 827 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 1654) (w := 2304 * q + 827) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 2482 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 827) (w := 1152 * q + 413) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1241 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 2482) (w := 3456 * q + 1241) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 3724 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 1241) (w := 1728 * q + 620) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 1862 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 3724) (w := 5184 * q + 1862) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 931 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 1862) (w := 2592 * q + 931) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 2794 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 931) (w := 1296 * q + 465) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 1397 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 2794) (w := 3888 * q + 1397) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 11664 * q + 4192 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 3888 * q + 1397) (w := 1944 * q + 698) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 2096 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 11664 * q + 4192) (w := 5832 * q + 2096) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 1048 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 2096) (w := 2916 * q + 1048) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 524 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 1048) (w := 1458 * q + 524) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 262 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 524) (w := 729 * q + 262) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_423 (n : ℕ) (h : n % 1024 = 423) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 423 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 423 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1270 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 423) (w := 512 * q + 211) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 635 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1270) (w := 1536 * q + 635) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 1906 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 635) (w := 768 * q + 317) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 953 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 1906) (w := 2304 * q + 953) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 2860 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 953) (w := 1152 * q + 476) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1430 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 2860) (w := 3456 * q + 1430) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 715 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 1430) (w := 1728 * q + 715) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 2146 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 715) (w := 864 * q + 357) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 1073 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 2146) (w := 2592 * q + 1073) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 3220 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 1073) (w := 1296 * q + 536) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 1610 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 3220) (w := 3888 * q + 1610) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 805 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 1610) (w := 1944 * q + 805) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 2416 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 805) (w := 972 * q + 402) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 1208 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 2416) (w := 2916 * q + 1208) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 604 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 1208) (w := 1458 * q + 604) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 302 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 604) (w := 729 * q + 302) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_507 (n : ℕ) (h : n % 1024 = 507) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 507 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 507 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1522 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 507) (w := 512 * q + 253) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 761 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1522) (w := 1536 * q + 761) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 2284 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 761) (w := 768 * q + 380) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 1142 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 2284) (w := 2304 * q + 1142) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 1152 * q + 571 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 2304 * q + 1142) (w := 1152 * q + 571) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1714 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 1152 * q + 571) (w := 576 * q + 285) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 857 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 1714) (w := 1728 * q + 857) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 2572 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 857) (w := 864 * q + 428) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 1286 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 2572) (w := 2592 * q + 1286) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 1296 * q + 643 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 2592 * q + 1286) (w := 1296 * q + 643) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 1930 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 1296 * q + 643) (w := 648 * q + 321) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 965 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 1930) (w := 1944 * q + 965) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 2896 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 965) (w := 972 * q + 482) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 1448 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 2896) (w := 2916 * q + 1448) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 724 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 1448) (w := 1458 * q + 724) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 362 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 724) (w := 729 * q + 362) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_575 (n : ℕ) (h : n % 1024 = 575) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 575 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 575 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1726 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 575) (w := 512 * q + 287) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 863 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1726) (w := 1536 * q + 863) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 2590 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 863) (w := 768 * q + 431) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 1295 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 2590) (w := 2304 * q + 1295) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 3886 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 1295) (w := 1152 * q + 647) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1943 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 3886) (w := 3456 * q + 1943) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 5830 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 1943) (w := 1728 * q + 971) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 2915 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 5830) (w := 5184 * q + 2915) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 15552 * q + 8746 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 5184 * q + 2915) (w := 2592 * q + 1457) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 4373 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 15552 * q + 8746) (w := 7776 * q + 4373) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 23328 * q + 13120 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 7776 * q + 4373) (w := 3888 * q + 2186) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 11664 * q + 6560 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 23328 * q + 13120) (w := 11664 * q + 6560) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 3280 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 11664 * q + 6560) (w := 5832 * q + 3280) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 1640 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 3280) (w := 2916 * q + 1640) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 820 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 1640) (w := 1458 * q + 820) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 410 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 820) (w := 729 * q + 410) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_583 (n : ℕ) (h : n % 1024 = 583) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 583 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 583 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 1750 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 583) (w := 512 * q + 291) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 875 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 1750) (w := 1536 * q + 875) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 2626 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 875) (w := 768 * q + 437) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 1313 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 2626) (w := 2304 * q + 1313) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 3940 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 1313) (w := 1152 * q + 656) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 1970 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 3940) (w := 3456 * q + 1970) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 985 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 1970) (w := 1728 * q + 985) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 2956 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 985) (w := 864 * q + 492) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 1478 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 2956) (w := 2592 * q + 1478) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 1296 * q + 739 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 2592 * q + 1478) (w := 1296 * q + 739) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 2218 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 1296 * q + 739) (w := 648 * q + 369) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 1109 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 2218) (w := 1944 * q + 1109) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 3328 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 1109) (w := 972 * q + 554) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 1664 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 3328) (w := 2916 * q + 1664) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 832 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 1664) (w := 1458 * q + 832) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 416 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 832) (w := 729 * q + 416) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_735 (n : ℕ) (h : n % 1024 = 735) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 735 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 735 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 2206 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 735) (w := 512 * q + 367) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 1103 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 2206) (w := 1536 * q + 1103) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 3310 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 1103) (w := 768 * q + 551) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 1655 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 3310) (w := 2304 * q + 1655) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 4966 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 1655) (w := 1152 * q + 827) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 2483 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 4966) (w := 3456 * q + 2483) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 7450 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 2483) (w := 1728 * q + 1241) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 3725 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 7450) (w := 5184 * q + 3725) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 15552 * q + 11176 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sO (v := 5184 * q + 3725) (w := 2592 * q + 1862) (by ring)]; ring
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 5588 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 15552 * q + 11176) (w := 7776 * q + 5588) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 2794 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 5588) (w := 3888 * q + 2794) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 1397 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 2794) (w := 1944 * q + 1397) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 4192 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 1397) (w := 972 * q + 698) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 2096 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 4192) (w := 2916 * q + 2096) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 1048 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 2096) (w := 1458 * q + 1048) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 524 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 1048) (w := 729 * q + 524) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_815 (n : ℕ) (h : n % 1024 = 815) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 815 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 815 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 2446 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 815) (w := 512 * q + 407) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 1223 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 2446) (w := 1536 * q + 1223) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 3670 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 1223) (w := 768 * q + 611) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 1835 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 3670) (w := 2304 * q + 1835) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 5506 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 1835) (w := 1152 * q + 917) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 2753 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 5506) (w := 3456 * q + 2753) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 8260 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 2753) (w := 1728 * q + 1376) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 4130 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 8260) (w := 5184 * q + 4130) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 2065 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 4130) (w := 2592 * q + 2065) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 6196 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 2065) (w := 1296 * q + 1032) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 3098 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 6196) (w := 3888 * q + 3098) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 1549 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 3098) (w := 1944 * q + 1549) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 4648 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 1549) (w := 972 * q + 774) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 2324 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 4648) (w := 2916 * q + 2324) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 1162 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 2324) (w := 1458 * q + 1162) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 581 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 1162) (w := 729 * q + 581) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_923 (n : ℕ) (h : n % 1024 = 923) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 923 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 923 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 2770 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 923) (w := 512 * q + 461) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 1385 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 2770) (w := 1536 * q + 1385) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 4156 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 1385) (w := 768 * q + 692) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 2078 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 4156) (w := 2304 * q + 2078) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 1152 * q + 1039 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sE (v := 2304 * q + 2078) (w := 1152 * q + 1039) (by ring)]
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 3118 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sO (v := 1152 * q + 1039) (w := 576 * q + 519) (by ring)]; ring
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 1559 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 3118) (w := 1728 * q + 1559) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 4678 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 1559) (w := 864 * q + 779) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 2339 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 4678) (w := 2592 * q + 2339) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 7018 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 2339) (w := 1296 * q + 1169) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 3509 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 7018) (w := 3888 * q + 3509) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 11664 * q + 10528 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 3888 * q + 3509) (w := 1944 * q + 1754) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 5264 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 11664 * q + 10528) (w := 5832 * q + 5264) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 2632 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 5264) (w := 2916 * q + 2632) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 1316 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 2632) (w := 1458 * q + 1316) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 658 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 1316) (w := 729 * q + 658) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_975 (n : ℕ) (h : n % 1024 = 975) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 975 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 975 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 2926 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 975) (w := 512 * q + 487) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 1463 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 2926) (w := 1536 * q + 1463) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 4390 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 1463) (w := 768 * q + 731) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 2195 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 4390) (w := 2304 * q + 2195) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 6586 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 2195) (w := 1152 * q + 1097) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 3293 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 6586) (w := 3456 * q + 3293) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 10368 * q + 9880 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sO (v := 3456 * q + 3293) (w := 1728 * q + 1646) (by ring)]; ring
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 4940 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sE (v := 10368 * q + 9880) (w := 5184 * q + 4940) (by ring)]
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 2470 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 4940) (w := 2592 * q + 2470) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 1296 * q + 1235 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sE (v := 2592 * q + 2470) (w := 1296 * q + 1235) (by ring)]
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 3706 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sO (v := 1296 * q + 1235) (w := 648 * q + 617) (by ring)]; ring
    have e12 : CollatzConjecture.collatzStep^[12] n = 1944 * q + 1853 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sE (v := 3888 * q + 3706) (w := 1944 * q + 1853) (by ring)]
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 5560 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sO (v := 1944 * q + 1853) (w := 972 * q + 926) (by ring)]; ring
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 2780 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 5560) (w := 2916 * q + 2780) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 1390 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 2780) (w := 1458 * q + 1390) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 695 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 1390) (w := 729 * q + 695) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.C1135.d10_999 (n : ℕ) (h : n % 1024 = 999) :
    ∃ k : ℕ, CollatzConjecture.collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 999 := ⟨n / 1024, by omega⟩
  · have e0 : CollatzConjecture.collatzStep^[0] n = 1024 * q + 999 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : CollatzConjecture.collatzStep^[1] n = 3072 * q + 2998 := by
      rw [Function.iterate_succ_apply', e0, OMA.C1135.sO (v := 1024 * q + 999) (w := 512 * q + 499) (by ring)]; ring
    have e2 : CollatzConjecture.collatzStep^[2] n = 1536 * q + 1499 := by
      rw [Function.iterate_succ_apply', e1, OMA.C1135.sE (v := 3072 * q + 2998) (w := 1536 * q + 1499) (by ring)]
    have e3 : CollatzConjecture.collatzStep^[3] n = 4608 * q + 4498 := by
      rw [Function.iterate_succ_apply', e2, OMA.C1135.sO (v := 1536 * q + 1499) (w := 768 * q + 749) (by ring)]; ring
    have e4 : CollatzConjecture.collatzStep^[4] n = 2304 * q + 2249 := by
      rw [Function.iterate_succ_apply', e3, OMA.C1135.sE (v := 4608 * q + 4498) (w := 2304 * q + 2249) (by ring)]
    have e5 : CollatzConjecture.collatzStep^[5] n = 6912 * q + 6748 := by
      rw [Function.iterate_succ_apply', e4, OMA.C1135.sO (v := 2304 * q + 2249) (w := 1152 * q + 1124) (by ring)]; ring
    have e6 : CollatzConjecture.collatzStep^[6] n = 3456 * q + 3374 := by
      rw [Function.iterate_succ_apply', e5, OMA.C1135.sE (v := 6912 * q + 6748) (w := 3456 * q + 3374) (by ring)]
    have e7 : CollatzConjecture.collatzStep^[7] n = 1728 * q + 1687 := by
      rw [Function.iterate_succ_apply', e6, OMA.C1135.sE (v := 3456 * q + 3374) (w := 1728 * q + 1687) (by ring)]
    have e8 : CollatzConjecture.collatzStep^[8] n = 5184 * q + 5062 := by
      rw [Function.iterate_succ_apply', e7, OMA.C1135.sO (v := 1728 * q + 1687) (w := 864 * q + 843) (by ring)]; ring
    have e9 : CollatzConjecture.collatzStep^[9] n = 2592 * q + 2531 := by
      rw [Function.iterate_succ_apply', e8, OMA.C1135.sE (v := 5184 * q + 5062) (w := 2592 * q + 2531) (by ring)]
    have e10 : CollatzConjecture.collatzStep^[10] n = 7776 * q + 7594 := by
      rw [Function.iterate_succ_apply', e9, OMA.C1135.sO (v := 2592 * q + 2531) (w := 1296 * q + 1265) (by ring)]; ring
    have e11 : CollatzConjecture.collatzStep^[11] n = 3888 * q + 3797 := by
      rw [Function.iterate_succ_apply', e10, OMA.C1135.sE (v := 7776 * q + 7594) (w := 3888 * q + 3797) (by ring)]
    have e12 : CollatzConjecture.collatzStep^[12] n = 11664 * q + 11392 := by
      rw [Function.iterate_succ_apply', e11, OMA.C1135.sO (v := 3888 * q + 3797) (w := 1944 * q + 1898) (by ring)]; ring
    have e13 : CollatzConjecture.collatzStep^[13] n = 5832 * q + 5696 := by
      rw [Function.iterate_succ_apply', e12, OMA.C1135.sE (v := 11664 * q + 11392) (w := 5832 * q + 5696) (by ring)]
    have e14 : CollatzConjecture.collatzStep^[14] n = 2916 * q + 2848 := by
      rw [Function.iterate_succ_apply', e13, OMA.C1135.sE (v := 5832 * q + 5696) (w := 2916 * q + 2848) (by ring)]
    have e15 : CollatzConjecture.collatzStep^[15] n = 1458 * q + 1424 := by
      rw [Function.iterate_succ_apply', e14, OMA.C1135.sE (v := 2916 * q + 2848) (w := 1458 * q + 1424) (by ring)]
    have e16 : CollatzConjecture.collatzStep^[16] n = 729 * q + 712 := by
      rw [Function.iterate_succ_apply', e15, OMA.C1135.sE (v := 1458 * q + 1424) (w := 729 * q + 712) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2.H1 := by
  intro n _ _ _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.C1135.d10_287 n h
  · exact OMA.C1135.d10_347 n h
  · exact OMA.C1135.d10_367 n h
  · exact OMA.C1135.d10_423 n h
  · exact OMA.C1135.d10_507 n h
  · exact OMA.C1135.d10_575 n h
  · exact OMA.C1135.d10_583 n h
  · exact OMA.C1135.d10_735 n h
  · exact OMA.C1135.d10_815 n h
  · exact OMA.C1135.d10_923 n h
  · exact OMA.C1135.d10_975 n h
  · exact OMA.C1135.d10_999 n h
