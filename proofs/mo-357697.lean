import OMAStatements.S_mo_357697
import Mathlib

namespace OMA.P_mo_357697

open Complex OMA.S_mo_357697

/-- The finite set of all `α + β - γ` with `α, β, γ ∈ {p, q, r}`. -/
def T (p q r : ℂ) : Set ℂ :=
  (fun x : ℂ × ℂ × ℂ => x.1 + x.2.1 - x.2.2) ''
    (({p, q, r} : Set ℂ) ×ˢ (({p, q, r} : Set ℂ) ×ˢ ({p, q, r} : Set ℂ)))

lemma T_countable (p q r : ℂ) : (T p q r).Countable := by
  have hA : ({p, q, r} : Set ℂ).Finite := Set.toFinite _
  exact ((hA.prod (hA.prod hA)).image _).countable

lemma mem_T {p q r t α β γ : ℂ} (hα : α ∈ ({p, q, r} : Set ℂ)) (hβ : β ∈ ({p, q, r} : Set ℂ))
    (hγ : γ ∈ ({p, q, r} : Set ℂ)) (h : t = α + β - γ) : t ∈ T p q r :=
  ⟨(α, β, γ), ⟨hα, hβ, hγ⟩, h.symm⟩

lemma ne_aux {v c : ℂ} (hv : v ≠ 0) (hc : c ≠ 0) {a b : ℂ} (hab : a - b = v * c) : a ≠ b := by
  intro e
  rw [e, sub_self] at hab
  exact mul_ne_zero hv hc hab.symm

lemma core {t p q r w v : ℂ}
    (h : ({t, p, q, r} : Set ℂ) = {w + v, w + I * v, w - v, w - I * v}) : t ∈ T p q r := by
  have ht : t ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by
    rw [← h]; exact Set.mem_insert _ _
  by_cases hv : v = 0
  · subst hv
    have hp : p ∈ ({w + 0, w + I * 0, w - 0, w - I * 0} : Set ℂ) := by
      rw [← h]; simp
    simp only [mul_zero, add_zero, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
      or_self] at ht hp
    exact mem_T (α := p) (β := p) (γ := p) (by simp) (by simp) (by simp)
      (by rw [ht, hp]; ring)
  have key : ∀ c, c ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) → c ≠ t →
      c ∈ ({p, q, r} : Set ℂ) := by
    intro c hc hct
    rw [← h] at hc
    rcases hc with hc | hc
    · exact absurd hc hct
    · exact hc
  have m1 : w + v ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by simp
  have m2 : w + I * v ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by simp
  have m3 : w - v ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by simp
  have m4 : w - I * v ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by simp
  have c1 : (1 - I) ≠ 0 := by simp [Complex.ext_iff]
  have c2 : (2 : ℂ) ≠ 0 := by norm_num
  have c3 : (1 + I) ≠ 0 := by simp [Complex.ext_iff]
  have c4 : (2 * I) ≠ 0 := by simp [Complex.ext_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with ht | ht | ht | ht
  · subst ht
    exact mem_T (key _ m2 (ne_aux hv c1 (by ring)).symm) (key _ m4 (ne_aux hv c3 (by ring)).symm)
      (key _ m3 (ne_aux hv c2 (by ring)).symm) (by ring)
  · subst ht
    exact mem_T (key _ m1 (ne_aux hv c1 (by ring))) (key _ m3 (ne_aux hv c3 (by ring)).symm)
      (key _ m4 (ne_aux hv c4 (by ring)).symm) (by ring)
  · subst ht
    exact mem_T (key _ m2 (ne_aux hv c3 (by ring))) (key _ m4 (ne_aux hv c1 (by ring)))
      (key _ m1 (ne_aux hv c2 (by ring))) (by ring)
  · subst ht
    exact mem_T (key _ m1 (ne_aux hv c3 (by ring))) (key _ m3 (ne_aux hv c1 (by ring)).symm)
      (key _ m2 (ne_aux hv c4 (by ring))) (by ring)

lemma pos1 {t q r s : ℂ} (h : IsSquareQuad (t, q, r, s)) : t ∈ T q r s := by
  obtain ⟨w, v, hw⟩ := h
  exact core hw

lemma pos2 {t q r s : ℂ} (h : IsSquareQuad (q, t, r, s)) : t ∈ T q r s := by
  obtain ⟨w, v, hw⟩ := h
  have e : ({t, q, r, s} : Set ℂ) = {q, t, r, s} := by ext; simp; tauto
  exact core (e.trans hw)

lemma pos3 {t q r s : ℂ} (h : IsSquareQuad (q, r, t, s)) : t ∈ T q r s := by
  obtain ⟨w, v, hw⟩ := h
  have e : ({t, q, r, s} : Set ℂ) = {q, r, t, s} := by ext; simp; tauto
  exact core (e.trans hw)

lemma pos4 {t q r s : ℂ} (h : IsSquareQuad (q, r, s, t)) : t ∈ T q r s := by
  obtain ⟨w, v, hw⟩ := h
  have e : ({t, q, r, s} : Set ℂ) = {q, r, s, t} := by ext; simp; tauto
  exact core (e.trans hw)

lemma step {f : ℂ × ℂ × ℂ × ℂ → ℝ} (hf : Continuous f)
    (hz : ∀ x, f x = 0 → IsSquareQuad x) {P : ℂ → ℂ × ℂ × ℂ × ℂ} (hP : Continuous P)
    {B : Set ℂ} (hB : B.Countable) (hPB : ∀ t, IsSquareQuad (P t) → t ∈ B) {u v : ℂ}
    (hu : f (P u) ≠ 0) (hv : f (P v) ≠ 0) : 0 < f (P u) * f (P v) := by
  set g : ℂ → ℝ := fun t => f (P t) with hg
  have hgc : Continuous g := hf.comp hP
  have hZ : {t | g t = 0}.Countable := hB.mono fun t ht => hPB t (hz _ ht)
  have hconn := (hZ.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hu' : u ∈ {t | g t = 0}ᶜ := hu
  have hv' : v ∈ {t | g t = 0}ᶜ := hv
  by_contra hneg
  push Not at hneg
  rcases le_total (g u) (g v) with hle | hle
  · have h1 : g u ≤ 0 := by
      by_contra h1
      push Not at h1
      have := mul_pos h1 (lt_of_lt_of_le h1 hle)
      exact absurd hneg (not_le.mpr this)
    have h2 : 0 ≤ g v := by
      by_contra h2
      push Not at h2
      have := mul_pos_of_neg_of_neg (lt_of_le_of_lt hle h2) h2
      exact absurd hneg (not_le.mpr this)
    obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value hu' hv' hgc.continuousOn ⟨h1, h2⟩
    exact ht ht0
  · have h1 : g v ≤ 0 := by
      by_contra h1
      push Not at h1
      have := mul_pos (lt_of_lt_of_le h1 hle) h1
      exact absurd hneg (not_le.mpr this)
    have h2 : 0 ≤ g u := by
      by_contra h2
      push Not at h2
      have := mul_pos_of_neg_of_neg h2 (lt_of_le_of_lt hle h2)
      exact absurd hneg (not_le.mpr this)
    obtain ⟨t, ht, ht0⟩ := hconn.intermediate_value hv' hu' hgc.continuousOn ⟨h1, h2⟩
    exact ht ht0

lemma chain {x y z : ℝ} (h1 : 0 < x * y) (h2 : 0 < y * z) : 0 < x * z := by
  have h3 : 0 < (x * z) * (y * y) := by
    have := mul_pos h1 h2
    linarith [show x * y * (y * z) = (x * z) * (y * y) by ring]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨h, _⟩ | ⟨_, h⟩
  · exact h
  · exact absurd h (not_lt.mpr (mul_self_nonneg y))

lemma exists_avoid {B : Set ℂ} (hB : B.Countable) : ∃ e, e ∉ B :=
  (hB.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).nonempty

end OMA.P_mo_357697

open OMA.P_mo_357697 OMA.S_mo_357697 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357697.main) := by
  rintro ⟨f, hf, ⟨a, b, c, d, -, -, -, -, -, -, hneg⟩, hz⟩
  have h0 : f (a, b, c, d) ≠ 0 := fun e => by
    rw [e, zero_mul] at hneg; exact lt_irrefl _ hneg
  have h8 : f (b, c, d, a) ≠ 0 := fun e => by
    rw [e, mul_zero] at hneg; exact lt_irrefl _ hneg
  have nz : ∀ x, ¬ IsSquareQuad x → f x ≠ 0 := fun x hx e => hx (hz x e)
  obtain ⟨e4, he4⟩ := exists_avoid ((T_countable a b c).union (T_countable b c d))
  obtain ⟨e3, he3⟩ := exists_avoid ((T_countable a b e4).union (T_countable b c e4))
  obtain ⟨e2, he2⟩ := exists_avoid ((T_countable a e3 e4).union (T_countable b e3 e4))
  obtain ⟨e1, he1⟩ := exists_avoid (T_countable e2 e3 e4)
  simp only [Set.mem_union, not_or] at he4 he3 he2
  have y1 : f (a, b, c, e4) ≠ 0 := nz _ fun h => he4.1 (pos4 h)
  have y2 : f (a, b, e3, e4) ≠ 0 := nz _ fun h => he3.1 (pos3 h)
  have y3 : f (a, e2, e3, e4) ≠ 0 := nz _ fun h => he2.1 (pos2 h)
  have y4 : f (e1, e2, e3, e4) ≠ 0 := nz _ fun h => he1 (pos1 h)
  have y5 : f (b, e2, e3, e4) ≠ 0 := nz _ fun h => he2.2 (pos2 h)
  have y6 : f (b, c, e3, e4) ≠ 0 := nz _ fun h => he3.2 (pos3 h)
  have y7 : f (b, c, d, e4) ≠ 0 := nz _ fun h => he4.2 (pos4 h)
  have s1 := step (P := fun t => (a, b, c, t)) hf hz (by fun_prop) (T_countable a b c)
    (fun t h => pos4 h) h0 y1
  have s2 := step (P := fun t => (a, b, t, e4)) hf hz (by fun_prop) (T_countable a b e4)
    (fun t h => pos3 h) y1 y2
  have s3 := step (P := fun t => (a, t, e3, e4)) hf hz (by fun_prop) (T_countable a e3 e4)
    (fun t h => pos2 h) y2 y3
  have s4 := step (P := fun t => (t, e2, e3, e4)) hf hz (by fun_prop) (T_countable e2 e3 e4)
    (fun t h => pos1 h) y3 y4
  have s5 := step (P := fun t => (t, e2, e3, e4)) hf hz (by fun_prop) (T_countable e2 e3 e4)
    (fun t h => pos1 h) y4 y5
  have s6 := step (P := fun t => (b, t, e3, e4)) hf hz (by fun_prop) (T_countable b e3 e4)
    (fun t h => pos2 h) y5 y6
  have s7 := step (P := fun t => (b, c, t, e4)) hf hz (by fun_prop) (T_countable b c e4)
    (fun t h => pos3 h) y6 y7
  have s8 := step (P := fun t => (b, c, d, t)) hf hz (by fun_prop) (T_countable b c d)
    (fun t h => pos4 h) y7 h8
  have := chain (chain (chain (chain (chain (chain (chain s1 s2) s3) s4) s5) s6) s7) s8
  exact absurd hneg (not_lt.mpr this.le)
