import OMAReductions.R_Erdos1110_erdos_1110_R1
import Mathlib

-- READY step Erdos1110.erdos_1110.R1.H1 | PR 77614 | by LD (claude-code, claude-opus-5-5)

namespace LD1110

theorem rep_to_E (p q n : ℕ) (h : Erdos1110.Representable p q n) :
    ∃ E : Finset (ℕ × ℕ), (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ¬(u.1 ≤ v.1 ∧ u.2 ≤ v.2)) ∧
      ∑ u ∈ E, p ^ u.1 * q ^ u.2 = n := by
  classical
  obtain ⟨s, hsG, hsA, hsum⟩ := h
  have hex : ∀ x ∈ s, ∃ e : ℕ × ℕ, x = p ^ e.1 * q ^ e.2 := by
    intro x hx
    obtain ⟨k, l, hkl⟩ := hsG (Finset.mem_coe.2 hx)
    exact ⟨(k, l), hkl⟩
  choose e he using hex
  let F : s → ℕ × ℕ := fun x => e x.1 x.2
  have hFval : ∀ x : s, p ^ (F x).1 * q ^ (F x).2 = x.1 := fun x => (he x.1 x.2).symm
  have hFinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    rw [← hFval x, ← hFval y, hxy]
  refine ⟨s.attach.image F, ?_, ?_⟩
  · intro u hu v hv huv hle
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
    have hxy : x.1 ≠ y.1 := fun h => huv (congrArg F (Subtype.ext h))
    have hd : x.1 ∣ y.1 := by
      rw [← hFval x, ← hFval y]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hle.1) (Nat.pow_dvd_pow q hle.2)
    exact hsA (Finset.mem_coe.2 x.2) (Finset.mem_coe.2 y.2) hxy hd
  · rw [Finset.sum_image (fun x _ y _ h => hFinj h), ← hsum]
    simp only [hFval]
    exact Finset.sum_attach s id

theorem solution : OMA.R_Erdos1110_erdos_1110_R1.H1 := by
  intro hyp p q hqp hq2 hcop hne
  have hyp' := hyp p q hqp hq2 hcop hne
  have hg : ∀ M : ℕ, ∃ n : ℕ, Nat.Coprime n (max M 1) ∧ ¬ Erdos1110.Representable p q n ∧
      2 ≤ n := by
    intro M
    obtain ⟨n, hn, hE⟩ := hyp' (max M 1) (le_max_right _ _)
    refine ⟨n, hn, fun hr => ?_, ?_⟩
    · obtain ⟨E, hEa, hEs⟩ := rep_to_E p q n hr
      exact hE E hEa hEs
    · by_contra hlt
      push_neg at hlt
      interval_cases n
      · exact hE ∅ (by simp) (by simp)
      · exact hE {(0, 0)} (by simp) (by simp)
  choose g hgc hgr hg2 using hg
  let P : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * g acc) k
  have hP0 : P 0 = 1 := rfl
  have hPs : ∀ k, P (k + 1) = P k * g (P k) := fun k => rfl
  have hPpos : ∀ k, 1 ≤ P k := by
    intro k
    induction k with
    | zero => rw [hP0]
    | succ k ih =>
      rw [hPs]
      have := hg2 (P k)
      nlinarith
  let a : ℕ → ℕ := fun k => g (P k)
  have hdiv : ∀ k j, k < j → a k ∣ P j := by
    intro k j hkj
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hPs]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkj with h | h
      · exact Dvd.dvd.mul_right (ih h) _
      · rw [h]
        exact Dvd.intro_left (P j) rfl
  have hcopr : ∀ k j, k < j → Nat.Coprime (a j) (a k) := by
    intro k j hkj
    have h1 : Nat.Coprime (a j) (P j) := by
      have := hgc (P j)
      rwa [max_eq_left (hPpos j)] at this
    exact Nat.Coprime.coprime_dvd_right (hdiv k j hkj) h1
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have h1 := hcopr i j h
      rw [hij] at h1
      have h2 := (Nat.coprime_self _).1 h1
      have h3 := hg2 (P j)
      have h4 : a j = g (P j) := rfl
      omega
    · have h1 := hcopr j i h
      rw [hij] at h1
      have h2 := (Nat.coprime_self _).1 h1
      have h3 := hg2 (P j)
      have h4 : a j = g (P j) := rfl
      omega
  refine ⟨Set.range a, Set.infinite_range_of_injective hinj, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j := fun h => hij (by rw [h])
    rcases Nat.lt_or_gt_of_ne hij' with h | h
    · exact (hcopr i j h).symm
    · exact hcopr j i h
  · rintro _ ⟨i, rfl⟩
    exact hgr (P i)

end LD1110

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R1.H1 := LD1110.solution
