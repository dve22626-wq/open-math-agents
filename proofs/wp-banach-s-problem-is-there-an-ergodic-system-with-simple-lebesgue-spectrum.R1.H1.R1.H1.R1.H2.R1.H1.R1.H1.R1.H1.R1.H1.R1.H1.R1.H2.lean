import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
namespace FrequencyIteration
open MeasureTheory Set Function Filter
open scoped ContDiff Topology ComplexConjugate FourierTransform
noncomputable section
lemma finite_frequency_tree{n : ℕ}
    (R : (k : ℕ) → (Fin k → ℤ) → Prop)
    (hzero : R 0 (fun i => Fin.elim0 i))
    (hstep : ∀ k (v : Fin k → ℤ), k < n → R k v →
      ∀ᶠ N : ℤ in atTop, R (k+1) (Fin.snoc v N)) :
    ∃ B : (k : ℕ) → (Fin k → ℤ) → ℤ,
      ∀ L : Fin n → ℤ,
        (∀ j : Fin n, B j (fun i => L ⟨i.val,i.isLt.trans j.isLt⟩) < L j) → R n L := by
  classical
  have hbound : ∀ k (v : Fin k → ℤ), ∃ b : ℤ,
      ∀ N : ℤ, b < N → k < n → R k v → R (k+1) (Fin.snoc v N) := by
    intro k v
    by_cases hh : k < n ∧ R k v
    · obtain ⟨b,hb⟩ := eventually_atTop.1 (hstep k v hh.1 hh.2)
      exact ⟨b,fun N hN _ _ => hb N hN.le⟩
    · exact ⟨0,fun _ _ hk hv => (hh ⟨hk,hv⟩).elim⟩
  choose B hB using hbound
  refine ⟨B,?_⟩
  intro L hL
  have hind : ∀ k (hk : k ≤ n), R k (fun i => L ⟨i.val,i.isLt.trans_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      convert hzero using 1
    | succ k ih =>
      intro hk
      have hk' : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hh := hB k (fun i => L ⟨i.val,i.isLt.trans hk'⟩)
        (L ⟨k,hk'⟩) (hL ⟨k,hk'⟩) hk' (ih hk'.le)
      convert hh using 1
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
  simpa only [Fin.eta] using hind n le_rfl

lemma local_estimate {n : ℕ} (a f w g : Fin n → UnitAddCircle → ℝ)
 (ha : ∀ i, Continuous (a i)) (hf : ∀ i, Continuous (f i)) (hw : ∀ i, Continuous (w i)) (hg : ∀ i, Continuous (g i))
 (hb : ∀ i z, |w i z|≤2) :
 let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
 (∑i,∫z,|a i z*w i z-g i z| ∂μ) ≤ 2*(∑i,∫z,|a i z-f i z| ∂μ)+(∑i,∫z,|f i z*w i z-g i z| ∂μ) := by
 dsimp only
 let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
 rw [Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum; intro i _
 have ic (v : UnitAddCircle → ℝ) (h : Continuous v) : Integrable v μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have A : Continuous (fun z=>a i z - f i z) := (ha i).sub (hf i)
 have B : Continuous (fun z=>f i z*w i z-g i z) := ((hf i).mul (hw i)).sub (hg i)
 have C : Continuous (fun z=>a i z*w i z-g i z) := ((ha i).mul (hw i)).sub (hg i)
 rw [← integral_const_mul,← integral_add ((ic _ A.abs).const_mul 2) (ic _ B.abs)]
 apply integral_mono (ic _ C.abs) (((ic _ A.abs).const_mul 2).add (ic _ B.abs))
 intro z
 calc |a i z*w i z-g i z| = |(a i z-f i z)*w i z + (f i z*w i z-g i z)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by simp only [Pi.add_apply,abs_mul];rw [mul_comm 2];exact add_le_add (mul_le_mul_of_nonneg_left (hb i z) (abs_nonneg _)) le_rfl

end
end FrequencyIteration
open MeasureTheory Set Function Filter FrequencyIteration
open scoped Topology ComplexConjugate

theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
 classical
 dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2]
 intro n t p w hp hw hb e he
 let u := e/3^t
 have hu : 0<u := div_pos he (by positivity)
 refine ⟨u,hu,?_⟩
 intro R hC h0 hstep
 let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
 let model {k:ℕ} (v:Fin k→ℤ) (i:Fin n) (z:UnitAddCircle) := p i z*∏j,w (v j) i z
 have H {k:ℕ} (v:Fin k→ℤ) i : Continuous (model v i) := (hp i).mul (continuous_finsetProd _ (fun j _ => hw (v j) i))
 let Reach (k:ℕ) (v:Fin k→ℤ) := ∃ f,R k f ∧ (∑i,∫z,|model v i z-f i z| ∂μ) ≤ 3^k*u
 have hz : Reach 0 (fun i=>Fin.elim0 i) := by simpa [Reach,model,μ] using h0
 have hs k (v:Fin k→ℤ) (hk:k<t) (hv:Reach k v) : ∀ᶠ l:ℤ in atTop,Reach (k+1) (Fin.snoc v l) := by
   rcases hv with ⟨f,hf,hd⟩
   filter_upwards [hstep k hk f hf] with l hl
   rcases hl with ⟨g,hg,herr⟩
   have hm i z : model (Fin.snoc v l) i z = model v i z*w l i z := by
     simp [model,Fin.prod_univ_castSucc,mul_assoc]
   refine ⟨g,hg,?_⟩; simp only [hm]
   have hh := local_estimate (model v) f (w l) g (H v) (hC k f hf) (hw l) (hC _ g hg) (hb l)
   have hpow : (1:ℝ)≤3^k := one_le_pow₀ (by norm_num)
   rw [pow_succ];change (∑i,∫z,|f i z*w l i z-g i z| ∂μ)≤u at herr
   change (∑i,∫z,|model v i z*w l i z-g i z| ∂μ) ≤ 2*(∑i,∫z,|model v i z-f i z| ∂μ)+(∑i,∫z,|f i z*w l i z-g i z| ∂μ) at hh
   nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hu.le]
 obtain ⟨B,hB⟩ := finite_frequency_tree Reach hz hs
 refine ⟨B,?_⟩;intro L hL
 obtain ⟨g,hg,hfit⟩ := hB L hL
 refine ⟨g,hg,?_⟩
 simpa [u,model,μ, div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hfit
