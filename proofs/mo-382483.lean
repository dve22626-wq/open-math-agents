import OMAStatements.S_mo_382483

/-!
A reversible three-state path with middle-to-end rate 100 gives increasing
square-root Dirichlet energy at time zero. The relative densities are explicit
linear combinations of the two nonconstant eigenmodes.

Source: https://mathoverflow.net/questions/382483
-/

namespace MarkovWitness

open scoped BigOperators

def R (i j : Fin 3) : ℝ := ![![0, 1, 0], ![100, 0, 100], ![0, 1, 0]] i j

def weight (i : Fin 3) : ℝ := ![100, 1, 100] i

noncomputable def stat (i : Fin 3) : ℝ := weight i / 201

noncomputable def F (t : ℝ) (i : Fin 3) : ℝ :=
  ![(3716 / 201 : ℝ) + (5 / 402 : ℝ) * Real.exp (-201 * t) - (35 / 2 : ℝ) * Real.exp (-t),
    (3716 / 201 : ℝ) - 200 * (5 / 402 : ℝ) * Real.exp (-201 * t),
    (3716 / 201 : ℝ) + (5 / 402 : ℝ) * Real.exp (-201 * t) + (35 / 2 : ℝ) * Real.exp (-t)] i

noncomputable def F' (t : ℝ) (i : Fin 3) : ℝ :=
  ![(-5 / 2 : ℝ) * Real.exp (-201 * t) + (35 / 2 : ℝ) * Real.exp (-t),
    500 * Real.exp (-201 * t),
    (-5 / 2 : ℝ) * Real.exp (-201 * t) - (35 / 2 : ℝ) * Real.exp (-t)] i

noncomputable def p (t : ℝ) (i : Fin 3) : ℝ := weight i * F t i / 3716

theorem nonnegR (i j : Fin 3) : 0 ≤ R i j := by
  fin_cases i <;> fin_cases j <;> norm_num [R]

theorem irreducibleR (i j : Fin 3) :
    Relation.ReflTransGen (fun x y => 0 < R x y) i j := by
  have enter (x : Fin 3) : Relation.ReflTransGen (fun x y => 0 < R x y) x 1 := by
    fin_cases x
    · exact Relation.ReflTransGen.single (by norm_num [R])
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by norm_num [R])
  have leave (x : Fin 3) : Relation.ReflTransGen (fun x y => 0 < R x y) 1 x := by
    fin_cases x
    · exact Relation.ReflTransGen.single (by norm_num [R])
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by norm_num [R])
  exact (enter i).trans (leave j)

theorem posStat (i : Fin 3) : 0 < stat i := by
  fin_cases i <;> norm_num [stat, weight]

theorem sumStat : ∑ i, stat i = 1 := by
  norm_num [stat, weight, Fin.sum_univ_succ]

theorem balance (i j : Fin 3) : stat i * R i j = stat j * R j i := by
  fin_cases i <;> fin_cases j <;> norm_num [stat, weight, R]

theorem F0 (i : Fin 3) : F 0 i = ![(1 : ℝ), 16, 36] i := by
  fin_cases i <;> norm_num [F]

theorem F'0 (i : Fin 3) : F' 0 i = ![(15 : ℝ), 500, -20] i := by
  fin_cases i <;> norm_num [F']

theorem nonnegP0 (i : Fin 3) : 0 ≤ p 0 i := by
  fin_cases i <;> norm_num [p, F0, weight]

theorem sumP0 : ∑ i, p 0 i = 1 := by
  norm_num [p, F0, weight, Fin.sum_univ_succ]

theorem ratio (t : ℝ) (i : Fin 3) : p t i / stat i = (201 / 3716 : ℝ) * F t i := by
  fin_cases i <;> norm_num [p, stat, weight] <;> ring

private theorem derivExpMul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)

theorem derivF (t : ℝ) (i : Fin 3) : HasDerivAt (fun s => F s i) (F' t i) t := by
  have fast := derivExpMul (-201) t
  have slow : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1 * Real.exp (-t)) t := by
    simpa only [neg_one_mul] using derivExpMul (-1) t
  fin_cases i
  · change HasDerivAt
      (fun s => 3716 / 201 + (5 / 402 : ℝ) * Real.exp (-201 * s) - (35 / 2 : ℝ) * Real.exp (-s))
      ((-5 / 2 : ℝ) * Real.exp (-201 * t) + (35 / 2 : ℝ) * Real.exp (-t)) t
    have h : (5 / 402 : ℝ) * (-201 * Real.exp (-201 * t)) - (35 / 2 : ℝ) * (-1 * Real.exp (-t)) =
        (-5 / 2 : ℝ) * Real.exp (-201 * t) + (35 / 2 : ℝ) * Real.exp (-t) := by ring
    rw [← h]
    exact ((fast.const_mul (5 / 402 : ℝ)).const_add (3716 / 201 : ℝ)).sub
      (slow.const_mul (35 / 2 : ℝ))
  · change HasDerivAt
      (fun s => 3716 / 201 - 200 * (5 / 402 : ℝ) * Real.exp (-201 * s)) (500 * Real.exp (-201 * t)) t
    have h : 0 - (200 * (5 / 402 : ℝ)) * (-201 * Real.exp (-201 * t)) =
        500 * Real.exp (-201 * t) := by ring
    rw [← h]
    exact (hasDerivAt_const t (3716 / 201 : ℝ)).sub (fast.const_mul (200 * (5 / 402 : ℝ)))
  · change HasDerivAt
      (fun s => 3716 / 201 + (5 / 402 : ℝ) * Real.exp (-201 * s) + (35 / 2 : ℝ) * Real.exp (-s))
      ((-5 / 2 : ℝ) * Real.exp (-201 * t) - (35 / 2 : ℝ) * Real.exp (-t)) t
    have h : (5 / 402 : ℝ) * (-201 * Real.exp (-201 * t)) + (35 / 2 : ℝ) * (-1 * Real.exp (-t)) =
        (-5 / 2 : ℝ) * Real.exp (-201 * t) - (35 / 2 : ℝ) * Real.exp (-t) := by ring
    rw [← h]
    exact ((fast.const_mul (5 / 402 : ℝ)).const_add (3716 / 201 : ℝ)).add
      (slow.const_mul (35 / 2 : ℝ))

private theorem forwardValue (t : ℝ) (i : Fin 3) :
    weight i * F' t i / 3716 = ∑ j, (p t j * R j i - p t i * R i j) := by
  fin_cases i <;> norm_num [R, weight, p, F, F', Fin.sum_univ_succ] <;> ring

theorem forward (t : ℝ) (_ : 0 ≤ t) (i : Fin 3) :
    HasDerivWithinAt (fun s => p s i)
      (∑ j, (p t j * R j i - p t i * R i j)) (Set.Ici 0) t := by
  rw [← forwardValue]
  exact (((derivF t i).const_mul (weight i)).div_const 3716).hasDerivWithinAt

end MarkovWitness

namespace MarkovEnergy

/-- Initial derivative of the two edge contributions on the three-state path. -/
private theorem grows_at_zero (a b c : ℝ → ℝ)
    (ha : HasDerivAt a 15 0) (hb : HasDerivAt b 500 0) (hc : HasDerivAt c (-20) 0)
    (ha0 : a 0 = 1) (hb0 : b 0 = 16) (hc0 : c 0 = 36) :
    ¬ AntitoneOn
      (fun t => (Real.sqrt (b t) - Real.sqrt (a t)) ^ 2 +
        (Real.sqrt (c t) - Real.sqrt (b t)) ^ 2) (Set.Ici 0) := by
  have da : HasDerivAt (fun t => Real.sqrt (a t)) (15 / 2) 0 := by
    convert ha.sqrt (by rw [ha0]; norm_num) using 1
    norm_num [ha0]
  have db : HasDerivAt (fun t => Real.sqrt (b t)) (125 / 2) 0 := by
    convert hb.sqrt (by rw [hb0]; norm_num) using 1
    norm_num [hb0]
  have dc : HasDerivAt (fun t => Real.sqrt (c t)) (-5 / 3) 0 := by
    convert hc.sqrt (by rw [hc0]; norm_num) using 1
    norm_num [hc0]
  have de : HasDerivAt
      (fun t => (Real.sqrt (b t) - Real.sqrt (a t)) ^ 2 +
        (Real.sqrt (c t) - Real.sqrt (b t)) ^ 2) (220 / 3) 0 := by
    have result := ((db.sub da).pow 2).add ((dc.sub db).pow 2)
    norm_num [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, ha0, hb0, hc0] at result
    exact result
  intro antitone
  have nonpositive := de.hasDerivWithinAt.nonpos_of_antitoneOn
    (uniqueDiffWithinAt_iff_accPt.mp (uniqueDiffWithinAt_Ici 0)) antitone
  norm_num at nonpositive

end MarkovEnergy

namespace MarkovEnergy

open MarkovWitness

private lemma edge_scale (x y : ℝ) :
    (Real.sqrt ((201 / 3716 : ℝ) * x) - Real.sqrt ((201 / 3716 : ℝ) * y)) ^ 2 =
      (201 / 3716 : ℝ) * (Real.sqrt x - Real.sqrt y) ^ 2 := by
  have h : 0 ≤ (201 / 3716 : ℝ) := by norm_num
  rw [Real.sqrt_mul h, Real.sqrt_mul h, ← mul_sub, mul_pow, Real.sq_sqrt h]

private lemma energy_formula (t : ℝ) :
    (∑ i, ∑ j, R i j * (Real.sqrt (p t j / stat j) -
      Real.sqrt (p t i / stat i)) ^ 2 * stat i) =
      (200 / 3716 : ℝ) * ((Real.sqrt (F t 1) - Real.sqrt (F t 0)) ^ 2 +
        (Real.sqrt (F t 2) - Real.sqrt (F t 1)) ^ 2) := by
  simp_rw [ratio, edge_scale]
  norm_num [Fin.sum_univ_succ, R, stat, weight]
  ring

end MarkovEnergy

open MarkovWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382483.main) := by
  intro universal
  have monotonic := universal (Fin 3) R stat p nonnegR irreducibleR posStat sumStat
    balance nonnegP0 sumP0 forward
  have positive : 0 < (200 / 3716 : ℝ) := by norm_num
  apply MarkovEnergy.grows_at_zero (fun t => F t 0) (fun t => F t 1) (fun t => F t 2)
  · simpa [F'0] using derivF 0 0
  · simpa [F'0] using derivF 0 1
  · simpa [F'0] using derivF 0 2
  · simpa using F0 0
  · simpa using F0 1
  · simpa using F0 2
  · intro a ha b hb hab
    have bound := monotonic ha hb hab
    dsimp only at bound
    rw [MarkovEnergy.energy_formula, MarkovEnergy.energy_formula] at bound
    exact (mul_le_mul_iff_right₀ positive).mp bound
