import OMAStatements.S_mo_119618

/-!
For the discrete group underlying `Circle^ℕ`, the identity on sequences extends
to a continuous quotient homomorphism onto the compact product. Composing with
the limit along a free ultrafilter gives the requested character. Sequences with
initial coordinates `1` and all subsequent coordinates `-1` witness discontinuity.

The compactification step is standard (Hindman and Strauss, *Algebra in the
Stone–Čech Compactification*, Chapter 4). Thomas and Zapletal, *On the Steinhaus
and Bergman properties for infinite products of finite groups*, Example 1.1,
describe the related ultrafilter homomorphism for products of a finite group.
-/

open Filter OMA.S_mo_119618
open scoped Topology

private def DiscreteSeq := ℕ → Circle
private noncomputable instance : Group DiscreteSeq := inferInstanceAs (Group (ℕ → Circle))
private instance : TopologicalSpace DiscreteSeq := ⊥
private instance : DiscreteTopology DiscreteSeq := ⟨rfl⟩

private def coords (g : DiscreteSeq) : ℕ → Circle := g
private noncomputable def project : StoneCech DiscreteSeq → (ℕ → Circle) :=
  stoneCechExtend (continuous_of_discreteTopology : Continuous coords)

private lemma continuous_project : Continuous project := continuous_stoneCechExtend _

@[simp] private lemma project_unit (g : DiscreteSeq) : project (stoneCechUnit g) = coords g :=
  stoneCechExtend_stoneCechUnit _ _

private lemma project_left (g : DiscreteSeq) (y : StoneCech DiscreteSeq) :
    project (leftMul g y) = coords g * project y := by
  apply congrFun (stoneCech_hom_ext (g₁ := fun w => project (leftMul g w))
    (g₂ := fun w => coords g * project w)
    (continuous_project.comp (continuous_stoneCechExtend _))
    (continuous_const.mul continuous_project) ?_) y
  funext h
  simp only [Function.comp_apply, leftMul, stoneCechExtend_stoneCechUnit, project_unit]
  rfl

private lemma project_mul (x y : StoneCech DiscreteSeq) :
    project (stoneCechMul x y) = project x * project y := by
  apply congrFun (stoneCech_hom_ext (g₁ := fun w => project (stoneCechMul w y))
    (g₂ := fun w => project w * project y)
    (continuous_project.comp (continuous_stoneCechExtend _))
    (continuous_project.mul continuous_const) ?_) x
  funext g
  simp only [Function.comp_apply, stoneCechMul, stoneCechExtend_stoneCechUnit, project_unit,
    project_left]

private noncomputable def limitChar (v : ℕ → Circle) : Circle :=
  ((Ultrafilter.of (atTop : Filter ℕ)).map v).lim

private lemma tendsto_limitChar (v : ℕ → Circle) :
    Tendsto v (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ) (𝓝 (limitChar v)) :=
  ((Ultrafilter.of (atTop : Filter ℕ)).map v).le_nhds_lim

private lemma limitChar_mul (v w : ℕ → Circle) : limitChar (v*w) = limitChar v * limitChar w :=
  tendsto_nhds_unique (tendsto_limitChar (v*w)) ((tendsto_limitChar v).mul (tendsto_limitChar w))

private lemma limitChar_eventually {v : ℕ → Circle} {c : Circle} (h : ∀ᶠ i in atTop, v i = c) :
    limitChar v = c := by
  apply tendsto_nhds_unique (tendsto_limitChar v)
  apply tendsto_const_nhds.congr'
  filter_upwards [h.filter_mono (Ultrafilter.of_le atTop)] with i hi using hi.symm

private lemma discontinuous_limitChar : ¬ Continuous limitChar := by
  intro hc
  let a : Circle := 1
  let b : Circle := -a
  have hab : a ≠ b := (Circle.neg_ne_self a).symm
  let row (m i : ℕ) : Circle := if i < m then a else b
  have hrow : Tendsto row atTop (𝓝 (fun _ : ℕ => a)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with m hm
    simp [row, hm]
  have htail (m : ℕ) : limitChar (row m) = b := by
    apply limitChar_eventually
    filter_upwards [eventually_ge_atTop m] with i hi
    simp [row, not_lt.mpr hi]
  have hone : limitChar (fun _ : ℕ => a) = a := limitChar_eventually (Eventually.of_forall fun _ => rfl)
  have ht := (hc.tendsto (fun _ : ℕ => a)).comp hrow
  rw [hone] at ht
  have hb : Tendsto (limitChar ∘ row) atTop (𝓝 b) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun m => (htail m).symm)
  exact hab (tendsto_nhds_unique ht hb)

theorem OMA.solution : type_of% @OMA.S_mo_119618.main := by
  refine ⟨DiscreteSeq, inferInstance, inferInstance, inferInstance, limitChar ∘ project, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply, project_mul, limitChar_mul]
  · have hsurj : Function.Surjective project := fun v => ⟨stoneCechUnit (show DiscreteSeq from v), project_unit _⟩
    exact fun h => discontinuous_limitChar ((Topology.IsQuotientMap.of_surjective_continuous hsurj continuous_project).continuous_iff.mpr h)
