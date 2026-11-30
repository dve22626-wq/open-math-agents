import OMAStatements.S_mo_447433

-- Source: https://mathoverflow.net/questions/447433
-- Credit: @dve22626-wq

/-! Both the objects and the arrows between any pair of objects are indexed by
bits. Composition and tensor product of arrows are addition modulo two. All
structural arrows are zero, but the twist at each object is its own bit. -/

open CategoryTheory MonoidalCategory

private abbrev Bits := ULift.{1} Bool

private instance bitCategory : Category.{0} Bits where
  Hom _ _ := Bool
  id _ := false
  comp f g := Bool.xor f g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private def bitIso (X Y : Bits) (b : Bool) : X ≅ Y where
  hom := b
  inv := b
  hom_inv_id := by cases b <;> rfl
  inv_hom_id := by cases b <;> rfl

private instance bitMonoidal : MonoidalCategory Bits where
  tensorObj X Y := ⟨Bool.xor X.down Y.down⟩
  whiskerLeft _ {_ _} f := f
  whiskerRight {_ _} f _ := f
  tensorUnit := ⟨false⟩
  associator _ _ _ := bitIso _ _ false
  leftUnitor _ := bitIso _ _ false
  rightUnitor _ := bitIso _ _ false
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f g h k := by
    change ((f ^^ g) ^^ (h ^^ k)) = ((f ^^ h) ^^ (g ^^ k))
    simp only [Bool.xor_left_comm, Bool.xor_comm]
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := by
    change (((f ^^ g) ^^ h) ^^ false) = (false ^^ (f ^^ (g ^^ h)))
    simp
  leftUnitor_naturality f := Bool.xor_comm f false
  rightUnitor_naturality f := Bool.xor_comm f false
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

private instance bitBraiding : BraidedCategory Bits where
  braiding _ _ := bitIso _ _ false
  braiding_naturality_right _ {_ _} f := Bool.xor_comm f false
  braiding_naturality_left f _ := Bool.xor_comm f false
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

private instance bitRigid : RightRigidCategory Bits where
  rightDual X := {
    rightDual := X
    exact := {
      coevaluation' := false
      evaluation' := false
      coevaluation_evaluation' := rfl
      evaluation_coevaluation' := rfl } }

private def bitTwist (X : Bits) : X ≅ X := bitIso X X X.down

private theorem bitTwist_axioms : OMA.S_mo_447433.IsTwist bitTwist := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> rfl
  · rintro ⟨b⟩
    cases b <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_447433.main := by
  intro natural
  let X : Bits := ⟨false⟩
  let Y : Bits := ⟨true⟩
  have h := natural Bits bitTwist bitTwist_axioms X Y (show X ⟶ Y from false)
  exact Bool.noConfusion h
