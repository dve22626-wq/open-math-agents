import OMAStatements.S_mse_384902

/-!
# A finite local Artin algebra outside the monomial-quotient family

Source: https://math.stackexchange.com/questions/384902
Credit: @dve22626-wq

The radical has generators with squares u, v and u+v. Their three image
lines are intrinsic. Every algebra automorphism fixes the lines after six
iterations, and then acts by the same scalar on u and v. In a quotient
of a monomial subalgebra, polynomial scaling separates all the surviving
exponents over an infinite field. Two independent elements cannot have
the same weight for every scaling.
-/

namespace MSE384902

variable {k : Type} [Field k]

def Rad (k : Type) [Field k] := k × k × k × k × k
  deriving AddCommGroup, Module k

def Rad.coords (a : Rad k) : k × k × k × k × k := a

theorem Rad.coords_injective : Function.Injective (Rad.coords (k := k)) :=
  fun _ _ h => h

@[simp] theorem Rad.coords_zero : (0 : Rad k).coords = 0 := rfl
@[simp] theorem Rad.coords_add (a b : Rad k) : (a + b).coords = a.coords + b.coords := rfl
@[simp] theorem Rad.coords_smul (t : k) (a : Rad k) : (t • a).coords = t • a.coords := rfl

private def product (a b : Rad k) : Rad k :=
  (0, 0, 0, a.1 * b.1 + a.2.2.1 * b.2.2.1,
    a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1)

private theorem product_coords (a b : Rad k) :
    (product a b).coords =
      (0, 0, 0, a.coords.1 * b.coords.1 + a.coords.2.2.1 * b.coords.2.2.1,
       a.coords.2.1 * b.coords.2.1 + a.coords.2.2.1 * b.coords.2.2.1) := rfl

instance : NonUnitalCommRing (Rad k) where
  mul := product
  zero_mul a := by
    change product 0 a = 0
    apply Rad.coords_injective
    simp [product_coords]
  mul_zero a := by
    change product a 0 = 0
    apply Rad.coords_injective
    simp [product_coords]
  mul_comm a b := by
    change product a b = product b a
    apply Rad.coords_injective
    simp [product_coords, mul_comm]
  mul_assoc a b c := by
    change product (product a b) c = product a (product b c)
    apply Rad.coords_injective
    simp [product_coords]
  left_distrib a b c := by
    change product a (b + c) = product a b + product a c
    apply Rad.coords_injective
    ext <;> simp [product_coords, mul_add] <;> ring
  right_distrib a b c := by
    change product (a + b) c = product a c + product b c
    apply Rad.coords_injective
    ext <;> simp [product_coords, add_mul] <;> ring

instance : SMulCommClass k (Rad k) (Rad k) where
  smul_comm t a b := by
    change t • product a b = product a (t • b)
    apply Rad.coords_injective
    ext <;> simp [product_coords, smul_eq_mul] <;> ring

instance : IsScalarTower k (Rad k) (Rad k) where
  smul_assoc t a b := by
    change product (t • a) b = t • product a b
    apply Rad.coords_injective
    ext <;> simp [product_coords, smul_eq_mul] <;> ring

abbrev A (k : Type) [Field k] := Unitization k (Rad k)

instance : Module.Finite k (Rad k) := by
  change Module.Finite k (k × k × k × k × k)
  infer_instance

instance : Module.Finite k (A k) :=
  Module.Finite.equiv (Unitization.linearEquiv k k (Rad k)).symm

theorem radical_nilpotent (a : Rad k) : IsNilpotent (a : A k) := by
  refine ⟨3, ?_⟩
  rw [pow_succ, pow_two, ← Unitization.inr_mul, ← Unitization.inr_mul]
  have h : (a * a) * a = 0 := by
    change product (product a a) a = 0
    apply Rad.coords_injective
    simp [product_coords]
  rw [h, Unitization.inr_zero]

theorem unit_of_scalar_ne (a : A k) (h : a.fst ≠ 0) : IsUnit a := by
  rw [← Unitization.inl_fst_add_inr_snd_eq a]
  apply (radical_nilpotent a.snd).isUnit_add_left_of_commute
  · exact (isUnit_iff_ne_zero.mpr h).map (Unitization.inlRingHom k (Rad k))
  · exact Commute.all _ _

instance : IsLocalRing (A k) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  by_cases h : a.fst = 0
  · right
    apply unit_of_scalar_ne
    change 1 - a.fst ≠ 0
    simp [h]
  · exact Or.inl (unit_of_scalar_ne a h)

theorem artinian : IsArtinianRing (A k) := isArtinian_of_tower k inferInstance

/-- The two coordinates in the square of the radical that a fixed multiplier can reach. -/
def reachable (a b c : k) : Set (k × k) :=
  {p | ∃ x y z : k, a*x + c*z = p.1 ∧ b*y + c*z = p.2}

def horizontal : Set (k × k) := {p | p.2 = 0}
def vertical : Set (k × k) := {p | p.1 = 0}
def diagonal : Set (k × k) := {p | p.1 = p.2}

theorem reachable_types (a b c : k) :
    reachable a b c = {0} ∨ reachable a b c = horizontal ∨
    reachable a b c = vertical ∨ reachable a b c = diagonal ∨
    reachable a b c = Set.univ := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  · left
    subst a; subst b; subst c
    ext ⟨r,s⟩
    simp [reachable, Prod.ext_iff, eq_comm]
  · right; right; right; left
    subst a; subst b
    ext ⟨r,s⟩
    change (∃ x y z : k, 0*x + c*z = r ∧ 0*y + c*z = s) ↔ r = s
    constructor
    · rintro ⟨_, _, z, hr, hs⟩
      simpa using hr.symm.trans (by simpa using hs)
    · rintro rfl
      exact ⟨0, 0, r/c, by field_simp; ring, by field_simp; ring⟩
  · right; right; left
    subst a; subst c
    ext ⟨r,s⟩
    change (∃ x y z : k, 0*x + 0*z = r ∧ b*y + 0*z = s) ↔ r = 0
    constructor
    · rintro ⟨x, y, z, hr, _⟩
      simpa using hr.symm
    · rintro rfl
      exact ⟨0, s/b, 0, by simp, by field_simp; ring⟩
  · right; right; right; right
    subst a
    apply Set.eq_univ_of_forall
    rintro ⟨r,s⟩
    exact ⟨0, (s-r)/b, r/c, by field_simp; ring, by field_simp; ring⟩
  · right; left
    subst b; subst c
    ext ⟨r,s⟩
    change (∃ x y z : k, a*x + 0*z = r ∧ 0*y + 0*z = s) ↔ s = 0
    constructor
    · rintro ⟨x, y, z, _, hs⟩
      simpa using hs.symm
    · rintro rfl
      exact ⟨r/a, 0, 0, by field_simp; ring, by simp⟩
  · right; right; right; right
    subst b
    apply Set.eq_univ_of_forall
    rintro ⟨r,s⟩
    exact ⟨(r-s)/a, 0, s/c, by field_simp; ring, by field_simp; ring⟩
  all_goals
    right; right; right; right
    apply Set.eq_univ_of_forall
    rintro ⟨r,s⟩
    exact ⟨r/a, s/b, 0, by field_simp; ring, by field_simp; ring⟩

def plane (p : k × k) : A k := Unitization.inr ((0,0,0,p.1,p.2) : Rad k)

@[simp] theorem plane_zero : plane (0 : k × k) = 0 := rfl

theorem plane_injective : Function.Injective (plane (k := k)) := by
  intro p q h
  have hr := Unitization.inr_injective h
  exact Prod.ext (congrArg (fun a : Rad k => a.2.2.2.1) hr)
    (congrArg (fun a : Rad k => a.2.2.2.2) hr)

def nilProducts (a : A k) : Set (A k) := {v | ∃ b, IsNilpotent b ∧ a * b = v}

theorem nil_iff (a : A k) : IsNilpotent a ↔ a.fst = 0 := by
  constructor
  · intro hn
    by_contra h
    exact (unit_of_scalar_ne a h).not_isNilpotent hn
  · intro hz
    have h : a = (a.snd : A k) := Unitization.ext hz rfl
    rw [h]
    exact radical_nilpotent _

theorem nilProducts_coords (a : Rad k) :
    nilProducts (a : A k) = plane '' reachable a.1 a.2.1 a.2.2.1 := by
  ext v
  constructor
  · rintro ⟨b, hb, rfl⟩
    have he : b = (b.snd : A k) := Unitization.ext ((nil_iff b).mp hb) rfl
    obtain ⟨b', rfl⟩ : ∃ t : Rad k, b = (t : A k) := ⟨b.snd, he⟩
    rw [← Unitization.inr_mul]
    exact ⟨((product a b').2.2.2.1, (product a b').2.2.2.2),
      ⟨b'.1, b'.2.1, b'.2.2.1, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨r,s⟩, ⟨x,y,z,hr,hs⟩, rfl⟩
    let b : Rad k := (x,y,z,0,0)
    refine ⟨(b : A k), radical_nilpotent b, ?_⟩
    rw [← Unitization.inr_mul]
    change _ = r at hr
    change _ = s at hs
    subst r; subst s
    rfl

theorem map_nilProducts (f : A k ≃ₐ[k] A k) (a : A k) :
    f '' nilProducts a = nilProducts (f a) := by
  ext v
  constructor
  · rintro ⟨_, ⟨b,hb,rfl⟩,rfl⟩
    exact ⟨f b,hb.map f,(map_mul f a b).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨a * f.symm b, ⟨_,hb.map f.symm,rfl⟩, by simp⟩

def layer : Set (A k) := {v | ∃ a : A k, IsNilpotent a ∧ v ∈ nilProducts a}

theorem layer_eq : layer (k := k) = Set.range plane := by
  ext v
  constructor
  · rintro ⟨a,ha,hv⟩
    have he : a = (a.snd : A k) := Unitization.ext ((nil_iff a).mp ha) rfl
    obtain ⟨a',rfl⟩ : ∃ t : Rad k, a = (t : A k) := ⟨a.snd,he⟩
    rw [nilProducts_coords] at hv
    obtain ⟨p,_,hp⟩ := hv
    exact ⟨p,hp⟩
  · rintro ⟨⟨r,s⟩,rfl⟩
    let a : Rad k := (1,1,0,0,0)
    refine ⟨(a : A k),radical_nilpotent a,?_⟩
    rw [nilProducts_coords]
    exact ⟨(r,s), ⟨r,s,0,by simp [a],by simp [a]⟩, rfl⟩

theorem map_layer (f : A k ≃ₐ[k] A k) : f '' layer = layer := by
  ext v
  constructor
  · rintro ⟨y,⟨a,ha,hy⟩,rfl⟩
    exact ⟨f a, ha.map f, (map_nilProducts f a) ▸ Set.mem_image_of_mem f hy⟩
  · rintro ⟨a,ha,hv⟩
    have hm : f.symm v ∈ nilProducts (f.symm a) := by
      rw [← map_nilProducts]
      exact Set.mem_image_of_mem f.symm hv
    exact ⟨f.symm v,⟨f.symm a,ha.map f.symm,hm⟩,by simp⟩

def axis (i : Fin 3) : Set (k × k) := ![horizontal,vertical,diagonal] i
def axisLine (i : Fin 3) : Set (A k) := plane '' axis i
def generator (i : Fin 3) : Rad k := ![(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)] i

theorem axis_generated (i : Fin 3) :
    nilProducts (generator (k := k) i : A k) = axisLine i := by
  rw [nilProducts_coords]
  apply congrArg (Set.image plane)
  fin_cases i <;> ext ⟨r,s⟩ <;>
    simp [generator, axis, reachable, horizontal, vertical, diagonal, eq_comm]

theorem axisLine_ne_zero (i : Fin 3) : axisLine (k := k) i ≠ {0} := by
  have node (p : k × k) (hp : p ∈ axis i) (hn : p ≠ 0) : axisLine (k := k) i ≠ {0} := by
    intro he
    have hm : plane p ∈ axisLine i := Set.mem_image_of_mem plane hp
    rw [he, Set.mem_singleton_iff] at hm
    exact hn (plane_injective (hm.trans (show (0 : A k) = plane (0 : k × k) from rfl)))
  fin_cases i
  · exact node (1,0) rfl (by simp)
  · exact node (0,1) rfl (by simp)
  · exact node (1,1) rfl (by simp)

theorem axisLine_ne_layer (i : Fin 3) : axisLine (k := k) i ≠ layer := by
  have missing (p : k × k) (hp : p ∉ axis i) : axisLine (k := k) i ≠ layer := by
    intro he
    have hl : plane p ∈ layer := by rw [layer_eq]; exact Set.mem_range_self p
    have hm : plane p ∈ axisLine i := he.symm ▸ hl
    obtain ⟨q,hq,heq⟩ := hm
    exact hp (plane_injective heq ▸ hq)
  fin_cases i
  · exact missing (0,1) one_ne_zero
  · exact missing (1,0) one_ne_zero
  · exact missing (1,0) one_ne_zero

theorem map_axisLine (f : A k ≃ₐ[k] A k) (i : Fin 3) :
    ∃ j : Fin 3, f '' axisLine i = axisLine j := by
  have pre (s t : Set (A k)) (h : f '' s = f '' t) : s = t :=
    Set.image_injective.mpr f.injective h
  have notzero : f '' axisLine i ≠ {0} := by
    intro h
    exact axisLine_ne_zero i (pre _ _ (by simpa using h))
  have notall : f '' axisLine i ≠ layer := by
    intro h
    exact axisLine_ne_layer i (pre _ _ (h.trans (map_layer f).symm))
  let g : A k := f (generator (k := k) i : A k)
  have hg : IsNilpotent g := (radical_nilpotent _).map f
  have he : g = (g.snd : A k) := Unitization.ext ((nil_iff _).mp hg) rfl
  have hm : f '' axisLine i = plane '' reachable g.snd.1 g.snd.2.1 g.snd.2.2.1 := by
    rw [← axis_generated, map_nilProducts]
    change nilProducts g = _
    conv_lhs => rw [he]
    exact nilProducts_coords _
  rcases reachable_types g.snd.1 g.snd.2.1 g.snd.2.2.1 with h|h|h|h|h
  · exfalso
    apply notzero
    simpa [h] using hm
  · exact ⟨0, hm.trans (congrArg (Set.image plane) h)⟩
  · exact ⟨1, hm.trans (congrArg (Set.image plane) h)⟩
  · exact ⟨2, hm.trans (congrArg (Set.image plane) h)⟩
  · exfalso
    apply notall
    simpa [h,layer_eq] using hm

theorem axis_injective : Function.Injective (axisLine (k := k)) := by
  intro i j h
  have he : axis (k := k) i = axis j := Set.image_injective.mpr plane_injective h
  have hu := Set.ext_iff.mp he ((1,0) : k × k)
  have hv := Set.ext_iff.mp he ((0,1) : k × k)
  clear h he
  fin_cases i <;> fin_cases j <;> simp_all [axis,horizontal,vertical,diagonal]

theorem iterate_axis (f : A k ≃ₐ[k] A k) (i : Fin 3) :
    (f : A k → A k)^[6] '' axisLine i = axisLine i := by
  classical
  choose p hp using map_axisLine f
  have hpi : Function.Injective p := by
    intro i j hij
    apply axis_injective (k := k)
    apply Set.image_injective.mpr f.injective
    rw [hp i, hp j, hij]
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective p ⟨hpi,Finite.surjective_of_injective hpi⟩
  have h6 (i : Fin 3) : (e^[6]) i = i := by
    have hc : e^6 = 1 := by simpa [Fintype.card_perm, Nat.factorial] using (pow_card_eq_one (x := e))
    rw [← Equiv.Perm.coe_pow, hc]
    rfl
  have iter (n : ℕ) (j : Fin 3) :
      (f : A k → A k)^[n] '' axisLine j = axisLine ((e^[n]) j) := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ, Set.image_comp, hp, ih, Function.iterate_succ_apply]
      rfl
  simpa only [h6] using iter 6 i

theorem plane_add (p q : k × k) : plane (p+q) = plane p + plane q := by
  apply Unitization.ext
  · change (0 : k) = 0+0
    simp
  · apply Rad.coords_injective
    change (0,0,0,(p+q).1,(p+q).2) =
      ((0,0,0,p.1,p.2) : k × k × k × k × k) + (0,0,0,q.1,q.2)
    ext <;> first | rfl | exact (zero_add (0 : k)).symm

theorem plane_smul (t : k) (p : k × k) : plane (t • p) = t • plane p := by
  apply Unitization.ext
  · change (0 : k) = t * 0
    simp
  · apply Rad.coords_injective
    change (0,0,0,(t • p).1,(t • p).2) = t • ((0,0,0,p.1,p.2) : k × k × k × k × k)
    ext <;> simp

def u (k : Type) [Field k] : A k := plane (1,0)
def v (k : Type) [Field k] : A k := plane (0,1)

theorem plane_independent (t : k) : v k ≠ t • u k := by
  intro h
  change plane (0,1) = t • plane ((1,0) : k × k) at h
  rw [← plane_smul] at h
  have bad := congrArg Prod.snd (plane_injective h)
  simp at bad

theorem u_ne_zero : u k ≠ 0 := by
  intro h
  have bad := congrArg Prod.fst (plane_injective (h.trans plane_zero.symm))
  simp at bad

theorem common_weight (f : A k ≃ₐ[k] A k) :
    ∃ t : k, (f : A k → A k)^[6] (u k) = t • u k ∧
      (f : A k → A k)^[6] (v k) = t • v k := by
  let g := (f : A k → A k)^[6]
  have keep (i : Fin 3) {x : A k} (h : x ∈ axisLine i) : g x ∈ axisLine i := by
    rw [← iterate_axis f i]
    exact Set.mem_image_of_mem _ h
  have hu : u k ∈ axisLine 0 := ⟨(1,0),rfl,rfl⟩
  have hv : v k ∈ axisLine 1 := ⟨(0,1),rfl,rfl⟩
  have add_uv : u k + v k = plane (1,1) := by
    unfold u v; rw [← plane_add]; congr 1; ext <;> simp
  have hd : u k + v k ∈ axisLine 2 := ⟨(1,1),rfl,add_uv.symm⟩
  obtain ⟨⟨a,b⟩,hb,hu'⟩ := keep 0 hu
  obtain ⟨⟨c,d⟩,hc,hv'⟩ := keep 1 hv
  obtain ⟨⟨m,n⟩,hm,hd'⟩ := keep 2 hd
  change b = 0 at hb; change c = 0 at hc; change m = n at hm
  subst b; subst c; subst n
  have hadd : g (u k + v k) = g (u k) + g (v k) := by
    simp [g,map_add]
  rw [hadd,← hu',← hv',← plane_add] at hd'
  have eqpair := plane_injective hd'
  have hma := congrArg Prod.fst eqpair
  have hmd := congrArg Prod.snd eqpair
  simp at hma hmd
  subst a; subst d
  refine ⟨m,?_,?_⟩
  · change g (u k) = m • plane ((1,0) : k × k)
    rw [← hu', ← plane_smul]; congr 1; ext <;> simp
  · change g (v k) = m • plane ((0,1) : k × k)
    rw [← hv', ← plane_smul]; congr 1; ext <;> simp

end MSE384902


namespace MSE384902
open Polynomial

variable {k : Type} [Field k]

noncomputable abbrev mono (k : Type) [Field k] (S : Set ℕ) : Subalgebra k k[X] :=
  Algebra.adjoin k ((fun s : ℕ => (X : k[X])^s) '' S)

theorem power_mem {S : Set ℕ} {p : k[X]} (hp : p ∈ mono k S)
    {n : ℕ} (hn : p.coeff n ≠ 0) : (X : k[X])^n ∈ mono k S := by
  induction hp using Algebra.adjoin_induction generalizing n with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    by_cases h : i = n
    · subst i; exact Algebra.subset_adjoin ⟨_,hi,rfl⟩
    · simp [coeff_X_pow,Ne.symm h] at hn
  | algebraMap a =>
    by_cases h : n = 0
    · subst n; simp
    · change (C a).coeff n ≠ 0 at hn
      simp [coeff_C,h] at hn
  | add p q hp hq ip iq =>
    by_cases h : p.coeff n = 0
    · exact iq (by simpa [coeff_add,h] using hn)
    · exact ip h
  | mul p q hp hq ip iq =>
    rw [coeff_mul] at hn
    obtain ⟨⟨i,j⟩,hij,hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hs : i+j=n := by simpa using hij
    rw [← hs,pow_add]
    exact (mono k S).mul_mem (ip (left_ne_zero_of_mul hpq)) (iq (right_ne_zero_of_mul hpq))

def survives (k : Type) [Field k] (S : Set ℕ) (N n : ℕ) : Prop :=
  ¬ (N ≤ n ∧ (X : k[X])^(n-N) ∈ mono k S)

theorem coeff_vanish_of_multiple {S : Set ℕ} {N n : ℕ} (v : mono k S)
    (h : survives k S N n) : ((v : k[X]) * X^N).coeff n = 0 := by
  rw [coeff_mul_X_pow']
  split_ifs with hle
  · by_contra hn
    exact h ⟨hle, power_mem v.property hn⟩
  · rfl

theorem mem_multiple_of_vanish {S : Set ℕ} {N : ℕ} (p : mono k S)
    (h : ∀ n, survives k S N n → (p : k[X]).coeff n = 0) :
    ∃ q : mono k S, (p : k[X]) = (q : k[X]) * X^N := by
  classical
  let t := (p : k[X]).support
  let q : k[X] := ∑ n ∈ t, C ((p : k[X]).coeff n) * X^(n-N)
  have ex (n : ℕ) (hn : n ∈ t) : N ≤ n ∧ (X : k[X])^(n-N) ∈ mono k S := by
    by_contra he
    exact Polynomial.mem_support_iff.mp hn (h n he)
  have hq : q ∈ mono k S := by
    apply (mono k S).sum_mem
    intro n hn
    exact (mono k S).mul_mem ((mono k S).algebraMap_mem _) (ex n hn).2
  refine ⟨⟨q,hq⟩,?_⟩
  change (p : k[X]) = (∑ n ∈ t, C ((p : k[X]).coeff n) * X^(n-N)) * X^N
  rw [Finset.sum_mul]
  calc
    _ = ∑ n ∈ t, C ((p : k[X]).coeff n) * X^n := (sum_C_mul_X_pow_eq _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (ex n hn).1]

noncomputable def scale (s : k) : k[X] →ₐ[k] k[X] := aeval (C s * X)

theorem scale_coeff (p : k[X]) (s : k) (n : ℕ) :
    (scale s p).coeff n = s^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, coeff_add, hp, hq, mul_add]
  | monomial j a =>
    simp only [scale, aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      coeff_C_mul, coeff_X_pow, coeff_monomial]
    split_ifs <;> simp_all [mul_comm]

theorem scale_mem (s : k) {S : Set ℕ} {p : k[X]} (hp : p ∈ mono k S) :
    scale s p ∈ mono k S := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    change (aeval (C s * X) ((X : k[X])^i)) ∈ mono k S
    rw [aeval_X_pow,mul_pow,← C_pow]
    exact (mono k S).mul_mem ((mono k S).algebraMap_mem _) (Algebra.subset_adjoin ⟨_,hi,rfl⟩)
  | algebraMap a => rw [AlgHom.commutes]; exact (mono k S).algebraMap_mem _
  | add p q hp hq ip iq => rw [map_add]; exact add_mem ip iq
  | mul p q hp hq ip iq => rw [map_mul]; exact mul_mem ip iq

noncomputable def scaleSub (S : Set ℕ) (s : k) : mono k S →ₐ[k] mono k S :=
  ((scale s).comp (mono k S).val).codRestrict (mono k S) (fun p => scale_mem s p.property)

noncomputable def scaleEquiv (S : Set ℕ) (s : k) (hs : s ≠ 0) : mono k S ≃ₐ[k] mono k S :=
  AlgEquiv.ofAlgHom (scaleSub S s) (scaleSub S s⁻¹)
    (by ext p : 1; apply Subtype.ext; ext n; change (scale s (scale s⁻¹ _)).coeff n = _
        rw [scale_coeff,scale_coeff,← mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,one_mul]; rfl)
    (by ext p : 1; apply Subtype.ext; ext n; change (scale s⁻¹ (scale s _)).coeff n = _
        rw [scale_coeff,scale_coeff,← mul_assoc,← mul_pow,inv_mul_cancel₀ hs,one_pow,one_mul]; rfl)

theorem distinct_weights [Infinite k] {n m : ℕ}
    (h : ∀ s : k, s ≠ 0 → s^(6*n) = s^(6*m)) : n = m := by
  have hp : (X : k[X])^(6*n+1) = X^(6*m+1) := by
    apply Polynomial.funext
    intro s
    by_cases hz : s = 0
    · simp [hz]
    · simp [pow_succ, h s hz]
  have hd := congrArg natDegree hp
  simp at hd
  omega

variable {S : Set ℕ} {N : ℕ}

noncomputable abbrev cut (h : (X : k[X])^N ∈ mono k S) : Ideal (mono k S) :=
  Ideal.span {(⟨X^N,h⟩ : mono k S)}

noncomputable abbrev project (h : (X : k[X])^N ∈ mono k S) :
    mono k S →ₐ[k] mono k S ⧸ cut h := Ideal.Quotient.mkₐ k _

theorem projection_eq (h : (X : k[X])^N ∈ mono k S) (p q : mono k S) :
    project h p = project h q ↔
      ∀ n, survives k S N n → (p : k[X]).coeff n = (q : k[X]).coeff n := by
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ ↔ _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨r, hr⟩ n hn
    have he := congrArg (fun x : mono k S => (x : k[X]).coeff n) hr
    change ((r : k[X])*X^N).coeff n = ((p : k[X]) - (q : k[X])).coeff n at he
    rw [coeff_vanish_of_multiple r hn, coeff_sub] at he
    exact sub_eq_zero.mp he.symm
  · intro he
    obtain ⟨r,hr⟩ := mem_multiple_of_vanish (N := N) (p-q) (by
      intro n hn
      change ((p : k[X]) - (q : k[X])).coeff n = 0
      rw [coeff_sub,he n hn,sub_self])
    exact ⟨r,Subtype.ext hr.symm⟩

theorem scale_cut (h : (X : k[X])^N ∈ mono k S) (s : k) (hs : s ≠ 0) :
    cut h = (cut h).map ((scaleEquiv S s hs : _) : mono k S →+* mono k S) := by
  let x : mono k S := ⟨X^N,h⟩
  have hx : scaleEquiv S s hs x = algebraMap k (mono k S) (s^N) * x := by
    apply Subtype.ext
    change aeval (C s * X) ((X : k[X])^N) = C (s^N)*X^N
    rw [aeval_X_pow,mul_pow,← C_pow]
  change Ideal.span {x} = (Ideal.span {x}).map _
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {x} = Ideal.span {scaleEquiv S s hs x}
  rw [hx, Ideal.span_singleton_eq_span_singleton]
  exact associated_unit_mul_right _ _ (((isUnit_iff_ne_zero.mpr hs).pow N).map _)

noncomputable def scaleQuot (h : (X : k[X])^N ∈ mono k S) (s : k) (hs : s ≠ 0) :
    (mono k S ⧸ cut h) ≃ₐ[k] mono k S ⧸ cut h :=
  Ideal.quotientEquivAlg _ _ (scaleEquiv S s hs) (scale_cut h s hs)

theorem scale_project (h : (X : k[X])^N ∈ mono k S) (s : k) (hs : s ≠ 0) (p : mono k S) :
    scaleQuot h s hs (project h p) = project h (scaleSub S s p) := rfl

theorem scaled_eigen (h : (X : k[X])^N ∈ mono k S) (s : k) (hs : s ≠ 0)
    (p : mono k S) (t : k)
    (he : (scaleQuot h s hs : _ → _)^[6] (project h p) = t • project h p)
    {n : ℕ} (hn : survives k S N n) (hp : (p : k[X]).coeff n ≠ 0) : s^(6*n) = t := by
  let f := scaleSub S s
  have hiter (j : ℕ) (p : mono k S) :
      (scaleQuot h s hs : _ → _)^[j] (project h p) = project h ((f : _ → _)^[j] p) := by
    induction j generalizing p with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply,scale_project,ih]; rfl
  rw [hiter,← map_smul] at he
  have ec := (projection_eq h _ _).mp he n hn
  have hcoeff (j : ℕ) (q : mono k S) :
      (((f : _ → _)^[j] q : mono k S) : k[X]).coeff n = s^(j*n) * (q : k[X]).coeff n := by
    induction j generalizing q with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply, ih]
      change _ * (scale s (q : k[X])).coeff n = _
      rw [scale_coeff, Nat.succ_mul, pow_add, mul_assoc]
  rw [hcoeff] at ec
  change _ = (t • (p : k[X])).coeff n at ec
  rw [coeff_smul, smul_eq_mul] at ec
  exact mul_right_cancel₀ hp ec

theorem coupled [Infinite k] (h : (X : k[X])^N ∈ mono k S)
    {u v : mono k S ⧸ cut h} (hu : u ≠ 0)
    (weights : ∀ (s : k) (hs : s ≠ 0), ∃ t : k,
      (scaleQuot h s hs : _ → _)^[6] u = t • u ∧
      (scaleQuot h s hs : _ → _)^[6] v = t • v) : ∃ t : k, v = t • u := by
  obtain ⟨p,rfl⟩ : ∃ p, project h p = u := Ideal.Quotient.mk_surjective u
  obtain ⟨q,rfl⟩ : ∃ q, project h q = v := Ideal.Quotient.mk_surjective v
  obtain ⟨a,ha,hpa⟩ : ∃ a : ℕ, survives k S N a ∧ (p : k[X]).coeff a ≠ 0 := by
    by_contra! hz
    apply hu
    rw [← map_zero (project h)]
    apply (projection_eq h p 0).mpr
    intro n hn
    simpa using hz n hn
  have only (n : ℕ) (hn : survives k S N n)
      (hnz : (p : k[X]).coeff n ≠ 0 ∨ (q : k[X]).coeff n ≠ 0) : n = a := by
    apply distinct_weights (k := k)
    intro s hs
    obtain ⟨t,htp,htq⟩ := weights s hs
    have base := scaled_eigen h s hs p t htp ha hpa
    apply Eq.trans _ base.symm
    exact hnz.elim (scaled_eigen h s hs p t htp hn) (scaled_eigen h s hs q t htq hn)
  let t := (q : k[X]).coeff a / (p : k[X]).coeff a
  refine ⟨t,?_⟩
  rw [← map_smul]
  apply (projection_eq h q (t • p)).mpr
  intro n hn
  change _ = (t • (p : k[X])).coeff n
  rw [coeff_smul, smul_eq_mul]
  by_cases he : n = a
  · subst n
    exact (div_mul_cancel₀ _ hpa).symm
  · have hpz : (p : k[X]).coeff n = 0 := by
      by_contra hp; exact he (only n hn (Or.inl hp))
    have hqz : (q : k[X]).coeff n = 0 := by
      by_contra hq; exact he (only n hn (Or.inr hq))
    simp [hpz,hqz]

end MSE384902

open MSE384902

theorem OMA.solution : type_of% @OMA.S_mse_384902.main := by
  intro k _ _
  refine ⟨A k, inferInstance, inferInstance, inferInstance,
    artinian, inferInstance, ?_⟩
  rintro ⟨S, N, h, ⟨e⟩⟩
  change (Polynomial.X : Polynomial k)^N ∈ mono k S at h
  change A k ≃ₐ[k] (mono k S ⧸ cut h) at e
  have en : e (u k) ≠ 0 := by simpa using (u_ne_zero (k := k))
  obtain ⟨t,ht⟩ := coupled (S := S) (N := N) h (u := e (u k)) (v := e (v k)) en (by
    intro s hs
    let F := scaleQuot h s hs
    let g : A k ≃ₐ[k] A k := (e.trans F).trans e.symm
    have move (n : ℕ) (x : A k) : e ((g : _ → _)^[n] x) = (F : _ → _)^[n] (e x) := by
      induction n generalizing x with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]
        simp [g]
    obtain ⟨t,hu,hv⟩ := common_weight g
    exact ⟨t, (move 6 _).symm.trans (by simpa using congrArg e hu),
      (move 6 _).symm.trans (by simpa using congrArg e hv)⟩)
  exact plane_independent t (e.injective (by simpa using ht))
