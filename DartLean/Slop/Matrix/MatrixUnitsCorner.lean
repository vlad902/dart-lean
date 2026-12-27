module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.Tactic.NoncommRing
public import Mathlib.RingTheory.FiniteType
public import TauCeti.Data.Matrix.Lift

@[expose] public section

/-! # Systems of matrix units

A family `u i j` in a ring with `u i j * u j' l = [j = j'] u i l` and `Σ u i i = 1`:

* `MatUnits.algHom`: the algebra map `Mₙ(k) → S`, `M ↦ Σ M i j • u i j` (`k` any commutative ring);
* `MatUnits.Γ`: given a ring hom `φ : R → u₀₀ P u₀₀` into the corner at `u p₀ p₀`, the ring hom
  `Mₙ(R) → P`, `M ↦ Σ u p p₀ · φ(M p q) · u p₀ q` (the standard identification `P ≅ Mₙ(u₀₀Pu₀₀)`).
-/

namespace DartLean

namespace MatUnits

variable {n : Type*} [DecidableEq n]

/-- Matrix-unit relations. -/
def IsSys {S : Type*} [Ring S] (u : n → n → S) : Prop :=
  ∀ i j j' l, u i j * u j' l = if j = j' then u i l else 0

section AlgHom

variable {k S : Type*} [CommRing k] [Ring S] [Algebra k S] [Fintype n]

/-- `M ↦ Σ M i j • u i j`. -/
noncomputable def lin (u : n → n → S) : Matrix n n k →ₗ[k] S :=
  (Matrix.stdBasis k n n).constr k fun p => u p.1 p.2

theorem lin_single (u : n → n → S) (i j : n) : lin (k := k) u (Matrix.single i j 1) = u i j := by
  rw [← Matrix.stdBasis_eq_single, lin, Module.Basis.constr_basis]

omit [DecidableEq n] in
theorem lin_apply (u : n → n → S) (M : Matrix n n k) :
    lin u M = ∑ i, ∑ j, M i j • u i j := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : k) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, lin_single]

theorem lin_mul {u : n → n → S} (hu : IsSys u) (M M' : Matrix n n k) :
    lin u (M * M') = lin u M * lin u M' := by
  have : (LinearMap.mul k (Matrix n n k)).compr₂ (lin u) =
      (LinearMap.mul k S).compl₁₂ (lin u) (lin u) := by
    refine LinearMap.ext_basis (Matrix.stdBasis k n n) (Matrix.stdBasis k n n) fun p q => ?_
    obtain ⟨i, j⟩ := p
    obtain ⟨j', l⟩ := q
    simp only [Matrix.stdBasis_eq_single, LinearMap.compr₂_apply,
      LinearMap.mul_apply', LinearMap.compl₁₂_apply, lin_single]
    by_cases h : j = j'
    · subst h; rw [hu]; simp [lin_single (k := k)]
    · rw [hu]; simp [h]
  exact LinearMap.congr_fun (LinearMap.congr_fun this M) M'

theorem lin_one (u : n → n → S) : lin u (1 : Matrix n n k) = ∑ i, u i i := by
  rw [lin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- A matrix-unit relation system summing to `1` is a TauCeti complete system of matrix units. -/
theorem IsSys.toIsMatrixUnits {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    TauCeti.IsMatrixUnits u :=
  ⟨hu, h1⟩

/-- The algebra map `Mₙ(k) → S` of a system of matrix units, as TauCeti's matrix-algebra lift. -/
noncomputable def algHom {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    Matrix n n k →ₐ[k] S :=
  (hu.toIsMatrixUnits h1).liftAlgHom k

theorem algHom_eq_tc {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) :
    algHom (k := k) hu h1 =
      (⟨hu, h1⟩ : TauCeti.IsMatrixUnits u).liftAlgHom k := rfl

theorem algHom_apply {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) (M : Matrix n n k) :
    algHom hu h1 M = ∑ i, ∑ j, M i j • u i j := by
  rw [algHom, TauCeti.IsMatrixUnits.liftAlgHom_apply]

theorem algHom_single {u : n → n → S} (hu : IsSys u) (h1 : ∑ i, u i i = 1) (i j : n) :
    algHom (k := k) hu h1 (Matrix.single i j 1) = u i j := by
  rw [algHom, TauCeti.IsMatrixUnits.liftAlgHom_single, one_smul]

/-- Two algebra maps out of `Mₙ(k)` agreeing on the matrix units agree. -/
theorem algHom_ext {f g : Matrix n n k →ₐ[k] S}
    (h : ∀ i j, f (Matrix.single i j 1) = g (Matrix.single i j 1)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine (Matrix.stdBasis k n n).ext fun p => ?_
  obtain ⟨i, j⟩ := p
  simpa [Matrix.stdBasis_eq_single] using h i j

end AlgHom

/-! ### Matrices over a corner -/

section Corner

variable {P R : Type*} [Ring P] [Ring R] {u : n → n → P} (hu : IsSys u) (p0 : n)

include hu in
theorem idem : IsIdempotentElem (u p0 p0) := by
  change u p0 p0 * u p0 p0 = u p0 p0
  rw [hu, ite_eq_left rfl]

include hu in
theorem mem_corner (p q : n) (y : P) : u p0 p * y * u q p0 ∈ Subsemigroup.corner (u p0 p0) := by
  refine (Subsemigroup.mem_corner_iff (idem hu p0)).2 ⟨?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hu, ite_eq_left rfl]
  · rw [mul_assoc, hu, ite_eq_left rfl]

/-- The corner element `u p₀ p · y · u q p₀`. -/
def cor (p q : n) (y : P) : (idem hu p0).Corner := ⟨u p0 p * y * u q p0, mem_corner hu p0 p q y⟩

theorem cor_val (p q : n) (y : P) : (cor hu p0 p q y).val = u p0 p * y * u q p0 := rfl

theorem val_one : (1 : (idem hu p0).Corner).val = u p0 p0 := rfl

theorem val_mul (a b : (idem hu p0).Corner) : (a * b).val = a.val * b.val := rfl

theorem val_add (a b : (idem hu p0).Corner) : (a + b).val = a.val + b.val := rfl

theorem val_zero : (0 : (idem hu p0).Corner).val = 0 := rfl

theorem val_neg (a : (idem hu p0).Corner) : (-a).val = -a.val := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → (idem hu p0).Corner) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, val_add hu p0, ih]

theorem val_intCast (z : ℤ) : (z : (idem hu p0).Corner).val = z • u p0 p0 := by
  induction z using Int.induction_on with
  | zero => simp [val_zero hu p0]
  | succ m ih =>
    rw [Int.cast_add, Int.cast_one, val_add hu p0, ih, val_one hu p0, add_smul, one_smul]
  | pred m ih =>
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, val_add hu p0, ih, val_neg hu p0, val_one hu p0, sub_smul,
      one_smul, sub_eq_add_neg]

theorem mul_val (a : (idem hu p0).Corner) : u p0 p0 * a.val = a.val :=
  ((Subsemigroup.mem_corner_iff (idem hu p0)).1 a.property).1

theorem val_mul_u (a : (idem hu p0).Corner) : a.val * u p0 p0 = a.val :=
  ((Subsemigroup.mem_corner_iff (idem hu p0)).1 a.property).2

variable [Fintype n] (h1 : ∑ i, u i i = 1)

/-- `Mₙ(R) → P`, `M ↦ Σ u p p₀ φ(M p q) u p₀ q`. -/
noncomputable def Γ (φ : R →+* (idem hu p0).Corner) : Matrix n n R →+* P where
  toFun M := ∑ p, ∑ q, u p p0 * (φ (M p q)).val * u p0 q
  map_one' := by
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · rw [Matrix.one_apply_eq, map_one, val_one hu p0, hu, ite_eq_left rfl, hu, ite_eq_left rfl]
    · intro q _ hq
      rw [Matrix.one_apply_ne (Ne.symm hq), map_zero, val_zero hu p0, mul_zero, zero_mul]
    · simp
  map_mul' M N := by
    have key : ∀ (a b : (idem hu p0).Corner) (p q r s : n),
        (u p p0 * a.val * u p0 q) * (u r p0 * b.val * u p0 s) =
          if q = r then u p p0 * (a.val * b.val) * u p0 s else 0 := by
      intro a b p q r s
      have : (u p p0 * a.val * u p0 q) * (u r p0 * b.val * u p0 s) =
          u p p0 * a.val * (u p0 q * u r p0) * b.val * u p0 s := by noncomm_ring
      rw [this, hu]
      split_ifs with h
      · rw [show u p p0 * a.val * u p0 p0 = u p p0 * a.val by rw [mul_assoc, val_mul_u hu p0]]
        noncomm_ring
      · simp
    simp only [Matrix.mul_apply, map_sum, val_sum hu p0, map_mul, val_mul hu p0, Finset.sum_mul,
      Finset.mul_sum, key]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  map_zero' := by simp [val_zero hu p0]
  map_add' M N := by
    simp only [Matrix.add_apply, map_add, val_add hu p0, mul_add, add_mul, Finset.sum_add_distrib]

theorem Γ_apply (φ : R →+* (idem hu p0).Corner) (M : Matrix n n R) :
    Γ hu p0 h1 φ M = ∑ p, ∑ q, u p p0 * (φ (M p q)).val * u p0 q := rfl

end Corner

/-! ### Bases from spanning families of the right size -/

/-- Over a commutative ring, a spanning family of a free module of rank `|ι'|` is linearly
independent (surjective endomorphisms of finite modules are injective). -/
theorem linearIndependent_of_span_card {R M κ ι' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype κ] [Fintype ι'] (b : Module.Basis κ R M) (v : ι' → M)
    (hcard : Fintype.card ι' = Fintype.card κ) (hspan : ⊤ ≤ Submodule.span R (Set.range v)) :
    LinearIndependent R v := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  set f := Fintype.linearCombination R v
  set e : M ≃ₗ[R] (ι' → R) :=
    b.equivFun.trans (LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq hcard))
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact top_unique hspan
  have := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ f)
    (e.surjective.comp hsurj)
  intro x y h
  exact this (by simp [h])

/-- The basis given by a spanning family of the right size. -/
noncomputable def basisOfSpanCard {R M κ ι' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype κ] [Fintype ι'] (b : Module.Basis κ R M) (v : ι' → M)
    (hcard : Fintype.card ι' = Fintype.card κ) (hspan : ⊤ ≤ Submodule.span R (Set.range v)) :
    Module.Basis ι' R M :=
  Module.Basis.mk (linearIndependent_of_span_card b v hcard hspan) hspan

theorem basisOfSpanCard_apply {R M κ ι' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype κ] [Fintype ι'] (b : Module.Basis κ R M) (v : ι' → M)
    (hcard : Fintype.card ι' = Fintype.card κ) (hspan : ⊤ ≤ Submodule.span R (Set.range v))
    (i : ι') : basisOfSpanCard b v hcard hspan i = v i :=
  Module.Basis.mk_apply _ _ _

end MatUnits

end DartLean
