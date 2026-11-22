module

public import Mathlib.Algebra.Module.LinearMap.Index

@[expose] public section

namespace DartLean

/-! # Index of a block-diagonal map and of a corner `B p(D) B + (1 − B)`

* `R_58.index_eq_of_isCompl`: if `V = Y ⊕ Z`, `X` is the identity on `Y` and maps `Z`
  into `Z` by `g`, then `index X = index g` (kernels and cokernels are identified).
* `R_58.aeval_corner`: if `Y` is `D`-invariant and `B` is the projection onto `Z` along
  `Y`, then `B p(D) B` restricted to `Z` is `p(BDB|_Z)`, exactly (no perturbation needed: the
  compression of a map to the quotient by an invariant subspace is multiplicative).
* `R_58.index_corner`: hence `index (B p(D) B + (1 − B)) = index p(BDB|_Z)`.

Used in the proof that `R_58` has no anti-automorphism (`not_P_162_R_58`), via
`R_58.isFred_index_eq_zero`. -/

namespace R_58

open LinearMap Submodule Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Block-diagonal index.** -/
theorem index_eq_of_isCompl {Y Z : Submodule k V} (h : IsCompl Y Z) (X : V →ₗ[k] V)
    (g : Z →ₗ[k] Z) (hY : ∀ y ∈ Y, X y = y) (hZ : ∀ z : Z, X z = g z) :
    X.index = g.index := by
  have hdecomp : ∀ v : V, ∃ y ∈ Y, ∃ z : Z, v = y + z := fun v => by
    have hv : v ∈ Y ⊔ Z := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨y, hy, ⟨z, hz⟩, rfl⟩
  have hXv : ∀ y ∈ Y, ∀ z : Z, X (y + z) = y + g z := fun y hy z => by
    rw [map_add, hY y hy, hZ z]
  -- `y + z = 0` with `y ∈ Y`, `z ∈ Z` forces both to vanish
  have hsplit : ∀ y ∈ Y, ∀ z : Z, y + (z : V) = 0 → y = 0 ∧ z = 0 := fun y hy z hyz => by
    have hzY : (z : V) ∈ Y := by
      rw [show (z : V) = -y by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hyz]
      exact Y.neg_mem hy
    have hz0 : (z : V) = 0 := (Submodule.disjoint_def.mp h.disjoint) _ hzY z.property
    refine ⟨?_, Subtype.ext hz0⟩
    rw [hz0, add_zero] at hyz
    exact hyz
  -- kernels
  have hker : ker X = (ker g).map Z.subtype := by
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, z, rfl⟩ := hdecomp v
      rw [mem_ker, hXv y hy z] at hv
      obtain ⟨rfl, hgz⟩ := hsplit y hy (g z) hv
      exact ⟨z, mem_ker.mpr hgz, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ker, Submodule.subtype_apply, hZ z, mem_ker.mp hz, Submodule.coe_zero]
  have hk : finrank k (ker X) = finrank k (ker g) := by
    rw [hker]
    exact ((ker g).equivMapOfInjective Z.subtype Z.injective_subtype).finrank_eq.symm
  -- cokernels
  set φ : Z →ₗ[k] V ⧸ range X := (range X).mkQ ∘ₗ Z.subtype with hφ
  have hφs : Function.Surjective φ := by
    intro w
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨y, hy, z, rfl⟩ := hdecomp v
    refine ⟨z, ?_⟩
    rw [hφ, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨-y, by rw [map_neg, hY y hy]; abel⟩
  have hφk : ker φ = range g := by
    ext z
    rw [hφ, mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨y, hy, w, rfl⟩ := hdecomp v
      rw [hXv y hy w] at hv
      have h0 : y + ((g w - z : Z) : V) = 0 := by
        rw [Submodule.subtype_apply] at hv
        rw [Submodule.coe_sub, ← add_sub_assoc, hv, sub_self]
      obtain ⟨-, hgw⟩ := hsplit y hy _ h0
      exact ⟨w, sub_eq_zero.mp hgw⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, hZ w⟩
  have hc : finrank k (V ⧸ range X) = finrank k (Z ⧸ range g) := by
    have e := (Submodule.quotEquivOfEq _ _ hφk.symm).trans (φ.quotKerEquivOfSurjective hφs)
    exact e.finrank_eq.symm
  rw [index_eq_finrank_sub, index_eq_finrank_sub, hk, hc]

variable {Y Z : Submodule k V}

/-- The compression `BDB|_Z` of `D` to `Z` along `Y`. -/
noncomputable def corner (h : IsCompl Z Y) (D : Module.End k V) : Module.End k Z :=
  Z.projectionOnto Y h ∘ₗ D ∘ₗ Z.subtype

/-- If `Y` is `D`-invariant, compressing to `Z` along `Y` is multiplicative on powers of `D`. -/
theorem projectionOnto_pow (h : IsCompl Z Y) {D : Module.End k V} (hY : ∀ y ∈ Y, D y ∈ Y)
    (n : ℕ) (z : Z) : Z.projectionOnto Y h ((D ^ n) z) = (corner h D ^ n) z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    set v := (D ^ n) (z : V)
    have hv : v = Z.projection Y h v + Y.projection Z h.symm v :=
      (projection_add_projection_eq_self h v).symm
    have hDY : Z.projectionOnto Y h (D (Y.projection Z h.symm v)) = 0 :=
      projectionOnto_apply_of_mem_right h (hY _ (projection_apply_mem _ _))
    conv_lhs => rw [hv, map_add, map_add, hDY, add_zero]
    rfl

/-- **The corner of `p(D)` is `p` of the corner.** -/
theorem aeval_corner (h : IsCompl Z Y) {D : Module.End k V} (hY : ∀ y ∈ Y, D y ∈ Y)
    (p : Polynomial k) (z : Z) :
    Z.projectionOnto Y h (Polynomial.aeval D p z) = Polynomial.aeval (corner h D) p z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, mul_apply_eq_comp,
      mul_apply_eq_comp, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul,
      projectionOnto_pow h hY]

/-- **Index of the corner lift.** With `B` the projection onto `Z` along a `D`-invariant `Y`,
`index (B p(D) B + (1 − B)) = index p(BDB|_Z)`. -/
theorem index_corner (h : IsCompl Z Y) {D : Module.End k V} (hY : ∀ y ∈ Y, D y ∈ Y)
    (p : Polynomial k) :
    (Z.projection Y h * Polynomial.aeval D p * Z.projection Y h + (1 - Z.projection Y h)).index
      = (Polynomial.aeval (corner h D) p).index := by
  refine index_eq_of_isCompl h.symm _ _ (fun y hy => ?_) fun z => ?_
  · simp [mul_apply_eq_comp, projection_apply_of_mem_right h hy]
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, projection_apply_left, sub_self, add_zero]
    rw [projection_apply, aeval_corner h hY]

end R_58

end DartLean
