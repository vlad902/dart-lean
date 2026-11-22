module

public import DartLean.Slop.Rings.R_196.Def
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-! # `R_196`: basic structure of `F ⋉ D/(V ⊔ V)`

Menal's two load-bearing facts about the bimodule `M = D/W`, plus the resulting description of
units, nilpotents and the Jacobson radical of `R_196 prm = TrivSqZeroExt A8 (M prm)`:

* `mk_inv_ne_zero` — for a non-unit `f ≠ 0` of `A8`, the class of `(φ f)⁻¹` is nonzero in `D/W`
  (otherwise `toW f` would be a unit of `W`, whence `f` a scalar by
  `FreeField.R196.eq_algebraMap_of_isUnit_toW`);
* `exists_ne_zero_smul_eq_zero` / `exists_ne_zero_op_smul_eq_zero` — so every non-unit of `A8`
  kills a nonzero element of `D/W` on either side;
* `isUnit_of_forall_mul_eq_zero` / `isUnit_of_forall_mul_eq_zero'` — an element of `R_196` that
  is one-sided regular (on either side) is a unit;
* `isNilpotent_iff` — the nilpotents are exactly `0 ⋉ M`;
* `fst_eq_zero_of_mem_jacobson` — `J(R_196) ⊆ 0 ⋉ M`.

The free-algebra facts (units are scalars, (F1)/(F2)) are transported from
`DartLean/Slop/FreeAlgebra/FreeAlgebraWords.lean` along `FreeAlgebra.equivMonoidAlgebraFreeMonoid`.
-/

namespace DartLean

universe u

open FreeField R196 TrivSqZeroExt MulOpposite

namespace R_196

/-! ### The free algebra `A8` -/

/-- The `i`-th free generator of `A8`. -/
noncomputable abbrev gen (i : Fin 8) : A8 := FreeAlgebra.ι ℚ i

/-- `A8 ≃ FA ℚ (Fin 8)`, the word-coefficient presentation. -/
noncomputable abbrev eA : A8 ≃ₐ[ℚ] FA ℚ (Fin 8) := FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem eA_gen (i : Fin 8) : eA (gen i) = FA.gen i := by
  simp [eA, FreeAlgebra.equivMonoidAlgebraFreeMonoid, FA.gen, MonoidAlgebra.of_apply]

theorem eq_algebraMap_of_mul_eq_one {g f : A8} (h : g * f = 1) :
    ∃ c : ℚ, f = algebraMap ℚ A8 c := by
  have h' : eA g * eA f = 1 := by rw [← map_mul, h, map_one]
  refine ⟨FA.eps (eA f), eA.injective ?_⟩
  rw [AlgEquiv.commutes]
  exact FA.eq_algebraMap_of_mul_eq_one h'

theorem eq_algebraMap_of_isUnit {f : A8} (h : IsUnit f) : ∃ c : ℚ, f = algebraMap ℚ A8 c := by
  obtain ⟨u, rfl⟩ := h
  exact eq_algebraMap_of_mul_eq_one u.inv_mul

/-- The augmentation `A8 → ℚ`, all generators `↦ 0`. -/
noncomputable abbrev eps0 : A8 →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ => 0

/-- All generators `↦ 1`. -/
noncomputable abbrev eps1 : A8 →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ => 1

theorem gen_ne_algebraMap (i : Fin 8) (c : ℚ) : gen i ≠ algebraMap ℚ A8 c := by
  intro h
  have h0 := congrArg eps0 h
  have h1 := congrArg eps1 h
  simp only [eps0, eps1, FreeAlgebra.lift_ι_apply, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

theorem gen_ne_zero (i : Fin 8) : gen i ≠ 0 := fun h => gen_ne_algebraMap i 0 (by simp [h])

theorem mul_gen_ne_one (i : Fin 8) (g : A8) : g * gen i ≠ 1 := fun h =>
  let ⟨c, hc⟩ := eq_algebraMap_of_mul_eq_one h
  gen_ne_algebraMap i c hc

theorem not_isUnit_gen (i : Fin 8) : ¬ IsUnit (gen i) := fun h =>
  let ⟨c, hc⟩ := eq_algebraMap_of_isUnit h
  gen_ne_algebraMap i c hc

/-- (F1) for `A8`: `a·u + b·v = a'·u' + b'·v'` with four distinct letters forces all to vanish. -/
theorem gen_mul_pair_eq {a b a' b' : Fin 8} (hab : a ≠ b) (hab' : a' ≠ b')
    (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') {u v u' v' : A8}
    (h : gen a * u + gen b * v = gen a' * u' + gen b' * v') :
    u = 0 ∧ v = 0 ∧ u' = 0 ∧ v' = 0 := by
  have h' := congrArg eA h
  simp only [map_add, map_mul, eA_gen] at h'
  obtain ⟨e1, e2, e3, e4⟩ := FA.gen_mul_pair_eq hab hab' h1 h2 h3 h4 h'
  exact ⟨(map_eq_zero_iff _ eA.injective).1 e1, (map_eq_zero_iff _ eA.injective).1 e2,
    (map_eq_zero_iff _ eA.injective).1 e3, (map_eq_zero_iff _ eA.injective).1 e4⟩

/-- (F2) for `A8`: `u·a + v·b = u'·a' + v'·b'` with four distinct letters forces all to vanish. -/
theorem mul_gen_pair_eq {a b a' b' : Fin 8} (hab : a ≠ b) (hab' : a' ≠ b')
    (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') {u v u' v' : A8}
    (h : u * gen a + v * gen b = u' * gen a' + v' * gen b') :
    u = 0 ∧ v = 0 ∧ u' = 0 ∧ v' = 0 := by
  have h' := congrArg eA h
  simp only [map_add, map_mul, eA_gen] at h'
  obtain ⟨e1, e2, e3, e4⟩ := FA.mul_gen_pair_eq hab hab' h1 h2 h3 h4 h'
  exact ⟨(map_eq_zero_iff _ eA.injective).1 e1, (map_eq_zero_iff _ eA.injective).1 e2,
    (map_eq_zero_iff _ eA.injective).1 e3, (map_eq_zero_iff _ eA.injective).1 e4⟩

/-- `x₀ x₁ ≠ x₁ x₀` in `A8`. -/
theorem gen_mul_gen_ne : gen 0 * gen 1 ≠ gen 1 * gen 0 := by
  intro h
  have := (gen_mul_pair_eq (a := 0) (b := 2) (a' := 1) (b' := 3) (u := gen 1) (v := 0)
    (u' := gen 0) (v' := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simpa using h)).1
  exact gen_ne_zero 1 this

/-! ### The embedding `A8 → W → D` -/

theorem toW_injective : Function.Injective toW := by
  have h := toFullLoc_injective
  rw [← ιW_comp_toW DartLean.FreeField.R196.Atom.isFull_Xmat DartLean.FreeField.R196.Atom.isFull_Xmat', RingHom.coe_comp] at h
  exact h.of_comp

variable {prm : R_196.Param.{u}}

theorem φ_injective : Function.Injective (φ prm) := by
  rw [φ, RingHom.coe_comp]
  exact prm.injective.comp toW_injective

theorem φ_apply (f : A8) : φ prm f = prm.j (toW f) := rfl

/-- **Menal's unit argument.** For a nonzero non-unit `f` of `F = A8`, `(φ f)⁻¹ ∉ W`: otherwise
`toW f` is a unit of `W`, so `f` is a (nonzero) scalar by the unit lemma. -/
theorem mk_inv_ne_zero {f : A8} (hf0 : f ≠ 0) (hf : ¬ IsUnit f) : mk (φ prm f)⁻¹ ≠ 0 := by
  intro h
  obtain ⟨w, hw⟩ := mk_eq_zero.mp h
  have hφ : φ prm f ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr hf0
  have h1 : w * toW f = 1 := prm.injective (by
    rw [map_mul, map_one, hw, ← φ_apply]; exact inv_mul_cancel₀ hφ)
  have h2 : toW f * w = 1 := prm.injective (by
    rw [map_mul, map_one, hw, ← φ_apply]; exact mul_inv_cancel₀ hφ)
  obtain ⟨c, hc0, rfl⟩ := eq_algebraMap_of_isUnit_toW ⟨⟨_, _, h2, h1⟩, rfl⟩
  exact hf ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap ℚ A8))

@[simp] theorem zero_smul_M (m : M prm) : (0 : A8) • m = 0 := zero_smul A8 m

@[simp] theorem zero_op_smul_M (m : M prm) : (0 : A8ᵐᵒᵖ) • m = 0 := zero_smul A8ᵐᵒᵖ m

@[simp] theorem op_zero_smul_M (m : M prm) : op (0 : A8) • m = 0 := zero_smul A8ᵐᵒᵖ m

/-- `D/W` is nonzero. -/
theorem mk_inv_gen_ne_zero (i : Fin 8) : mk (φ prm (gen i))⁻¹ ≠ 0 :=
  mk_inv_ne_zero (gen_ne_zero i) (not_isUnit_gen i)

theorem exists_ne_zero : ∃ m : M prm, m ≠ 0 := ⟨_, mk_inv_gen_ne_zero 0⟩

/-- (M1, left) Every non-unit of `A8` kills a nonzero element of `D/W` on the left. -/
theorem exists_ne_zero_smul_eq_zero {f : A8} (hf : ¬ IsUnit f) :
    ∃ m : M prm, m ≠ 0 ∧ f • m = 0 := by
  by_cases hf0 : f = 0
  · obtain ⟨m, hm⟩ := exists_ne_zero (prm := prm)
    exact ⟨m, hm, by rw [hf0]; exact zero_smul_M m⟩
  · refine ⟨mk (φ prm f)⁻¹, mk_inv_ne_zero hf0 hf, ?_⟩
    rw [smul_mk, mul_inv_cancel₀ ((map_ne_zero_iff _ φ_injective).mpr hf0)]
    exact mk_eq_zero.mpr ⟨1, map_one _⟩

/-- (M1, right) Every non-unit of `A8` kills a nonzero element of `D/W` on the right. -/
theorem exists_ne_zero_op_smul_eq_zero {f : A8} (hf : ¬ IsUnit f) :
    ∃ m : M prm, m ≠ 0 ∧ op f • m = 0 := by
  by_cases hf0 : f = 0
  · obtain ⟨m, hm⟩ := exists_ne_zero (prm := prm)
    exact ⟨m, hm, by rw [hf0]; exact op_zero_smul_M m⟩
  · refine ⟨mk (φ prm f)⁻¹, mk_inv_ne_zero hf0 hf, ?_⟩
    rw [op_smul_mk, inv_mul_cancel₀ ((map_ne_zero_iff _ φ_injective).mpr hf0)]
    exact mk_eq_zero.mpr ⟨1, map_one _⟩

/-! ### The trivial extension -/

/-- The underlying trivial extension of `R_196 prm`. -/
abbrev T (prm : R_196.Param.{u}) := TrivSqZeroExt A8 (M prm)

/-- A left-regular element (`y * x = 0 → y = 0`) of `R_196` is a unit. -/
theorem isUnit_of_forall_mul_eq_zero {x : T prm} (h : ∀ y, y * x = 0 → y = 0) : IsUnit x := by
  rw [isUnit_iff_isUnit_fst]
  by_contra hf
  obtain ⟨m, hm0, hm⟩ := exists_ne_zero_op_smul_eq_zero (prm := prm) hf
  have hz := h (inr m) (by ext <;> simp [hm])
  exact hm0 (by simpa using congrArg snd hz)

/-- A right-regular element (`x * y = 0 → y = 0`) of `R_196` is a unit. -/
theorem isUnit_of_forall_mul_eq_zero' {x : T prm} (h : ∀ y, x * y = 0 → y = 0) : IsUnit x := by
  rw [isUnit_iff_isUnit_fst]
  by_contra hf
  obtain ⟨m, hm0, hm⟩ := exists_ne_zero_smul_eq_zero (prm := prm) hf
  have hz := h (inr m) (by ext <;> simp [hm])
  exact hm0 (by simpa using congrArg snd hz)

/-- The nilpotents of `R_196` are exactly the bimodule part. -/
theorem isNilpotent_iff {x : T prm} : IsNilpotent x ↔ x.fst = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have := congrArg fst hn
    rw [fst_pow, fst_zero] at this
    exact IsNilpotent.eq_zero ⟨n, this⟩
  · intro h
    exact ⟨2, by ext <;> simp [pow_two, h]⟩

/-- A product of two elements of the bimodule part vanishes. -/
theorem mul_eq_zero_of_fst {x y : T prm} (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
  ext <;> simp [hx, hy]

/-- `J(R_196) ⊆ 0 ⋉ M`: if `x ∈ J` then `1 + inl x₀ · x` is a unit, so `1 + x₀ · x.fst` is a
scalar, which forces `x.fst = 0`. -/
theorem fst_eq_zero_of_mem_jacobson {x : T prm} (hx : x ∈ Ring.jacobson (T prm)) : x.fst = 0 := by
  have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (inl (gen 0))
  rw [isUnit_iff_isUnit_fst] at hu
  simp only [fst_add, fst_one, fst_mul, fst_inl] at hu
  obtain ⟨c, hc⟩ := eq_algebraMap_of_isUnit hu
  have hc1 : c = 1 := by
    have := congrArg eps0 hc
    simpa [eps0] using this.symm
  rw [hc1, map_one, add_eq_left] at hc
  exact (mul_eq_zero.mp hc).resolve_left (gen_ne_zero 0)

end R_196

end DartLean
