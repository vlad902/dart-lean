module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `k(t₀, t₁, t₂, …)` with the shift `tᵢ ↦ tᵢ₊₁`, and a countable field whose endomorphism
has image of infinite index

Three of DaRT's family rings are built from the shift construction: `RING_000040` and
`RING_000110` need *a countably infinite field `k` together with a field endomorphism `s` such
that `[k : s(k)] = ∞`*, and `RING_000111` needs `k(t₀, t₁, …)` with the shift over a base field
`k` that is itself a free parameter.

Nothing in Mathlib produces such a pair, and no algebraic extension of a finite field can (every
endomorphism of one is onto), so a transcendental construction is needed.  `ShiftBase.F k =
k(t₀, t₁, t₂, …)` with `ShiftBase.shift k : tᵢ ↦ tᵢ₊₁` is the standard one: the image is
`k(t₁, t₂, …)`, over which `t₀` is transcendental, so `1, t₀, t₀², …` are independent and the
index is infinite.  `ShiftField = ShiftBase.F ℚ` is the specialization used by `RING_000040` and
`RING_000110`, which also needs countability.

The only real content is `ShiftBase.eq_zero_of_sum_mul_X_zero_pow`: in `k[t₀, t₁, …]`, if
polynomials `Pᵢ` in which `t₀` does not occur satisfy `∑ᵢ Pᵢ·t₀ⁱ = 0`, then every `Pᵢ` vanishes —
read off the coefficient of `m + i·e₀` for exponents `m` with no `t₀`.  Everything else is
denominator bookkeeping in the fraction field. -/

namespace ShiftBase

variable (k : Type u) [Field k]

/-- `k[t₀, t₁, t₂, …]`. -/
abbrev P : Type u := MvPolynomial ℕ k

/-- `k(t₀, t₁, t₂, …)`. -/
abbrev F : Type u := FractionRing (P k)

/-- `tᵢ ↦ tᵢ₊₁` on `k[t₀, t₁, …]`. -/
noncomputable def polyShift : P k →+* P k := (MvPolynomial.rename Nat.succ).toRingHom

variable {k}

@[simp] theorem polyShift_apply (p : P k) : polyShift k p = MvPolynomial.rename Nat.succ p := rfl

theorem polyShift_injective : Function.Injective (polyShift k) :=
  MvPolynomial.rename_injective _ Nat.succ_injective

variable (k)

/-- **`α : tᵢ ↦ tᵢ₊₁` on `k(t₀, t₁, …)`**. -/
noncomputable def shift : F k →+* F k :=
  IsFractionRing.lift (A := P k) (K := F k) (L := F k)
    (g := (algebraMap (P k) (F k)).comp (polyShift k))
    (by
      rw [RingHom.coe_comp]
      exact (IsFractionRing.injective (P k) (F k)).comp polyShift_injective)

variable {k}

@[simp] theorem shift_algebraMap (p : P k) :
    shift k (algebraMap (P k) (F k) p) = algebraMap (P k) (F k) (polyShift k p) :=
  IsFractionRing.lift_algebraMap _ p

variable (k)

/-- `t₀ ∈ k(t₀, t₁, …)`. -/
noncomputable def t : F k := algebraMap (P k) (F k) (MvPolynomial.X 0)

/-- `α(F) = k(t₁, t₂, …)`, the image of the shift. -/
noncomputable abbrev sub : Subfield (F k) := (shift k).fieldRange

variable {k}

/-- A polynomial in the image of `tᵢ ↦ tᵢ₊₁` has no `t₀`. -/
theorem coeff_polyShift_eq_zero (p : P k) {m : ℕ →₀ ℕ} (hm : m 0 ≠ 0) :
    (polyShift k p).coeff m = 0 := by
  rw [polyShift_apply]
  refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => ?_
  refine absurd ?_ hm
  rw [← hu]
  exact Finsupp.mapDomain_of_notMem_range u 0 (by rintro ⟨j, hj⟩; exact Nat.succ_ne_zero j hj)

/-- **`t₀` is transcendental over `k[t₁, t₂, …]`**: if no `Pᵢ` involves `t₀` and
`∑ᵢ Pᵢ·t₀ⁱ = 0`, then every `Pᵢ` vanishes. -/
theorem eq_zero_of_sum_mul_X_zero_pow {s : Finset ℕ} {Q : ℕ → P k}
    (hQ : ∀ j, ∀ m : ℕ →₀ ℕ, m 0 ≠ 0 → (Q j).coeff m = 0)
    (h : ∑ j ∈ s, Q j * MvPolynomial.X 0 ^ j = 0) {i : ℕ} (hi : i ∈ s) : Q i = 0 := by
  classical
  have hall : ∀ m : ℕ →₀ ℕ, (Q i).coeff m = 0 := by
    intro m
    rcases eq_or_ne (m 0) 0 with hm0 | hm0
    · have key : (∑ j ∈ s, Q j * MvPolynomial.X 0 ^ j).coeff (m + Finsupp.single 0 i)
          = (Q i).coeff m := by
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial',
            ite_eq_left (Finsupp.single_le_iff.mpr (by simp [hm0])), add_tsub_cancel_right,
            mul_one]
        · intro j _ hji
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
          split_ifs with hle
          · refine mul_eq_zero_of_left (hQ j _ ?_) _
            rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_same, hm0]
            have hji' : j ≤ i := by simpa [hm0] using Finsupp.single_le_iff.mp hle
            omega
          · rfl
        · intro hni; exact absurd hi hni
      rw [h] at key
      simpa using key.symm
    · exact hQ i m hm0
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [hall m]
  simp

/-- **`1, t₀, t₀², …` are linearly independent over `α(F) = k(t₁, t₂, …)`.** -/
theorem linearIndependent_t_pow :
    LinearIndependent ↥(sub k) (fun i : ℕ => t k ^ i) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  choose u hu using fun j : ℕ => RingHom.mem_fieldRange.mp (g j).property
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (P k)) (s.image u)
  have hint : ∀ j ∈ s, ∃ p : P k,
      algebraMap (P k) (F k) p = (b : P k) • u j :=
    fun j hj => hb (u j) (Finset.mem_image_of_mem u hj)
  choose! p hp using hint
  have hpoly : ∑ j ∈ s, polyShift k (p j) * MvPolynomial.X 0 ^ j = 0 := by
    refine IsFractionRing.injective (P k) (F k) ?_
    rw [map_sum, map_zero]
    have hmul : ∀ j ∈ s, algebraMap (P k) (F k)
        (polyShift k (p j) * MvPolynomial.X 0 ^ j)
        = shift k (algebraMap (P k) (F k) (b : P k))
            * ((g j : F k) * t k ^ j) := by
      intro j hj
      rw [map_mul, ← shift_algebraMap, hp j hj, Algebra.smul_def, map_mul, ← hu j,
        t, ← map_pow]
      ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    have : ∑ j ∈ s, (g j : F k) * t k ^ j = 0 := by
      rw [← hg]
      exact (Finset.sum_congr rfl fun j _ => rfl).symm
    rw [this, mul_zero]
  have hzero : polyShift k (p i) = 0 :=
    eq_zero_of_sum_mul_X_zero_pow (fun j _ hm => coeff_polyShift_eq_zero _ hm) hpoly hi
  have hpi : p i = 0 := polyShift_injective (by rw [hzero, map_zero])
  have hbne : algebraMap (P k) (F k) (b : P k) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hui : u i = 0 := by
    have := hp i hi
    rw [hpi, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hbne
  refine Subtype.ext ?_
  rw [← hu i, hui, map_zero]
  simp

end ShiftBase

/-! ### The specialization to `k = ℚ`

`RING_000040` and `RING_000110` fix the base field, and additionally need it countable. -/

/-- `ℚ[t₀, t₁, t₂, …]` (in `Type u`, via `ULift ℚ`). -/
abbrev ShiftPoly : Type u := ShiftBase.P (ULift.{u} ℚ)

/-- `ℚ(t₀, t₁, t₂, …)`. -/
abbrev ShiftField : Type u := ShiftBase.F (ULift.{u} ℚ)

/-- `tᵢ ↦ tᵢ₊₁` on `ℚ[t₀, t₁, …]`. -/
noncomputable abbrev shiftPolyHom : ShiftPoly.{u} →+* ShiftPoly.{u} :=
  ShiftBase.polyShift (ULift.{u} ℚ)

@[simp] theorem shiftPolyHom_apply (p : ShiftPoly.{u}) :
    shiftPolyHom p = MvPolynomial.rename Nat.succ p := rfl

theorem shiftPolyHom_injective : Function.Injective shiftPolyHom.{u} :=
  ShiftBase.polyShift_injective

/-- **`s : tᵢ ↦ tᵢ₊₁` on `ℚ(t₀, t₁, …)`**, the field endomorphism of the two DaRT rings. -/
noncomputable abbrev shiftHom : ShiftField.{u} →+* ShiftField.{u} := ShiftBase.shift (ULift.{u} ℚ)

@[simp] theorem shiftHom_algebraMap (p : ShiftPoly.{u}) :
    shiftHom (algebraMap ShiftPoly.{u} ShiftField.{u} p)
      = algebraMap ShiftPoly.{u} ShiftField.{u} (shiftPolyHom p) :=
  ShiftBase.shift_algebraMap p

/-- `t₀ ∈ ℚ(t₀, t₁, …)`. -/
noncomputable abbrev shiftX : ShiftField.{u} := ShiftBase.t (ULift.{u} ℚ)

/-- `s(k) = ℚ(t₁, t₂, …)`, the image of the shift. -/
noncomputable abbrev ShiftSub : Subfield ShiftField.{u} := ShiftBase.sub (ULift.{u} ℚ)

/-- A polynomial in the image of `tᵢ ↦ tᵢ₊₁` has no `t₀`: all its coefficients at exponents with
a nonzero `t₀`-component vanish. -/
theorem coeff_shiftPolyHom_eq_zero (p : ShiftPoly.{u}) {m : ℕ →₀ ℕ} (hm : m 0 ≠ 0) :
    (shiftPolyHom p).coeff m = 0 :=
  ShiftBase.coeff_polyShift_eq_zero p hm

/-- **`t₀` is transcendental over `ℚ[t₁, t₂, …]`**: if no `Pᵢ` involves `t₀` and
`∑ᵢ Pᵢ·t₀ⁱ = 0`, then every `Pᵢ` vanishes. -/
theorem eq_zero_of_sum_mul_X_zero_pow {s : Finset ℕ} {P : ℕ → ShiftPoly.{u}}
    (hP : ∀ j, ∀ m : ℕ →₀ ℕ, m 0 ≠ 0 → (P j).coeff m = 0)
    (h : ∑ j ∈ s, P j * MvPolynomial.X 0 ^ j = 0) {i : ℕ} (hi : i ∈ s) : P i = 0 :=
  ShiftBase.eq_zero_of_sum_mul_X_zero_pow hP h hi

/-- **`1, t₀, t₀², …` are linearly independent over `ℚ(t₁, t₂, …)`.** -/
theorem linearIndependent_shiftX_pow :
    LinearIndependent ↥ShiftSub.{u} (fun i : ℕ => shiftX.{u} ^ i) :=
  ShiftBase.linearIndependent_t_pow

/-! ### `ℚ(t₀, t₁, …)` is countably infinite -/

theorem countable_shiftPoly : Countable ShiftPoly.{u} := by
  have e : ShiftPoly.{u} ≃ ((ℕ →₀ ℕ) →₀ ULift.{u} ℚ) := AddMonoidAlgebra.coeffEquiv
  exact Countable.of_equiv _ e.symm

theorem countable_shiftField : Countable ShiftField.{u} := by
  have := countable_shiftPoly.{u}
  change Countable (FractionRing ShiftPoly.{u})
  unfold FractionRing Localization OreLocalization
  infer_instance

theorem infinite_shiftField : Infinite ShiftField.{u} :=
  Infinite.of_injective
    ((algebraMap ShiftPoly.{u} ShiftField.{u}).comp (MvPolynomial.C : ULift.{u} ℚ →+* _))
    ((IsFractionRing.injective ShiftPoly.{u} ShiftField.{u}).comp (MvPolynomial.C_injective _ _))

/-- **`[ℚ(t₀, t₁, …) : ℚ(t₁, t₂, …)] = ∞`**: the image of the shift has infinite index. -/
theorem not_finiteDimensional_shiftField :
    ¬ FiniteDimensional ↥ShiftSub.{u} ShiftField.{u} := by
  intro _
  exact Module.Finite.not_linearIndependent_of_infinite _ linearIndependent_shiftX_pow

/-- In particular the shift is **not surjective**. -/
theorem shiftHom_not_surjective : ¬ Function.Surjective shiftHom.{u} := by
  intro hsurj
  refine not_finiteDimensional_shiftField ?_
  refine Module.Finite.of_surjective
    (Algebra.linearMap ↥ShiftSub.{u} ShiftField.{u}) fun x => ?_
  exact ⟨⟨x, RingHom.mem_fieldRange.mpr (hsurj x)⟩, rfl⟩

end DartLean
