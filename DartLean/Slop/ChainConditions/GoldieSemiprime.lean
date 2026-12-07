module

public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.Localization.GoldieQuotient
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Algebra.Group.Units.Opposite

@[expose] public section

/-! # Goldie's theorem for semiprime Goldie rings (no Noetherian hypothesis)

**Goldie's theorem** (Lam, *Lectures on Modules and Rings*, (11.13), `(5) ⟹ (1)`, left-handed):
a **semiprime left Goldie** ring `R` (finite left uniform dimension and ACC on left annihilators;
no Noetherian hypothesis) is **left Ore** with respect to its regular elements, and its classical
left quotient ring `Q = R⁰⁻¹ R` is **semisimple Artinian**.

This file packages that theorem as a reusable library, together with the right-handed version
(the classical right quotient ring, built as `(Q_l(Rᵐᵒᵖ))ᵐᵒᵖ`).

## Left side

All statements about `OreLocalization (nonZeroDivisors R) R` take an **arbitrary**
`[OreSet (nonZeroDivisors R)]` instance (the localization only depends on it through its data, and
any two are equally good), so a consumer may use one obtained from `P_94.left R`, or build one
with `GoldieSemiprime.oreSet h11 h86`.

* `GoldieSemiprime.oreSet` — the Ore set from `P_11 R` and `P_86.left R` (`T_254`).
* `GoldieSemiprime.isSemisimpleRing_oreLocalization` — Goldie's theorem from `P_11 R`,
  `P_86.left R` (the plain-hypothesis forms are `GoldieQuotient.isSemisimpleRing_of_goldie` and
  `GoldieQuotient.isSemisimpleRing_of_nonsingular`).
* `GoldieSemiprime.isArtinianRing_oreLocalization`, `isNoetherianRing_oreLocalization`,
  `isDedekindFiniteMonoid_oreLocalization` — consequences.
* `GoldieSemiprime.isUnit_ι_iff` — `ι x` is a unit of `Q` iff `x` is regular (any Ore localization
  at `R⁰`).
* `GoldieSemiprime.exists_common_denom` — finitely many elements of `Q` have a common left
  denominator.
* Already in `GoldieQuotient`: `ι`, `isUnit_ι`, `ι_injective`, `exists_mul_eq`,
  `exists_eq_inv_mul`, `extend`, `lift` (universal property), and the prime case
  `isSimpleRing_of_goldie`.

## Right side

* `GoldieSemiprime.RightQuotient R := (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ` and the
  embedding `GoldieSemiprime.κ : R →+* RightQuotient R`, `κ r = op (ι (op r))`.
* `GoldieSemiprime.oreSetRight` — the Ore set from `P_11 R` and `P_86.right R`.
* `isUnit_κ`, `isUnit_κ_iff`, `κ_injective`, `exists_mul_κ_eq` (every element is a right fraction
  `a s⁻¹`), `exists_common_denom_right`.
* `GoldieSemiprime.isSemisimpleRing_rightQuotient`, `isDedekindFiniteMonoid_rightQuotient`.

## Proof

The semisimplicity argument (Lam's `(5) ⟹ (1)`) lives in `GoldieQuotient`
(`GoldieQuotient.isSemisimpleRing_of_nonsingular`); this file re-exports it in `P_11`/`P_86` form
and mirrors it to the right. -/

universe u

open OreLocalization MulOpposite

namespace DartLean

namespace GoldieSemiprime

/-! ### Left side: the classical left quotient ring -/

section Left

variable {R : Type u} [Ring R]

/-- The **left Ore set** of regular elements of a semiprime left Goldie ring (Goldie's theorem,
`T_254`), as Mathlib's data-carrying `OreSet`. -/
@[instance_reducible] noncomputable def oreSet (h11 : P_11 R) (h86 : P_86.left R) :
    OreSet (nonZeroDivisors R) :=
  T_254Aux.oreSetOfExists (T_254Aux.exists_ore_of_goldie_semiprime h86 h11)

variable [OreSet (nonZeroDivisors R)]

/-- In any Ore localization at the regular elements, `ι x` is a unit **iff** `x` is regular. -/
theorem isUnit_ι_iff {x : R} :
    IsUnit (GoldieQuotient.ι x : OreLocalization (nonZeroDivisors R) R) ↔
      x ∈ nonZeroDivisors R := by
  refine ⟨fun hu => ?_, fun hx => GoldieQuotient.isUnit_ι ⟨x, hx⟩⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => GoldieQuotient.ι_injective ?_, fun y hy => GoldieQuotient.ι_injective ?_⟩
  · rw [map_zero]
    exact hu.mul_right_eq_zero.mp (by rw [← map_mul, hy, map_zero])
  · rw [map_zero]
    exact hu.mul_left_eq_zero.mp (by rw [← map_mul, hy, map_zero])

/-- **Common left denominators**: finitely many elements `q i` of the classical left quotient
ring have a common denominator, `s q i ∈ R` for one regular `s`. -/
theorem exists_common_denom {ι' : Type*} (t : Finset ι')
    (q : ι' → OreLocalization (nonZeroDivisors R) R) :
    ∃ s : nonZeroDivisors R, ∀ i ∈ t, ∃ r : R,
      GoldieQuotient.ι (s : R) * q i = GoldieQuotient.ι r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j t _ ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨rj, sj, hj⟩ := GoldieQuotient.exists_mul_eq (q j)
    have hore : (oreDenom (s : R) sj : R) * s = oreNum (s : R) sj * sj := ore_eq (s : R) sj
    refine ⟨oreDenom (s : R) sj * s, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨oreNum (s : R) sj * rj, ?_⟩
      rw [Submonoid.coe_mul, hore, map_mul, mul_assoc, hj, map_mul]
    · obtain ⟨r, hr⟩ := hs i hi
      refine ⟨(oreDenom (s : R) sj : R) * r, ?_⟩
      rw [Submonoid.coe_mul, map_mul, mul_assoc, hr, map_mul]

/-- **Goldie's theorem**: the classical left quotient ring of a **semiprime left Goldie** ring is
**semisimple** (Artinian).  Combine with `GoldieSemiprime.oreSet` (or `T_254`) for the Ore set. -/
theorem isSemisimpleRing_oreLocalization (h11 : P_11 R) (h86 : P_86.left R) :
    IsSemisimpleRing (OreLocalization (nonZeroDivisors R) R) :=
  GoldieQuotient.isSemisimpleRing_of_goldie h11 h86.2 h86.1

/-- The classical left quotient ring of a semiprime left Goldie ring is **left Artinian**. -/
theorem isArtinianRing_oreLocalization (h11 : P_11 R) (h86 : P_86.left R) :
    IsArtinianRing (OreLocalization (nonZeroDivisors R) R) :=
  have := isSemisimpleRing_oreLocalization h11 h86
  inferInstance

/-- The classical left quotient ring of a semiprime left Goldie ring is **left Noetherian**. -/
theorem isNoetherianRing_oreLocalization (h11 : P_11 R) (h86 : P_86.left R) :
    IsNoetherianRing (OreLocalization (nonZeroDivisors R) R) :=
  have := isSemisimpleRing_oreLocalization h11 h86
  inferInstance

/-- The classical left quotient ring of a semiprime left Goldie ring is **Dedekind finite**. -/
theorem isDedekindFiniteMonoid_oreLocalization (h11 : P_11 R) (h86 : P_86.left R) :
    IsDedekindFiniteMonoid (OreLocalization (nonZeroDivisors R) R) :=
  have := isArtinianRing_oreLocalization h11 h86
  inferInstance

end Left

/-! ### Right side: the classical right quotient ring -/

section Right

variable {R : Type u} [Ring R]

/-- The **right Ore set** of regular elements of a semiprime right Goldie ring, i.e. the left Ore
set of `Rᵐᵒᵖ` (so `P_94.right R` holds). -/
@[instance_reducible] noncomputable def oreSetRight (h11 : P_11 R) (h86 : P_86.right R) :
    OreSet (nonZeroDivisors Rᵐᵒᵖ) :=
  oreSet (R := Rᵐᵒᵖ) (P_11.symmetric h11) h86

variable (R) in
/-- The **classical right quotient ring** `R R⁰⁻¹`, built as the opposite of the classical left
quotient ring of `Rᵐᵒᵖ`. -/
abbrev RightQuotient [OreSet (nonZeroDivisors Rᵐᵒᵖ)] : Type u :=
  (OreLocalization (nonZeroDivisors Rᵐᵒᵖ) Rᵐᵒᵖ)ᵐᵒᵖ

variable [OreSet (nonZeroDivisors Rᵐᵒᵖ)]

/-- The canonical embedding `R → R R⁰⁻¹`, `r ↦ op (ι (op r))`. -/
noncomputable def κ : R →+* RightQuotient R :=
  (RingHom.op (GoldieQuotient.ι (B := Rᵐᵒᵖ))).comp (RingEquiv.opOp R).toRingHom

theorem κ_apply (r : R) : κ r = op (GoldieQuotient.ι (op r)) := rfl

theorem κ_injective : Function.Injective (κ : R → RightQuotient R) := fun _ _ h =>
  op_injective (GoldieQuotient.ι_injective (op_injective h))

/-- `κ x` is a unit **iff** `x` is regular. -/
theorem isUnit_κ_iff {x : R} : IsUnit (κ x : RightQuotient R) ↔ x ∈ nonZeroDivisors R := by
  rw [κ_apply, isUnit_op, isUnit_ι_iff, op_mem_nonZeroDivisors_iff]

/-- Every regular element becomes a unit of the classical right quotient ring. -/
theorem isUnit_κ {s : R} (hs : s ∈ nonZeroDivisors R) : IsUnit (κ s : RightQuotient R) :=
  isUnit_κ_iff.mpr hs

/-- Every element of the classical right quotient ring is a **right fraction** `a s⁻¹`, in the
form `q * κ s = κ a`. -/
theorem exists_mul_κ_eq (q : RightQuotient R) :
    ∃ a : R, ∃ s ∈ nonZeroDivisors R, q * κ s = κ a := by
  obtain ⟨r, s, h⟩ := GoldieQuotient.exists_mul_eq (unop q)
  refine ⟨unop r, unop (s : Rᵐᵒᵖ), unop_mem_nonZeroDivisors_iff.mpr s.property, ?_⟩
  apply unop_injective
  simpa [κ_apply] using h

/-- **Common right denominators**: finitely many elements of the classical right quotient ring
have a common denominator, `q i * s ∈ R` for one regular `s`. -/
theorem exists_common_denom_right {ι' : Type*} (t : Finset ι') (q : ι' → RightQuotient R) :
    ∃ s ∈ nonZeroDivisors R, ∀ i ∈ t, ∃ a : R, q i * κ s = κ a := by
  obtain ⟨s, hs⟩ := exists_common_denom t (fun i => unop (q i))
  refine ⟨unop (s : Rᵐᵒᵖ), unop_mem_nonZeroDivisors_iff.mpr s.property, fun i hi => ?_⟩
  obtain ⟨r, hr⟩ := hs i hi
  refine ⟨unop r, unop_injective ?_⟩
  simpa [κ_apply] using hr

/-- **Goldie's theorem, right-handed**: the classical right quotient ring of a **semiprime right
Goldie** ring is **semisimple** (Artinian). -/
theorem isSemisimpleRing_rightQuotient (h11 : P_11 R) (h86 : P_86.right R) :
    IsSemisimpleRing (RightQuotient R) :=
  have := isSemisimpleRing_oreLocalization (R := Rᵐᵒᵖ) (P_11.symmetric h11) h86
  inferInstance

/-- The classical right quotient ring of a semiprime right Goldie ring is **Dedekind finite**. -/
theorem isDedekindFiniteMonoid_rightQuotient (h11 : P_11 R) (h86 : P_86.right R) :
    IsDedekindFiniteMonoid (RightQuotient R) :=
  have := isDedekindFiniteMonoid_oreLocalization (R := Rᵐᵒᵖ) (P_11.symmetric h11) h86
  inferInstance

end Right

end GoldieSemiprime

end DartLean
