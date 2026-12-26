module

public import DartLean.Slop.Endomorphism.EndFreeInfinite
public import DartLean.Slop.RingProperties.P_67.Meta
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity
public import DartLean.Slop.Rings.R_64.Def

@[expose] public section

/-! # Every commutative ring is the centre of a left Bézout ring

For a commutative ring `C`, the ring `E := End_C(C^ℕ)` (here `C^ℕ = ℕ → C`, the direct product;
the argument is the same as for `C^(ℕ)`) is **left Bézout**: the even/odd splitting
`C^ℕ ≅ C^ℕ × C^ℕ` gives `ι₁, ι₂, π₁, π₂ ∈ E` with `πᵢ ιⱼ = δᵢⱼ`, so
`IsBezout.of_splitting_pair` applies.  Its centre is `C` (`center_end_scalar`).  Hence
`MP_10 P_67` fails as soon as some commutative ring is not Bézout (`not_MP_10_P_67_of`). -/

universe u

namespace DartLean

namespace R_100161

variable (C : Type u) [CommRing C]

/-- Restriction to the even coordinates. -/
def π₁ : Module.End C (ℕ → C) := LinearMap.funLeft C C (fun n => 2 * n)
/-- Restriction to the odd coordinates. -/
def π₂ : Module.End C (ℕ → C) := LinearMap.funLeft C C (fun n => 2 * n + 1)

/-- Spread out onto the even coordinates. -/
def ι₁ : Module.End C (ℕ → C) where
  toFun y m := if m % 2 = 0 then y (m / 2) else 0
  map_add' y z := by funext m; split_ifs <;> simp_all
  map_smul' c y := by funext m; split_ifs <;> simp_all

/-- Spread out onto the odd coordinates. -/
def ι₂ : Module.End C (ℕ → C) where
  toFun y m := if m % 2 = 1 then y (m / 2) else 0
  map_add' y z := by funext m; split_ifs <;> simp_all
  map_smul' c y := by funext m; split_ifs <;> simp_all

theorem isBezout_end : IsBezout (Module.End C (ℕ → C)) := by
  have h : ∀ n : ℕ, (2 * n + 1) / 2 = n := by omega
  refine IsBezout.of_splitting_pair (ι₁ C) (ι₂ C) (π₁ C) (π₂ C) ?_ ?_ ?_ ?_ <;>
    · ext y n
      simp [π₁, π₂, ι₁, ι₂, LinearMap.funLeft, Nat.mul_mod_right, Nat.add_mod, h]

/-- The scalars, as a ring hom into the centre of `End_C(C^ℕ)`. -/
def toCenter : C →+* Subring.center (Module.End C (ℕ → C)) :=
  (algebraMap C (Module.End C (ℕ → C))).codRestrict _ fun c =>
    Subring.mem_center_iff.mpr fun g => (Algebra.commutes c g).symm

/-- **`Z(End_C(C^ℕ)) ≅ C`.** -/
noncomputable def centerEquiv : C ≃+* Subring.center (Module.End C (ℕ → C)) := by
  refine RingEquiv.ofBijective (toCenter C) ⟨fun a b hab => ?_, fun x => ?_⟩
  · have h := congrArg (fun x : Subring.center (Module.End C (ℕ → C)) =>
      ((x : Module.End C (ℕ → C)) (fun _ => 1)) 0) hab
    simpa [toCenter, Module.algebraMap_end_apply] using h
  · obtain ⟨c, hc⟩ := center_end_scalar (x : Module.End C (ℕ → C)) x.property
    exact ⟨c, Subtype.ext hc.symm⟩

/-- **`MP_10` fails for `P_67` (Bézout)** as soon as some commutative ring `C` is not Bézout. -/
theorem not_MP_10_P_67_of (hC : ¬ P_67.left C) : ¬ MP_10.{u} P_67 := fun h =>
  hC (P_67.well_defined (centerEquiv C).symm (h (R := Module.End C (ℕ → C)) (isBezout_end C)))

end R_100161

/-- **R_100161**: the endomorphism ring `End_C(C^ℕ)` for `C = ℚ⟦x², x³⟧` (`R_64`). -/
abbrev R_100161 : Type := Module.End R_64 (ℕ → R_64)

end DartLean
