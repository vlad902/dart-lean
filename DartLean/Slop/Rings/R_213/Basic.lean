module

public import DartLean.Slop.Rings.R_213.Def
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

namespace DartLean

universe u

/-! # Basic facts about `RING_000213 = R_212⟦X⟧`

* `R_213.constantCoeff_surjective`: `R_212` is a homomorphic image of `R_213` (`RR_100003`), so
  every `MP_4` property that fails on `R_212` fails on `R_213`;
* `R_213.C_mem_nonZeroDivisors`: a nonzerodivisor of `R_212` stays one as a constant series;
* `R_213.mem_nonZeroDivisors_of_constantCoeff`: a series whose constant coefficient is a
  nonzerodivisor is a nonzerodivisor. -/

namespace R_213

variable (prm : R_212.Param.{u})

/-- The indeterminate, typed in `R_213`. -/
noncomputable abbrev X' : R_213 prm := PowerSeries.X

/-- Constant series, typed in `R_213`. -/
noncomputable abbrev C' : R_212 prm →+* R_213 prm := PowerSeries.C

/-- The constant coefficient, typed on `R_213`. -/
noncomputable abbrev cc : R_213 prm →+* R_212 prm := PowerSeries.constantCoeff

@[simp] theorem cc_C' (a : R_212 prm) : cc prm (C' prm a) = a := PowerSeries.constantCoeff_C a

@[simp] theorem cc_X' : cc prm (X' prm) = 0 := PowerSeries.constantCoeff_X

theorem isUnit_iff_cc {f : R_213 prm} : IsUnit f ↔ IsUnit (cc prm f) :=
  PowerSeries.isUnit_iff_constantCoeff

theorem C'_injective : Function.Injective (C' prm) := PowerSeries.C_injective

theorem cc_surjective : Function.Surjective (cc prm) :=
  fun a => ⟨C' prm a, cc_C' prm a⟩

theorem constantCoeff_surjective :
    Function.Surjective (PowerSeries.constantCoeff : R_213 prm →+* R_212 prm) :=
  fun a => ⟨PowerSeries.C a, by simp⟩

variable {prm}

theorem mem_nonZeroDivisors_of_constantCoeff {f : R_213 prm}
    (hf : PowerSeries.constantCoeff f ∈ nonZeroDivisors (R_212 prm)) :
    f ∈ nonZeroDivisors (R_213 prm) :=
  MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff hf

theorem C_mem_nonZeroDivisors {a : R_212 prm} (ha : a ∈ nonZeroDivisors (R_212 prm)) :
    (PowerSeries.C a : R_213 prm) ∈ nonZeroDivisors (R_213 prm) :=
  mem_nonZeroDivisors_of_constantCoeff (by simpa using ha)

end R_213

end DartLean
