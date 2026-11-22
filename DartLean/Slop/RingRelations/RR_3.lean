module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.Rings.R_27.Def

@[expose] public section

namespace DartLean

namespace RR_3

/-- `ℝ⟦x⟧ → ℝ[ε]`, truncation to the first two coefficients: `f ↦ f(0) + f'(0) · ε`. Built at
the underlying `TrivSqZeroExt` type so Mathlib's simp set applies directly. -/
noncomputable def trunc2 : PowerSeries ℝ →+* TrivSqZeroExt ℝ ℝ where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by apply TrivSqZeroExt.ext <;> simp [map_add]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp [TrivSqZeroExt.fst_mul, PowerSeries.coeff_mul]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr]
      rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [add_comm]

theorem trunc2_surjective : Function.Surjective trunc2 := by
  intro d
  refine ⟨PowerSeries.mk (fun n => if n = 0 then d.fst else if n = 1 then d.snd else 0), ?_⟩
  change TrivSqZeroExt.inl
        (PowerSeries.coeff 0 (PowerSeries.mk fun n => if n = 0 then d.fst else if n = 1 then d.snd else 0)) +
      TrivSqZeroExt.inr
        (PowerSeries.coeff 1 (PowerSeries.mk fun n => if n = 0 then d.fst else if n = 1 then d.snd else 0)) =
    d
  simp only [PowerSeries.coeff_mk]
  apply TrivSqZeroExt.ext <;> simp

/-- `ℝ⟦x⟧ → ℝ[x]/(x²)`. -/
noncomputable def f : R_27 →+* R_49 := show PowerSeries ℝ →+* TrivSqZeroExt ℝ ℝ from trunc2

theorem f_surjective : Function.Surjective f := trunc2_surjective

end RR_3

/-- `RINGRELATION_000003`: `RING_000049` (`ℝ[x]/(x²)`) `IMAGE_OF` `RING_000027` (`ℝ⟦x⟧`).
The map truncates a power series to its first two coefficients; every dual number `a + bε` is
hit by the power series `a + bx`. -/
@[dart_ring_rel]
theorem RR_3 : ImageOf R_49 R_27 :=
  ⟨RR_3.f, RR_3.f_surjective⟩

end DartLean
