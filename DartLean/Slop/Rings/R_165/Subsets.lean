module

public import DartLean.Slop.Rings.R_165.Def
public import DartLean.Ring
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

namespace DartLean

/-! # Subsets of `R_165`

The units of the free algebra `ℚ⟨x, y⟩` are the nonzero scalars. -/

/-- The `ℚ`-algebra structure on `R_165 = FreeAlgebra ℚ (Fin 2)`. -/
instance : Algebra ℚ R_165 := inferInstanceAs (Algebra ℚ (FreeAlgebra ℚ (Fin 2)))

namespace R_165

theorem isUnit_iff_exists_scalar {x : FreeAlgebra ℚ (Fin 2)} :
    IsUnit x ↔ ∃ q : ℚ, q ≠ 0 ∧ x = algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) q := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℚ) (X := Fin 2)
  have hcoe : ∀ c : ℚ, e (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) c) = MonoidAlgebra.single 1 c :=
    fun c => by
      rw [e.commutes]; simp [MonoidAlgebra.coe_algebraMap]
  constructor
  · intro hx
    obtain ⟨y, -, hxy⟩ := isUnit_iff_exists.mp hx
    have he : e y * e x = 1 := by simpa using congrArg e hxy
    obtain ⟨c, hc⟩ := eq_single_one_of_mul_eq_one he
    refine ⟨c, ?_, e.injective (hc.trans (hcoe c).symm)⟩
    rintro rfl
    have : e x = e 0 := by simpa using hc
    exact hx.ne_zero (e.injective this)
  · rintro ⟨q, hq, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hq).map (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)))

end R_165

@[dart_ring_fact]
theorem R_165_units_eq :
    units R_165 = {x | ∃ q : ℚ, q ≠ 0 ∧ x = algebraMap ℚ R_165 q} := by
  ext x
  exact R_165.isUnit_iff_exists_scalar (x := x)

end DartLean
