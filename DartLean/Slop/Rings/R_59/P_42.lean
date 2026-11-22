module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Rings.R_112.Properties
public import DartLean.Slop.Rings.R_59.P_88

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000059` is stably finite

Malcev's relations are length-homogeneous, so `R_59 = ℚ[M]` is connected-graded by word length
with degree-`0` part `ℚ`.  This is a `Coaction ℚ R_59`, and `Coaction.isStablyFiniteRing`
applies over the field `ℚ`. -/

namespace R_59

open MonoidAlgebra

/-- The augmentation `M_59 → ℚ`: `1 ↦ 1`, every other word `↦ 0`. -/
noncomputable def epsM : M_59 →* ℚ where
  toFun m := if (nf59 m).length = 0 then 1 else 0
  map_one' := by simp
  map_mul' m n := by
    rw [M_59.length_nf59_mul]
    by_cases hm : (nf59 m).length = 0 <;> by_cases hn : (nf59 n).length = 0 <;> simp [hm, hn]

/-- The coaction `m ↦ m · u^{|m|}`. -/
noncomputable def psiM : M_59 →* Polynomial (MonoidAlgebra ℚ M_59) where
  toFun m := monomial (nf59 m).length (single m (1 : ℚ))
  map_one' := by simp; rfl
  map_mul' m n := by
    rw [monomial_mul_monomial, single_mul_single, one_mul, M_59.length_nf59_mul]

/-- The length grading of `R_59` over `ℚ`. -/
noncomputable def G : Coaction ℚ R_59 where
  psi := (MonoidAlgebra.lift ℚ (Polynomial (MonoidAlgebra ℚ M_59)) M_59 psiM).toRingHom
  eps := (MonoidAlgebra.lift ℚ ℚ M_59 epsM).toRingHom
  incl := (algebraMap ℚ (MonoidAlgebra ℚ M_59))
  evalOne_psi a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | single p c =>
      change evalOne _ (MonoidAlgebra.lift ℚ _ M_59 psiM (single p c)) = _
      rw [MonoidAlgebra.lift_single]
      simp [psiM, Polynomial.smul_monomial]
  psi_coeff_zero a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, Polynomial.coeff_add, hf, hg, map_add, map_add]
    | single p c =>
      change (MonoidAlgebra.lift ℚ _ M_59 psiM (single p c)).coeff 0 =
        algebraMap ℚ (MonoidAlgebra ℚ M_59) (MonoidAlgebra.lift ℚ ℚ M_59 epsM (single p c))
      rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
      by_cases hp : (nf59 p).length = 0
      · have h1 := M_59.eq_one_of_length_nf59 p hp
        subst h1
        simp [psiM, epsM]
      · have hp' : nf59 p ≠ [] := fun h => hp (by simp [h])
        simp [psiM, epsM, hp, hp', Polynomial.coeff_monomial]

end R_59

/-- **`PROP_000042` ("stably finite") holds for `RING_000059`**: the length grading is connected
over the field `ℚ` (`Coaction.isStablyFiniteRing`). -/
@[dart_ring_property]
theorem P_42_R_59 : P_42 R_59 := by
  dsimp [P_42]
  exact R_59.G.isStablyFiniteRing

end DartLean
