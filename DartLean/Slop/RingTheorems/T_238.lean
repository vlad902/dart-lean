module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- `LOG_000238`: a commutative "top simple" ring is local (`P_1 ∧ P_29 ⟹ P_23`).

The proof is assembled from Mathlib pieces:

* `isSimpleRing_iff_isField` turns simplicity of the commutative quotient `R ⧸ J(R)` into
  `IsField (R ⧸ J(R))`;
* `Ideal.Quotient.maximal_of_isField` then makes `J(R)` a maximal ideal;
* `Ring.jacobson_eq_sInf_isMaximal` says `J(R)` is below *every* maximal ideal, and a maximal
  ideal below a proper ideal equals it, so `J(R)` is the unique maximal ideal;
* `IsLocalRing.of_unique_max_ideal` concludes.

`Nontrivial R` follows from `P_29 R`:
`IsSimpleRing (R ⧸ J(R))` forces the quotient (hence `R`) to be nontrivial. -/
@[dart_ring_theorem]
theorem T_238 : P_1 R ∧ P_29 R → P_23 R := by
  dsimp [P_1, P_29, P_23]
  rintro ⟨hcomm, hsimple⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  -- The quotient by the Jacobson radical is a simple commutative ring, hence a field.
  have hfield : IsField (R ⧸ Ring.jacobson R) := (isSimpleRing_iff_isField _).mp hsimple
  -- Therefore `J(R)` is a maximal ideal.
  have hmax : (Ring.jacobson R).IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
  -- `J(R)` is contained in every maximal ideal, and being maximal itself it must equal each.
  refine IsLocalRing.of_unique_max_ideal ⟨Ring.jacobson R, hmax, fun I hI ↦ ?_⟩
  have hle : Ring.jacobson R ≤ I := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    exact sInf_le hI
  exact (hmax.eq_of_le hI.ne_top hle).symm

end DartLean
