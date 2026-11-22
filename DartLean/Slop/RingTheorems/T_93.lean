module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.RingProperties.P_24.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000093`: "ring is semiprimary ⟺ ring is nilpotent radical AND ring is semilocal".

* `P_20` is `IsSemiprimaryRing R`, i.e. Mathlib's structure
  `IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ IsNilpotent (Ring.jacobson R)`.
* `P_21` is `IsNilpotent (Ring.jacobson R)` — literally the `isNilpotent` field of `P_20`.
* `P_24` ("semilocal") is `IsArtinianRing (R ⧸ Ring.jacobson R)`.

So this is *not* `Iff.rfl`: the two sides differ in whether the quotient `R ⧸ J(R)` is required
to be **semisimple** (`P_20`) or merely **Artinian** (`P_24`). The two coincide because the
quotient is semiprimitive:

* (→) a semisimple ring is Artinian — `IsSemisimpleModule R R` plus `Module.Finite R R` gives
  `IsArtinian R R`, i.e. `IsArtinianRing (R ⧸ Ring.jacobson R)`;
* (←) `Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥` (`Ring.jacobson_quotient_jacobson`), and for an
  Artinian ring vanishing Jacobson radical is equivalent to semisimplicity
  (`IsArtinianRing.isSemisimpleRing_iff_jacobson`).

Nothing here assumes commutativity, and `P_24` is deliberately DART's classical "R/J(R) Artinian" reading of semilocal
rather than Mathlib's commutative-only `Finite (MaximalSpectrum R)`. -/
@[dart_ring_theorem]
theorem T_93 : P_20 R ↔ P_21 R ∧ P_24 R := by
  dsimp [P_20, P_21, P_24]
  refine ⟨fun h ↦ ⟨h.isNilpotent, ?_⟩, fun ⟨hnil, hart⟩ ↦ ?_⟩
  · have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
    infer_instance
  · have : IsArtinianRing (R ⧸ Ring.jacobson R) := hart
    exact
      { isSemisimpleRing :=
          IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
        isNilpotent := hnil }

end DartLean
