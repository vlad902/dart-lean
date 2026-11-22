module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.RingProperties.P_24.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- If `J(R) = ⊥` then `R ⧸ J(R)` is isomorphic to `R` itself.

Prefixed `T_189` per this repo's convention for helper declarations in `Slop/RingTheorems`. -/
theorem T_189_quotientJacobsonEquiv (h : Ring.jacobson R = ⊥) :
    Nonempty ((R ⧸ Ring.jacobson R) ≃+* R) :=
  ⟨(Ideal.quotEquivOfEq h).trans (RingEquiv.quotientBot R)⟩

/-- DART `LOG_000189`: *"ring is semisimple `<==>` ring is semilocal AND ring is
semiprimitive."*

* `P_5 R` is `IsSemisimpleRing R`.
* `P_24 R` ("semilocal") is `IsArtinianRing (R ⧸ Ring.jacobson R)`.
* `P_6 R` ("semiprimitive") is `Ring.jacobson R = ⊥`.

All three are `SymmetricRingProperty`, matching `side = 0` on all three `ring_deduced` calls in
DART's raw rule, so no left/right variant question arises.

The proof is the classical characterization of semisimplicity, in both directions:

* (→) `IsSemisimpleRing.jacobson_eq_bot` gives `J(R) = ⊥` directly, which is `P_6`. For `P_24`,
  a semisimple ring is Artinian (`IsSemisimpleRing → IsArtinianRing` instance, via
  `IsSemisimpleModule R R` + `Module.Finite R R`), and `R ⧸ J(R) ≃+* R ⧸ ⊥ ≃+* R`
  (`T_189_quotientJacobsonEquiv`) transports that to the quotient.
* (←) `J(R) = ⊥` makes the same isomorphism available in reverse, so `IsArtinianRing (R ⧸ J(R))`
  gives `IsArtinianRing R`; then `IsArtinianRing.isSemisimpleRing_iff_jacobson` upgrades
  `J(R) = ⊥` to `IsSemisimpleRing R`.

Note the "semilocal" half of the right-hand side is genuinely doing work only through
`R ⧸ J(R) ≅ R`: with `P_6` in hand, "semilocal" is exactly "`R` is Artinian", and the rule is
the standard "semisimple ⟺ Artinian + Jacobson radical zero". This is the same Wedderburn-side
lemma `T_93`/`T_100` and `P_24`'s own `symmetric` proof lean on.

"Semiprimitive" is formalized in this repo as `P_6` (`J(R) = ⊥`),
which makes the connecting statement phraseable and the proof short. -/
@[dart_ring_theorem]
theorem T_189 : P_5 R ↔ P_24 R ∧ P_6 R := by
  dsimp [P_5, P_24, P_6]
  constructor
  · intro h
    have hjac : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
    obtain ⟨e⟩ := T_189_quotientJacobsonEquiv hjac
    exact ⟨e.symm.isArtinianRing, hjac⟩
  · rintro ⟨hart, hjac⟩
    obtain ⟨e⟩ := T_189_quotientJacobsonEquiv hjac
    have : IsArtinianRing R := e.isArtinianRing
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hjac

end DartLean
