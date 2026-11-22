module

public import DartLean.Slop.RingProperties.P_169.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000533`: *"ring is almost maximal domain `===>` ring is almost maximal ring."*

Both `P_169` and `P_174` are `SymmetricRingProperty`s built with `ofCommRingProperty`, so no
sidedness is involved.

`P_169` is "almost maximal ring + domain" (Brandal Thm 2.9, as DaRT's definition text says), so
this rule is the projection that discards the `IsDomain` conjunct, keeping the shared
commutativity witness.

Read off the primary wording of DaRT's definition (`h`-local, every `R_m` an almost maximal ring)
instead, it is the "⟸" half of Brandal's Theorem 2.9 — W. Brandal, *Almost maximal integral
domains and finitely generated modules*, Trans. AMS **183** (1973), Thm 2.9, p. 211 — proved as
`isLinearlyCompact_quotient_of_isHLocal` (`DartLean/Slop/CommutativeAlgebra/HLocal.lean`); see `P_169_iff`. -/
@[dart_ring_theorem]
theorem T_533 : P_169 R → P_174 R := by
  rintro ⟨hcomm, hdom, h174⟩
  exact h174

end DartLean
