module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000510`: "ring is complete local AND ring is normal ===> ring is analytically
normal" (`PROP_000143` ∧ `PROP_000118` ⟹ `PROP_000119`, `variety = 0`, side code `0`).

All three properties are `SymmetricRingProperty.ofCommRingProperty`s, so no sidedness is
involved.

The proof is the trivial one: `P_143` says `R` is local and `IsAdicComplete (maximalIdeal R) R`,
so `AdicCompletion.ofAlgEquiv` makes `R ≃+* AdicCompletion (maximalIdeal R) R`; `P_118` says `R`
is a normal ring in the Stacks sense (every localization at a prime is an integrally closed
domain), which is exactly `IsNormalRing R` as defined for `P_119`, and normality transports along
that isomorphism by `DartLean.IsNormalRing.of_ringEquiv'`.

Neither `P_119` nor this proof needs a Noetherian hypothesis: `P_119` is DART's literal reading ("a local ring whose completion
is a normal ring"), and here the completion *is* `R`. -/
@[dart_ring_theorem]
theorem T_510 : P_143 R ∧ P_118 R → P_119 R := by
  dsimp [P_143, P_118, P_119]
  rintro ⟨⟨hcomm, hloc, hcomplete⟩, _, hnorm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  have := hcomplete
  refine ⟨hcomm, hloc, ?_⟩
  exact DartLean.IsNormalRing.of_ringEquiv'
    (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv hnorm

end DartLean
