module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000511`: "ring is complete local AND ring is analytically normal ===> ring is
normal" (`PROP_000143` ∧ `PROP_000119` ⟹ `PROP_000118`, `variety = 0`, side code `0`).

This is the exact converse of `T_510` over the same hypothesis `P_143`, and it has the same
one-line proof read backwards: `P_143` supplies the isomorphism
`R ≃+* AdicCompletion (maximalIdeal R) R` (`AdicCompletion.ofAlgEquiv`, available because `R` is
`maximalIdeal R`-adically complete), `P_119` supplies normality of the target, and
`DartLean.IsNormalRing.of_ringEquiv'` transports it back along the inverse isomorphism.

Both directions being trivial over `P_143` is exactly right: for a complete local ring the
completion *is* the ring, so "normal" and "analytically normal" coincide there. The mathematical
content of the analytically-normal circle lives instead in `LOG_000366` (dropping completeness in
favour of quasi-excellence), which is genuinely hard.

All three properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed. -/
@[dart_ring_theorem]
theorem T_511 : P_143 R ∧ P_119 R → P_118 R := by
  dsimp [P_143, P_118, P_119]
  rintro ⟨⟨hcomm, hloc, hcomplete⟩, _, _, hnorm⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  have := hcomplete
  refine ⟨hcomm, ?_⟩
  exact DartLean.IsNormalRing.of_ringEquiv'
    (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal R)).toRingEquiv.symm hnorm

end DartLean
