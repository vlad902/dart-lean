module

public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.RingProperties.P_117.Def
public import MathlibPRs.PR33379.RingTheory.Gorenstein.CohenMacaulay

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000308`: *"ring is Gorenstein ===> ring is Cohen-Macaulay."*

Both `P_121` (Gorenstein) and `P_117` (Cohen-Macaulay) are `SymmetricRingProperty`s built with
`SymmetricRingProperty.ofCommRingProperty` and share the exact same shape,
`IsNoetherianRing R ∧ IsGorensteinRing`/`IsCohenMacaulayRing R`, each itself defined as "the
localization at every prime is `IsGorensteinLocalRing`/`IsCohenMacaulayLocalRing`". The
Noetherian conjunct passes straight through, and the local statement at each prime is exactly
`PR33379`'s `isCohenMacaulayLocalRing_of_isGorensteinLocalRing` (Gorenstein local ⟹
Cohen-Macaulay local), applied at `Localization.AtPrime p` for every prime `p`; that
localization's Noetherianness is automatic from `IsNoetherianRing R`. -/
@[dart_ring_theorem]
theorem T_308 : P_121 R → P_117 R := by
  dsimp [P_121, P_117]
  rintro ⟨hcomm, hnoeth, hG⟩
  let := @IsMulCommutative.instCommRing R _ hcomm
  refine ⟨hcomm, hnoeth, ⟨fun p hp ↦ ?_⟩⟩
  have := (isGorensteinRing_def R).mp hG p hp
  exact isCohenMacaulayLocalRing_of_isGorensteinLocalRing (Localization.AtPrime p)

end DartLean
