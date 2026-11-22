module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.RingProperties.P_93.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000191`: *Noetherian and semifir ⟹ fir*.

`P_64` (Noetherian) is a plain `RingProperty`, so it appears as `P_64.left R` (this repo's
left-handed convention: `IsNoetherianRing R` is left-Noetherian); `P_15` (semifir) is a
`SymmetricRingProperty`; `P_93` (fir) is again plain, so `P_93.left R`.

The content is immediate once both sides are unfolded: a semifir has all *finitely generated*
ideals free plus IBN, and over a left-Noetherian ring every left ideal is finitely generated
(`IsNoetherian.noetherian`), so *all* ideals are free. IBN is carried over verbatim. -/
@[dart_ring_theorem]
theorem T_191 : P_64.left R ∧ P_15 R → P_93.left R := by
  dsimp [P_64, P_15, P_93, P_44]
  rintro ⟨hnoeth, hfree, hibn⟩
  exact ⟨fun I ↦ hfree I (IsNoetherian.noetherian I), hibn⟩

end DartLean
