module

public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.Excellence.NagataTheorem

@[expose] public section

/-! # `P_140` (Nagata) is TauCeti's `IsNagata`

`P_140` is "universally Japanese and Noetherian".  One direction is TauCeti's
`IsUniversallyJapanese.isNagata`; the other is Nagata's theorem (Stacks 0334,
`P_139_of_isN2_quotient`), which TauCeti does not have.
-/

universe u

namespace DartLean

/-- `P_140` (Nagata) is TauCeti's `IsNagata`. -/
theorem P_140_iff (R : Type u) [CommRing R] : P_140 R ↔ TauCeti.Ring.IsNagata R :=
  ⟨fun ⟨_, h139, (_ : IsNoetherianRing R)⟩ ↦
    have := (P_139_iff R).mp h139
    TauCeti.Ring.IsUniversallyJapanese.isNagata,
    fun _ ↦ ⟨inferInstance, P_139_of_isN2_quotient R fun _ _ ↦
      (isN2_iff_isJapanese _).mpr inferInstance, (inferInstance : IsNoetherianRing R)⟩⟩

end DartLean
