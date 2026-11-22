module

public import DartLean.RingTheorems.T_50
public import DartLean.RingTheorems.T_65
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_42
public import DartLean.Slop.RingTheorems.T_49
public import DartLean.Slop.RingTheorems.T_51
public import DartLean.Slop.RingTheorems.T_56
public import DartLean.Slop.RingTheorems.T_139
public import DartLean.Slop.RingTheorems.T_142
public import DartLean.Slop.RingTheorems.T_254

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_601`: a left PID is exactly a left Noetherian left fir.

`⟹`: a left PID is a left PIR (`T_50`), hence left Noetherian (`T_49`), and a left fir
(`T_51`).  `⟸`: a left fir is a semifir (`T_139`), hence a domain (`T_142`), hence reduced
(`T_65`) and so semiprime (`T_42`); left Noetherian gives left Goldie (`T_10`), so the ring is
left Ore (`T_254`), a left Ore domain (`T_56`), and with left fir a left PID (`T_51`). -/
theorem T_601_mirror : P_65.left R ↔ P_64.left R ∧ P_93.left R := by
  constructor
  · intro h
    exact ⟨(T_49.mp (T_50.mp h).2).1, (T_51.mp h).2⟩
  · rintro ⟨h64, h93⟩
    have h8 : P_8 R := T_142 (T_139 (Or.inl h93))
    have h11 : P_11 R := (T_42.mp (T_65 h8)).2
    have h94 : P_94.left R := T_254 ⟨T_10 h64, h11⟩
    exact T_51.mpr ⟨T_56.mpr ⟨h94, h8⟩, h93⟩

/-- DART `LOG_000601`: *"ring is principal ideal domain on the right `<==>` ring is Noetherian on
the right AND ring is free ideal ring on the right."*

**Citation.** `CITE_000411` = `PUB_000011` (P. M. Cohn, *Free Ideal Rings and Localization in
General Rings*, Cambridge, 2006), Proposition 2.2.2, p. 111.

The rule is a consequence of DaRT's existing rules; see `T_601_mirror`.

**Sides.** Every atom carries side `3`, so all three are `.right`; proved from the left-handed
core at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_601 : P_65.right R ↔ P_64.right R ∧ P_93.right R := T_601_mirror (R := Rᵐᵒᵖ)

end DartLean
