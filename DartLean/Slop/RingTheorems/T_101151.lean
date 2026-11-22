module

public import DartLean.Slop.Divisibility.BezoutCompressibleHelpers

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is Bezout on the left AND ring is semilocal AND ring is ACC annihilator on the left
`===>` ring is compressible."*

**Citation.**  `citation: []`.  A search of DaRT's publications and the held compressibility papers
(Armendariz–Park 1984, Bergman 1984, Cho–Kim–Lim–Park 1988, Castella 1987/1991) found no source.

**Proof** (`BezoutCompressible.p144_of_acc` in `DartLean/Slop/Divisibility/BezoutCompressibleHelpers.lean`).
The left Bezout ∧ semiperfect argument (`BezoutSemiperfect.exists_central_of_lift`) needs only
semilocal plus a lift of one central idempotent `f` of `R̄ = R ⧸ J` (the one with `R̄ ē R̄ = R̄ f`).
`BezoutCompressible.lift_of_acc` lifts it.  Write `f = ∑ āᵢ ē b̄ᵢ` and let
`L = R e + ∑ R e bᵢ = R a` (Bezout).  Then `f = β̄ ā`.  Every generator of `L` lies in `eR` and
`(1 - f) ē = 0`, so `(1 - β a) a ∈ J a`, giving `x ∈ l(a)` with `x̄ = 1 - f`.  So `β a + x` is a
unit, `R = l(a) + R a`, and `a = t a²`.  ACC on the left annihilators `l(aᵏ)` gives `c = aᵐ` with
`l(c²) = l(c)` and `c = s c²`.  Fitting: `ε = s c` is an idempotent, `R ε = R a`, and `ε̄ = f`.

**Over the entry.**  Same statement.  Of ACC on left annihilators only "`l(aᵏ)` stabilises for each
element `a`" is used. -/
@[dart_ring_theorem]
theorem T_101151 : P_67.left R ∧ P_24 R ∧ P_89.left R → P_144 R :=
  fun ⟨hb, h24, hacc⟩ => BezoutCompressible.p144_of_acc hb h24 hacc

/-- **Mirror** (side codes `3 ∧ 0 ∧ 3 ⟹ 0`), by `T_101151` at `Rᵐᵒᵖ`. -/
theorem T_101151_right : P_67.right R ∧ P_24 R ∧ P_89.right R → P_144 R :=
  fun ⟨hb, h24, hacc⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101151 (R := Rᵐᵒᵖ) ⟨hb, P_24.symmetric h24, hacc⟩)

end DartLean
