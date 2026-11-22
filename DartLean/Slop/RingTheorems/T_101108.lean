module

public import DartLean.Slop.Divisibility.BezoutSemiperfectCompressible
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is Bezout on the left AND ring is semiperfect `===>` ring is compressible."*

**Citation.**  `citation: []`.  The structural input has a source: Warfield, *Serial rings and
finitely presented modules*, J. Algebra 37 (1975) 187–222, Thm 1.14 (a semiperfect ring whose
f.g. left ideals are principal is a finite product of full matrix rings over local rings), but the
compressibility conclusion is not stated there, and the proof below does not go through that
structure theorem.

**Proof** (`BezoutSemiperfect.p144` in `DartLean/Slop/Divisibility/BezoutSemiperfectCompressible.lean`).
Only "`Rc + Ry` is principal" is used.
1. *Key step.*  If `c` is idempotent, `(1 - c) R c ⊆ J` and `R ⧸ J` is left Noetherian, then
   `c R (1 - c) = 0`.  For `y = c r (1 - c)` write `Rc + Ry = Ra`.  Then `(1 - c) a ∈ J a`, so
   `a ∈ R(ca)` and `Rc + Ry = R(ca)`.  Now `c a c` has a left inverse in the corner `cRc`, which is
   Dedekind-finite modulo `J` (lift `UV = 1` for `U = g + (1 - c)`, `V = cac + (1 - c)`), so `cac`
   is a unit of `cRc`; with `y = δ(ca)` and `y c = 0` this forces `y = 0`.
2. *Central support.*  For an idempotent `e`, the two-sided ideal `R̄ēR̄` of the semisimple ring
   `R̄ = R ⧸ J` is `R̄f` for a central idempotent `f` (complement plus semiprimeness).  Lift `f` to
   an idempotent `u` (lift/rad).  Step 1 applied to `u` and to `1 - u` makes `u` central; then
   `e(1 - u)` is an idempotent in `J`, so `e u = e`, and `u ∈ ReR + J` gives `u ∈ ReR`.
3. The Morita step `cornerCenter_eq_centerCorner_of_mem_span` turns step 2 into
   `Z(eRe) = e Z(R) e`.

**Over the entry.**  Same statement.  Of semiperfect, only "semilocal" and "central idempotents of
`R ⧸ J` lift to idempotents" are used. -/
@[dart_ring_theorem]
theorem T_101108 : P_67.left R ∧ P_25 R → P_144 R := by
  rintro ⟨hbez, h25⟩
  have : IsBezout R := hbez
  exact BezoutSemiperfect.p144 h25

/-- **Mirror** (side codes `3 ∧ 0 ⟹ 0`), by `T_101108` at `Rᵐᵒᵖ`. -/
theorem T_101108_right : P_67.right R ∧ P_25 R → P_144 R :=
  fun ⟨hb, h25⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_144).mpr
    (T_101108 (R := Rᵐᵒᵖ) ⟨hb, P_25.symmetric h25⟩)

end DartLean
