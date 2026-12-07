module

public import DartLean.Slop.Polynomial.ShiftField
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist
public import DartLean.Slop.Idealization.SkewSquareZero
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000040`: the right-not-left coherent ring `(k × k, s)`

DaRT: *Let `s` be a field endomorphism from a countably infinite field `k` to `k` such that the
image `L` has infinite index in `k`.  Define multiplication on `R = k × k` by
`(x, y)(x', y') = (xx', s(x)y' + yx')`.*

`k` and `s` are free parameters, so `R_40` is an explicit function of `R_40.Param`; every cell
about it is stated for an arbitrary `prm`.  "`L` has infinite index" is recorded as
`¬ FiniteDimensional ↥s.fieldRange k`.  The witness is `ℚ(t₀, t₁, …)` with `tᵢ ↦ tᵢ₊₁`
(`DartLean/Slop/Polynomial/ShiftField.lean`).

The underlying type is `k × k` and the multiplication is DaRT's, by `rfl` (`R_40.mul_pair`);
`SkewSquareZero.Dual k` is just a name for that data.

## `RING_000040` is the opposite of `RING_000110`

`RING_000110` is `k[x; σ]/(x²)`, where `(a + bx)(c + dx) = ac + (ad + bσ(c))x`; reversing that
product gives `(ac, σ(a)d + bc)`, which is the rule above.  `R_40OpEquiv` below is that
isomorphism, at *this* ring's parameter; `DartLean/Slop/Idealization/SkewSquareZero.lean` proves it for an arbitrary
`(k, s)`.

**Phase-2 note.**  `R_40` and `R_110` take independent parameters, of different `Param` types
(`R_40.Param` and `R_110.Param`), so a fact proved for an arbitrary `prm : R_110.Param` does
**not** transfer to `R_40` at some `prm' : R_40.Param` — they are unrelated arguments.  State the
work generically — about `SkewSquareZero.Dual k` or `SkewPolynomial k ⧸ SkewSquareZero.sqIdeal k`
for an arbitrary admissible `(k, s)` — and specialize to both rings at the end; then each
left/right cell of one entry gives the mirrored cell of the other for free. -/

/-- DaRT's free parameter for `RING_000040`: a countably infinite field `k` with a field
endomorphism `s` whose image has infinite index. -/
structure R_40.Param where
  /-- The base field. -/
  k : Type u
  [field : Field k]
  [countable : Countable k]
  [infinite : Infinite k]
  /-- The twisting endomorphism. -/
  s : k →+* k
  /-- The image `L = s(k)` has infinite index in `k`. -/
  infinite_index : ¬ FiniteDimensional ↥s.fieldRange k

attribute [instance] R_40.Param.field R_40.Param.countable R_40.Param.infinite

/-- Vacuity guard: an empty `Param` would make every cell about `R_40` vacuously true.  Witness:
`ℚ(t₀, t₁, …)` with the shift `tᵢ ↦ tᵢ₊₁`, whose image `ℚ(t₁, t₂, …)` has infinite index because
`t₀` is transcendental over it. -/
instance R_40.Param.nonempty : Nonempty R_40.Param.{u} :=
  ⟨{ k := ShiftField.{u}
     countable := countable_shiftField.{u}
     infinite := infinite_shiftField.{u}
     s := shiftHom
     infinite_index := not_finiteDimensional_shiftField }⟩

/-- The base field `k`. -/
abbrev R_40A (prm : R_40.Param.{u}) : Type u := prm.k

/-- The action of `Multiplicative ℕ` on `k` by the iterates of `s`; its `φ` is `s`, which is the
twist appearing in DaRT's multiplication rule. -/
noncomputable instance r40Action (prm : R_40.Param.{u}) :
    MulSemiringAction (Multiplicative ℕ) (R_40A prm) :=
  prm.s.powersMulSemiringAction

/-- **DART `RING_000040`**: `R = k × k` with `(x, y)(x', y') = (xx', s(x)y' + yx')`. -/
@[implicit_reducible]
noncomputable def R_40 (prm : R_40.Param.{u}) : Type u := SkewSquareZero.Dual (R_40A prm)

noncomputable instance (prm : R_40.Param.{u}) : Ring (R_40 prm) :=
  inferInstanceAs (Ring (SkewSquareZero.Dual (R_40A prm)))

instance (prm : R_40.Param.{u}) : Nontrivial (R_40 prm) :=
  inferInstanceAs (Nontrivial (SkewSquareZero.Dual (R_40A prm)))

/-- DaRT's multiplication rule, verbatim and by `rfl`. -/
theorem R_40.mul_pair (prm : R_40.Param.{u}) (x y x' y' : R_40A prm) :
    (SkewSquareZero.pair x y * SkewSquareZero.pair x' y' : R_40 prm)
      = SkewSquareZero.pair (x * x') (prm.s x * y' + y * x') := rfl

/-- **`RING_000040` is the opposite ring of `RING_000110`'s construction**, at this ring's own
parameter: `R_40ᵒᵖ ≅ k[x; s]/(x²)`.  See `DartLean/Slop/Idealization/SkewSquareZero.lean`, and the Phase-2 note
above. -/
noncomputable def R_40OpEquiv (prm : R_40.Param.{u}) :
    (R_40 prm)ᵐᵒᵖ ≃+* (SkewPolynomial (R_40A prm) ⧸ SkewSquareZero.sqIdeal (R_40A prm)) :=
  SkewSquareZero.equivOpDual.symm

attribute [dart_ring] R_40

end DartLean
