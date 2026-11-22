module

public import DartLean.Slop.Localization.GaussianLocalization
public import DartLean.Slop.PowerSeries.SkewPowerSeries

@[expose] public section

namespace DartLean

open Complex SkewPowerSeries

/-! # DART `RING_000153`: Puninski's 2-dimensional uniserial domain

DART's description, verbatim:

> Let `T` be the localization `ℤ[i]_{(2-i)}`.  This is a subring of `ℚ[i]`.  Let `S` be the skew
> power series `ℚ[i][x;σ]` where `σ` is complex conjugation, so that `αx = xᾱ`.  The ring `R` is
> the subring of `S` whose constant terms lie in `T`.

Source: G. Puninski, *Projective modules over the endomorphism ring of a biuniform module*,
J. Pure Appl. Algebra **188** (2004), §7, p. 18 (DART's `CITE_000559`):

> Let `R` be the ring of formal power series `α₀ + xα₁ + x²α₂ + …`, where `α₀ ∈ V₁`,
> `αᵢ ∈ ℚ(i)`, `i ≥ 1`, and a (noncommutative) multiplication is given by the rule `αx = xᾱ`
> (`ᾱ` is a conjugate of `α`).

Two points of the source that DART reproduces faithfully and that this file follows:

* coefficients are written on the **right** of the powers of `x` (`∑ xⁿ αₙ`), which with
  `αx = xᾱ` makes the product `(∑ xᵖ fₚ)(∑ x^q g_q) = ∑ₙ xⁿ (∑_{p+q=n} σ^q(fₚ) g_q)` —
  the convention of `DartLean/Slop/PowerSeries/SkewPowerSeries.lean`;
* `T = V₁ = ℤ[i]_{(2-i)}` is Puninski's `V₁`, the same one used to build `RING_000154`
  (`= End(R₁₅₃/xR₁₅₃)`, his Lemma 7.1); it is supplied by
  `DartLean/Slop/Localization/GaussianLocalization.lean`, together with `ℚ(i)` and conjugation.

The condition "constant term in `T`" really does cut out a subring, and *without* needing any
compatibility between `T` and conjugation: the constant coefficient of a product is the
**untwisted** product of the constant coefficients (the `q = 0` slot of the convolution is the
only one contributing), see `SkewPowerSeries.coeff_zero_mul`.  This matters because conjugation
does *not* preserve `V₁` — it swaps `V₁` and `V₂`.
-/

/-! ### Complex conjugation as an endomorphism of `ℚ(i)` -/

/-- Complex conjugation restricted to `ℚ(i)`, as a ring endomorphism (in fact an involution). -/
def gaussConj : GaussRat →+* GaussRat :=
  RingHom.codRestrict ((starRingEnd ℂ).comp GaussRat.subtype) GaussRat
    (fun z => conj_mem_GaussRat z.property)

@[simp] theorem coe_gaussConj (z : GaussRat) :
    ((gaussConj z : GaussRat) : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl

@[simp] theorem gaussConj_gaussConj (z : GaussRat) : gaussConj (gaussConj z) = z :=
  Subtype.ext (by simp)

theorem gaussConj_injective : Function.Injective gaussConj :=
  Function.LeftInverse.injective gaussConj_gaussConj

/-! ### The ambient skew power series ring `S = ℚ(i)[[x; σ]]` -/

/-- `S = ℚ(i)[[x; σ]]`, DART's ambient ring: skew power series over `ℚ(i)` twisted by complex
conjugation, with `αx = xᾱ`. -/
abbrev R_153Series : Type := SkewPowerSeries GaussRat gaussConj

instance : IsDomain R_153Series := SkewPowerSeries.isDomain_of_injective gaussConj_injective

/-! ### The ring `R`: constant term in `T = V₁` -/

/-- DART's `R`: the subring of `S = ℚ(i)[[x; σ]]` of series whose constant term lies in
`T = V₁ = ℤ[i]_{(2-i)}`. -/
def R_153Sub : Subring R_153Series where
  carrier := {f | ((f.coeff 0 : GaussRat) : ℂ) ∈ V₁}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_add, Subring.coe_add] at *
    exact V₁.add_mem hf hg
  neg_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_neg, Subring.coe_neg] at *
    exact V₁.neg_mem hf
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_zero_mul, Subring.coe_mul] at *
    exact V₁.mul_mem hf hg

@[simp] theorem mem_R_153Sub {f : R_153Series} :
    f ∈ R_153Sub ↔ ((f.coeff 0 : GaussRat) : ℂ) ∈ V₁ := Iff.rfl

/-- DART `RING_000153`. -/
@[implicit_reducible]
def R_153 := ↥R_153Sub

instance : Ring R_153 := inferInstanceAs (Ring ↥R_153Sub)

instance : Nontrivial R_153 := inferInstanceAs (Nontrivial ↥R_153Sub)

instance : IsDomain R_153 := inferInstanceAs (IsDomain ↥R_153Sub)

/-! ### `PROP_000001` (commutative) is **false**

DART records `is_commutative: false`, matching Puninski's "a (noncommutative) multiplication".
The witness is the defining relation itself: `i` lies in `T` (indeed in `ℤ[i]`), and
`(C i) · x = x · C(-i) ≠ x · C i`. -/

/-- `i`, as an element of `ℚ(i)`. -/
def gaussI : GaussRat :=
  ⟨Complex.I, ⟨⟨0, 1⟩, 1, one_ne_zero, by simp [GaussianInt.toComplex_def]⟩⟩

@[simp] theorem coe_gaussI : ((gaussI : GaussRat) : ℂ) = Complex.I := rfl

theorem gaussI_mem_V₁ : ((gaussI : GaussRat) : ℂ) ∈ V₁ := by
  have h := gaussInt_mem_gaussLoc prime_piGauss (⟨0, 1⟩ : GaussianInt)
  have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by simp [GaussianInt.toComplex_def]
  rw [hI] at h
  exact h

/-! ### The element `x ∈ R` -/

theorem X_mem_R_153Sub : (SkewPowerSeries.X : R_153Series) ∈ R_153Sub := by simp

/-- The variable `x`, as an element of `R = R_153`. -/
def R_153X : ↥R_153Sub := ⟨SkewPowerSeries.X, X_mem_R_153Sub⟩

@[simp] theorem coe_R_153X : ((R_153X : ↥R_153Sub) : R_153Series) = SkewPowerSeries.X := rfl

theorem R_153X_ne_zero : R_153X ≠ 0 := by
  intro h
  have h1 : ((R_153X : ↥R_153Sub) : R_153Series) = ((0 : ↥R_153Sub) : R_153Series) :=
    congrArg Subtype.val h
  have h2 := congrArg (fun f : R_153Series => SkewPowerSeries.coeff f 1) h1
  simp at h2

/-- `x` is not invertible: the constant term of a product is the product of the constant terms,
and `x` has constant term `0`. -/
theorem not_isUnit_R_153X : ¬ IsUnit R_153X := by
  intro h
  obtain ⟨y, hy, -⟩ := isUnit_iff_exists.mp h
  have hv : (SkewPowerSeries.X : R_153Series) * ((y : ↥R_153Sub) : R_153Series) = 1 :=
    congrArg Subtype.val hy
  have h0 := congrArg (fun f : R_153Series => SkewPowerSeries.coeff f 0) hv
  simp at h0

theorem R_153_not_commutative : ¬ ∀ x y : R_153, x * y = y * x := by
  intro hcomm
  have hx1 : ∀ a : GaussRat, ((SkewPowerSeries.X : R_153Series) * SkewPowerSeries.C a).coeff 1
      = a := fun a => by
    simpa using SkewPowerSeries.coeff_succ_X_mul (SkewPowerSeries.C a) 0
  have ha : (SkewPowerSeries.C gaussI : R_153Series) ∈ R_153Sub := by
    simpa using gaussI_mem_V₁
  have hb : (SkewPowerSeries.X : R_153Series) ∈ R_153Sub := by simp
  have h := hcomm ⟨_, ha⟩ ⟨_, hb⟩
  have h' : (SkewPowerSeries.C gaussI : R_153Series) * SkewPowerSeries.X
      = SkewPowerSeries.X * SkewPowerSeries.C gaussI := congrArg Subtype.val h
  rw [SkewPowerSeries.C_mul_X] at h'
  have h1 := congrArg (fun f : R_153Series => SkewPowerSeries.coeff f 1) h'
  simp only [hx1] at h1
  have hc : ((gaussConj gaussI : GaussRat) : ℂ) = ((gaussI : GaussRat) : ℂ) := congrArg _ h1
  rw [coe_gaussConj, coe_gaussI] at hc
  norm_num [Complex.ext_iff] at hc

attribute [dart_ring] R_153

end DartLean
