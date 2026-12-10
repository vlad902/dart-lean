module

public import DartLean.Slop.CommutativeAlgebra.DerivationExtension
public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

-- Force the canonical `ℤ`-algebra structure, matching `DartLean/Slop/CommutativeAlgebra/DerivationExtension.lean`,
-- so that the `Derivation ℤ _ _` produced there is accepted here.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # DART `RING_000028`: a non-Artinian simple ring

DaRT: *Let `k` be a `ℚ` algebra, and let `d` be a non-inner derivation on `k`, and suppose `k` is
`d`-simple (meaning that for all ideals `I ◁ k`, `d(I) ⊆ I` implies `I = {0}` or `I = k`.) The
required ring is the differential polynomial ring `R = k[x; d]`.*

(Earlier versions of DaRT asked for `k` simple of characteristic `0`; the present family is
wider, e.g. `k = ℚ[t]`, `d = d/dt` is `d`-simple but not simple, and gives the Weyl algebra
`RING_000066`.)

This is an Ore extension with **no twist**: the only relation imposed is

  `x * a = a * x + d a`  for `a ∈ k`,

so `R` is the free left `k`-module on `1, x, x², …` and multiplication is forced by the Leibniz
rule.  The construction is `DartLean.DiffPoly`, in
`DartLean/Slop/OreExtension/DifferentialPolynomial.lean`; Mathlib's `SkewPolynomial` is the *twist-only*
extension `k[x; σ]` and carries no derivation, so it cannot be used here.

## Layout

* `R_28.Param` carries DaRT's hypotheses verbatim and nothing more: a ring `k` with an
  `Algebra ℚ k` structure, a derivation `d : k → k` which is **not inner** (not of the form
  `a ↦ c * a - a * c`), and **`d`-simplicity**: every two-sided ideal `I` with `d(I) ⊆ I` is `⊥`
  or `⊤`.  The derivation is a `RingDerivation` (additive and Leibniz, the noncommutative notion
  — Mathlib's `Derivation R A M` insists that `A` be commutative).  No `ℚ`-linearity is imposed,
  and none is lost: an additive map of a `ℚ`-algebra is automatically `ℚ`-linear, since
  `n • d (q • a) = d (n • q • a)` for `n = q.den`.  The ring `k` is nontrivial (on the zero ring
  every derivation is inner) and hence of characteristic `0`; both are instances below.
* `R_28.Param.nonempty` is witnessed by `k = ℚ(t)`, `d = d/dt`.  A commutative ring has *no*
  nonzero inner derivations (`c * a - a * c = 0`), so "non-inner" reduces to `d ≠ 0`, and
  `d/dt (t) = 1 ≠ 0`.  `ℚ(t)` is `d`-simple because it is a field.
  The derivation itself is `Polynomial.derivative` pushed through the fraction field by
  `DartLean.derivLocalization` (Stacks 07PE(2)), which is the only place a concrete example
  appears.
* `R_28 prm := DiffPoly prm.d` is an explicit function of `R_28.Param`; every fact about `R_28`
  is stated for an arbitrary `prm`, hence about *every* ring meeting DaRT's description.

**Scope.** This file is the definition only: the ring structure, the constants `R_28.C`, the
variable `R_28.X`, and the defining relation `R_28.X_mul_C`.  That `R_28` really is simple
(McConnell–Robson 1.8.4) is `P_3_R_28` in `Properties.lean`.
-/

/-- DaRT's free parameters for `RING_000028`: a `ℚ`-algebra `k`, a non-inner derivation `d` on
`k`, and `d`-simplicity of `k`. -/
structure R_28.Param where
  /-- DaRT: *let `k` be a `ℚ` algebra…* -/
  k : Type u
  [ring : Ring k]
  /-- DaRT: *…a `ℚ` algebra…* -/
  [algebra : Algebra ℚ k]
  /-- DaRT: *…and let `d` be a … derivation on `k`*. -/
  d : RingDerivation k
  /-- DaRT: *…a **non-inner** derivation…* -/
  not_inner : ¬ d.IsInner
  /-- DaRT: *…suppose `k` is `d`-simple (meaning that for all ideals `I ◁ k`, `d(I) ⊆ I` implies
  `I = {0}` or `I = k`.)* -/
  dSimple : ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤

attribute [instance] R_28.Param.ring R_28.Param.algebra

/-- The coefficient ring is nontrivial: on the zero ring every derivation is inner. -/
instance R_28.Param.nontrivial (prm : R_28.Param.{u}) : Nontrivial prm.k := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact prm.not_inner ⟨0, fun _ => Subsingleton.elim _ _⟩

/-- The coefficient ring has characteristic `0`: it is a nontrivial `ℚ`-algebra. -/
instance R_28.Param.charZero (prm : R_28.Param.{u}) : CharZero prm.k := algebraRat.charZero prm.k

namespace R_28

/-- A simple ring is `d`-simple for every `d`. -/
theorem dSimple_of_isSimpleRing {k : Type*} [Ring k] [IsSimpleRing k] (d : RingDerivation k) :
    ∀ I : TwoSidedIdeal k, (∀ a ∈ I, d a ∈ I) → I = ⊥ ∨ I = ⊤ :=
  fun I _ => IsSimpleOrder.eq_bot_or_eq_top I

/-- The image of a ring map `ℚ → k` is central. -/
theorem ratHom_commute {k : Type*} [Ring k] (φ : ℚ →+* k) (q : ℚ) (x : k) :
    φ q * x = x * φ q := by
  set i := φ ((q.den : ℚ)⁻¹) with hi
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hd : (q.den : k) * i = 1 := by
    rw [hi, ← map_natCast φ, ← map_mul, mul_inv_cancel₀ hq, map_one]
  have hd' : i * (q.den : k) = 1 := by
    rw [hi, ← map_natCast φ, ← map_mul, inv_mul_cancel₀ hq, map_one]
  have hc : ∀ y : k, i * y = y * i := fun y => by
    calc i * y = i * (y * ((q.den : k) * i)) := by rw [hd, mul_one]
      _ = i * ((q.den : k) * y) * i := by rw [(Nat.cast_commute q.den y).eq]; noncomm_ring
      _ = y * i := by rw [← mul_assoc, hd', one_mul]
  rw [← Rat.num_div_den q, div_eq_mul_inv, map_mul, map_intCast, mul_assoc, hc, ← mul_assoc,
    (Int.cast_commute q.num x).eq, mul_assoc]

/-- The `ℚ`-algebra structure carried by a ring map `ℚ → k` (whose image is automatically
central, `ratHom_commute`). -/
abbrev ratAlgebra {k : Type*} [Ring k] (φ : ℚ →+* k) : Algebra ℚ k :=
  φ.toAlgebra' (ratHom_commute φ)

/-! ## The witness `(ℚ(t), d/dt)` -/

open Polynomial

/-- `d/dt` on `ℚ[t]`. -/
noncomputable def polyDeriv : Derivation ℤ (Polynomial ℚ) (Polynomial ℚ) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap (derivative (R := ℚ)).toAddMonoidHom) fun a b => by
    change derivative (a * b) = a • derivative b + b • derivative a
    rw [derivative_mul]
    simp only [smul_eq_mul]
    ring

@[simp] theorem polyDeriv_X : polyDeriv Polynomial.X = 1 := by
  change derivative (Polynomial.X : Polynomial ℚ) = 1
  simp

/-- `d/dt` on `ℚ(t)`, obtained from `d/dt` on `ℚ[t]` by Stacks 07PE(2). -/
noncomputable def ratDeriv : Derivation ℤ (RatFunc ℚ) (RatFunc ℚ) :=
  derivLocalization polyDeriv (nonZeroDivisors (Polynomial ℚ)) (RatFunc ℚ)

theorem ratDeriv_X : ratDeriv (RatFunc.X : RatFunc ℚ) = 1 := by
  rw [← RatFunc.algebraMap_X, ratDeriv, derivLocalization_algebraMap, polyDeriv_X, map_one]

/-- `d/dt` on `ℚ(t)` as a `RingDerivation`. -/
noncomputable def ratRingDeriv : RingDerivation (RatFunc ℚ) :=
  RingDerivation.ofDerivation ratDeriv

/-- The witness coefficient ring `ℚ(t)`, placed in `Type u`. -/
abbrev Wit : Type u := ULift.{u} (RatFunc ℚ)

instance : CharZero Wit.{u} :=
  (ULift.ringEquiv : Wit.{u} ≃+* RatFunc ℚ).toRingHom.charZero

/-- `d/dt` transported to `ULift (ℚ(t))`. -/
noncomputable def witDeriv : RingDerivation Wit.{u} :=
  ratRingDeriv.congr (ULift.ringEquiv (R := RatFunc ℚ)).symm

theorem witDeriv_X : witDeriv.{u} (ULift.up RatFunc.X) = 1 := by
  rw [witDeriv, RingDerivation.congr_apply, RingEquiv.symm_symm,
    show ULift.ringEquiv (ULift.up (RatFunc.X : RatFunc ℚ)) = RatFunc.X from rfl,
    ratRingDeriv, RingDerivation.ofDerivation_apply, ratDeriv_X, map_one]

/-- The witness derivation is not inner: `ℚ(t)` is commutative, so its only inner derivation is
`0`, and `d/dt` does not kill `t`. -/
theorem not_isInner_witDeriv : ¬ (witDeriv.{u}).IsInner :=
  RingDerivation.not_isInner_of_apply_ne_zero (a := ULift.up RatFunc.X)
    (by rw [witDeriv_X]; exact one_ne_zero)

end R_28

/-- Vacuity guard: an empty `Param` would make every cell about `R_28` vacuously true.  Witness:
`k = ℚ(t)`, `d = d/dt`. -/
instance R_28.Param.nonempty : Nonempty R_28.Param.{u} :=
  ⟨{ k := R_28.Wit.{u}
     d := R_28.witDeriv.{u}
     not_inner := R_28.not_isInner_witDeriv.{u}
     dSimple := R_28.dSimple_of_isSimpleRing _ }⟩

/-- **DaRT's `RING_000028`**: the differential polynomial ring `k[x; d]` of a `d`-simple
`ℚ`-algebra `k` and a non-inner derivation `d`. -/
@[implicit_reducible]
noncomputable def R_28 (prm : R_28.Param.{u}) : Type u := DiffPoly prm.d

noncomputable instance (prm : R_28.Param.{u}) : Ring (R_28 prm) :=
  inferInstanceAs (Ring (DiffPoly prm.d))

instance (prm : R_28.Param.{u}) : Nontrivial (R_28 prm) :=
  inferInstanceAs (Nontrivial (DiffPoly prm.d))

namespace R_28

/-- The coefficient ring `k` inside `R = k[x; d]`. -/
noncomputable abbrev C (prm : Param.{u}) : prm.k →+* R_28 prm := DiffPoly.C prm.d

/-- The variable `x` of `R = k[x; d]`. -/
noncomputable abbrev X (prm : Param.{u}) : R_28 prm := DiffPoly.X prm.d

/-- **DaRT's defining relation**: `x * a = a * x + d a`. -/
theorem X_mul_C (prm : Param.{u}) (a : prm.k) :
    X prm * C prm a = C prm a * X prm + C prm (prm.d a) :=
  DiffPoly.X_mul_C prm.d a

/-- `k` embeds in `k[x; d]`. -/
theorem C_injective (prm : Param.{u}) : Function.Injective (C prm) := DiffPoly.C_injective prm.d

/-- `R` is the free left `k`-module on the powers of `x`. -/
theorem monomial_eq (prm : Param.{u}) (n : ℕ) (a : prm.k) :
    DiffPoly.monomial prm.d n a = C prm a * X prm ^ n :=
  DiffPoly.monomial_eq prm.d n a

end R_28

attribute [dart_ring] R_28

end DartLean
