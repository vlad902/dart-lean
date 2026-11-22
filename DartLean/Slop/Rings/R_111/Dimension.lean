module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_111.Def
public import DartLean.Slop.Rings.R_111.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Polynomial.Cardinal
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_100310
public import DartLean.Slop.RingTheorems.T_100363
public import DartLean.Slop.RingTheorems.T_425
public import DartLean.Slop.Dimension.GlobalDimensionBounds

@[expose] public section

/-!
# `RING_000111`: dimensions

Cardinality, Krull dimension and a lower bound on the right global dimension.
-/

open Cardinal

namespace DartLean

namespace R_111

/-- `#A ≤ max ℵ₀ #k`: `A` is a localization of `F[y]`, `F = k(t₀, t₁, …)`. -/
theorem mk_Aalg_le (prm : R_111.Param.{u}) : #(Aalg prm) ≤ max ℵ₀ #prm.k := by
  refine (IsLocalization.cardinalMk_le (den prm)).trans ?_
  rw [Polynomial.cardinalMk_eq_max, IsFractionRing.cardinalMk (R := ShiftBase.P prm.k)]
  exact max_le (CardFam.mk_mvPolynomial_le₀) (le_max_left _ _)

/-- The coefficient field `k` inside `A`. -/
noncomputable def kToA (prm : R_111.Param.{u}) : prm.k →+* Aalg prm :=
  (algebraMap (Polynomial (F prm)) (Aalg prm)).comp
    (Polynomial.C.comp ((algebraMap (ShiftBase.P prm.k) (F prm)).comp MvPolynomial.C))

end R_111

/-- **`RING_000111` has cardinality `#k ^ ℵ₀`** (`DIM_000003`).  `R_111` is (the opposite of) a
skew power series ring over `A`, so `#R_111 = #A ^ ℵ₀`, and `k ↪ A` with `#A ≤ max ℵ₀ #k`. -/
@[dart_ring_fact]
theorem R_111_card_eq (prm : R_111.Param.{u}) : Cardinal.mk (R_111 prm) = (#prm.k) ^ ℵ₀ := by
  have e : R_111 prm ≃ (ℕ → R_111.Aalg prm) :=
    MulOpposite.opEquiv.symm.trans
      ⟨SkewPowerSeries.coeff, SkewPowerSeries.ofCoeff, fun _ => rfl, fun _ => rfl⟩
  rw [e.cardinal_eq, CardFam.mk_nat_arrow]
  exact CardFam.power_aleph0_eq_of_le (R_111.kToA prm).injective (R_111.mk_Aalg_le prm)

/-- **`DIM_000001` for `RING_000111`: classical Krull dimension `2`.**  `R_111` is the
opposite of `S = A[[x; φ]]` (Puninski convention), whose primes are exactly
`0 ⊊ {f₀ = 0} ⊊ {f₀ ∈ yA}` (`R_111.ringClassicalKrullDim_S`). -/
@[dart_ring_fact]
theorem R_111_krullDim_eq (prm : R_111.Param.{u}) :
    ringClassicalKrullDim (R_111 prm) = 2 := by
  change ringClassicalKrullDim (R_111.S prm)ᵐᵒᵖ = 2
  rw [ringClassicalKrullDim_op]
  exact R_111.ringClassicalKrullDim_S prm

@[dart_ring_fact]
theorem R_111_krullDim_op_eq (prm : R_111.Param.{u}) :
    ringClassicalKrullDim (R_111 prm)ᵐᵒᵖ = 2 := by
  rw [ringClassicalKrullDim_op]
  exact R_111_krullDim_eq prm

section

universe u

/-! ## `RING_000111`: lower bound on the right global dimension

`R_111` is a local left uniserial domain that fails ACC on principal right ideals
(`not_P_88_right_R_111`), so it is not right semi-Noetherian (`T_100363`), hence not right
hereditary (`T_100310`), hence `r.gl.dim R_111 ≥ 2`.

The exact value (`DIM_000004`, right) is not decided.  Known: `r.gl.dim ≤ n + 2` when
`|R_111| = |k|^ℵ₀ = ℵₙ` (Osofsky, *Upper bounds on homological dimensions*, Nagoya Math. J. 32
(1968), since `l.gl.dim = 1`); the non-projective right ideal `Rx` is not countably generated
even for countable `k`, so the countable-ring bounds do not apply to any member of the family. -/

/-- **`2 ≤ r.gl.dim R_111`**: `R_111` is not right hereditary. -/
theorem two_le_globalDimension_R_111_op (prm : R_111.Param.{u}) :
    (2 : WithBot ℕ∞) ≤ globalDimension.{u} (R_111 prm)ᵐᵒᵖ := by
  have h23 : P_23 (R_111 prm) :=
    (T_71.mp ((T_425 (R := R_111 prm)).mpr (P_154_left_R_111 prm)).2).1
  exact two_le_of_not_le_one fun h =>
    not_P_88_right_R_111 prm (T_100363 ⟨h23, T_100310 ((globalDimension_le_one_iff _).mp h)⟩)

end

end DartLean
