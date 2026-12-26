module

public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Polynomial.MvPolynomialIntImage
public import DartLean.Slop.Endomorphism.KaplanskyCenter
public import DartLean.Slop.Framework.FiniteTypeRefutation
public import DartLean.Slop.Rings.R_100202.Def
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_63.P_176
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_176`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- `PROP_000176` (semi-Noetherian) does not pass to quotients (`METAPROP_000004`). Witness:
`ℤ[X_a : a ∈ R_63] ↠ R_63` (`imageOf_mvPolynomial_int`); the polynomial ring has `J = 0`
(`MvPolynomial.jacobson_eq_bot_of_isDomain`), hence is semi-Noetherian
(`P_176_of_jacobson_eq_bot`), while `R_63 = ℤ ⋉ ℤ(2^∞)` is not (`not_P_176_left_R_63`). -/
@[dart_metaproperty]
theorem not_MP_4_P_176.{u} : ¬ MP_4.{u} P_176 :=
  (imageOf_mvPolynomial_int R_63.{0}).not_MP_4
    (P_176.ulift_iff.mpr (P_176_of_jacobson_eq_bot MvPolynomial.jacobson_eq_bot_of_isDomain))
    (fun h => not_P_176_left_R_63 (P_176.ulift_iff.mp h))

/-- `PROP_000176` (semi-Noetherian) does not pass to localizations (`METAPROP_000009`).
Witness: `R = ℚ[ℚ≥0][Y]` has `J(R) = 0`, hence is semi-Noetherian (`P_176_of_jacobson_eq_bot`);
its localization at the prime `𝔭[Y]` (`𝔭` the augmentation ideal of `ℚ[ℚ≥0]`, `𝔭 = 𝔭²`) is local
with nonzero idempotent maximal ideal, which has no maximal proper submodule
(`R_100180.not_P_176_of_maximalIdeal_le_sq`). -/
@[dart_metaproperty]
theorem not_MP_9_P_176.{u} : ¬ MP_9.{u} P_176 :=
  R_100180.localizationOf.not_MP_9 (P_176.ulift_iff.mpr R_100180.P_176_R)
    (fun h => R_100180.not_P_176_T (P_176.ulift_iff.mp h))

/-- `PROP_000176` does not pass to the centre (`METAPROP_000010`). DART-unrecorded. Witness:
Kaplansky's ring `R = F + A·1 ⊆ End_K(K^(ℕ))` (Lam, GTM 131, (11.21)) with `Z(R) ≅ A`
(`KaplanskyCenter`), `A = R_100180.T`: `J(R) = 0` makes `R` semi-Noetherian
(`P_176_of_jacobson_eq_bot`), while the centre `≅ R_100180.T = ℚ[ℚ≥0][Y]_{𝔭[Y]}` is local with
`𝔪 = 𝔪² ≠ 0`, hence not semi-Noetherian. -/
@[dart_metaproperty]
theorem not_MP_10_P_176.{u} : ¬ MP_10.{u} P_176 :=
  KaplanskyCenter.not_MP_10 KaplanskyCenter.TT
    (P_176.ulift_iff.mpr (KaplanskyCenter.P_176_left KaplanskyCenter.TT))
    (fun h => KaplanskyCenter.not_P_176_TT (P_176.ulift_iff.mp h))

@[dart_metaproperty]
theorem not_MP_15_P_176.{u} : ¬ MP_15.{u} P_176 :=
  (imageOf_mvPolynomial_int R_63.{0}).not_MP_15
    (P_176.ulift_iff.mpr (P_176_of_jacobson_eq_bot MvPolynomial.jacobson_eq_bot_of_isDomain))
    (fun h => not_P_176_left_R_63 (P_176.ulift_iff.mp h))

/-- **`MP_13` (adic completion) — REFUTED.**  DaRT-unrecorded.  `B` = convergent
real sequences is semiprimitive, hence semi-Noetherian; the ideal `K` of eventually-zero sequences
has local units, so the `K`-adic completion of `B` is `B ⧸ K`; and `B ⧸ K` is not semi-Noetherian
(the null sequences give a nonzero ideal `N ≤ J` with `N = N²`).  See
`DartLean/Slop/Rings/R_100202/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_176.{u} : ¬ MP_13.{u} P_176 :=
  not_MP_13_of_surjective_ker_localUnits (Ideal.Quotient.mk R_100202.K)
    Ideal.Quotient.mk_surjective
    (fun x hx => R_100202.exists_mul_eq (by rwa [Ideal.mk_ker] at hx) |>.imp
      fun e he => ⟨by rw [Ideal.mk_ker]; exact he.1, he.2⟩)
    (P_176.ulift_iff.mpr P_176_left_R_100202)
    (fun h => R_100202.not_P_176_A (P_176.ulift_iff.mp h))

end DartLean
