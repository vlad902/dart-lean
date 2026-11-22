module

public import DartLean.Slop.RingProperties.P_33.Def
public import DartLean.Slop.RingProperties.P_33.Meta
public import DartLean.Slop.RingTheorems.T_181
public import DartLean.Slop.NCAdicCompletion.DedekindFinite
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.Rings.R_100110.KoethePolynomial

@[expose] public section

/-! # Hand-written refutations for `P_33` -/

namespace DartLean

section

universe u

/-- **Upper triangular matrices over a reduced commutative ring form an NI ring.**  All three
closure clauses come from `IsNilpotent x ↔ diagHom x = 0`: the nilpotents are the kernel of a ring
homomorphism, hence a two-sided ideal. -/
theorem P_33_UT (m : ℕ) (K : Type u) [CommRing K] [IsReduced K] :
    P_33 (UpperTri.UT m K) :=
  ⟨fun _ _ ha hb => UpperTri.isNilpotent_add_UT ha hb,
   fun _ r ha => UpperTri.isNilpotent_mul_left_UT r ha,
   fun _ r ha => UpperTri.isNilpotent_mul_right_UT r ha⟩

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_33 : ¬ MP_6.{u} P_33 := fun h =>
  not_P_33_UTProd.{u} (h UpperTri.UTFactor.{u} fun _ => P_33_UT _ _)

end

/-- **`PROP_000033` (NI) fails `METAPROP_000013` (`I`-adic completions)** over noncommutative rings.
DaRT-unrecorded. It forces Dedekind-finiteness (`T_181`: NI ⇒ Dedekind finite), and `ℚ⟨x,y⟩ =
R_165` (a domain) has it, but the completion of `R_165` at `ker (R_165 ↠ R_119)` maps onto
Jacobson's algebra `R_119` with kernel in the Jacobson radical, so is not Dedekind finite
(`not_MP_13_of_imp_P_41`). -/
@[dart_metaproperty]
theorem not_MP_13_P_33.{u} : ¬ MP_13.{u} P_33 :=
  not_MP_13_of_imp_P_41 (fun _ _ h ↦ T_181 h) (P_33.ulift_iff.mpr P_33_R_165)

/-- DaRT-unrecorded: `PROP_000033` (NI) does not satisfy `METAPROP_000012` (polynomial rings).
Witness: the vendored Köthe counterexample ring `k ⊕ A` (local, maximal ideal `A` nil, so NI) with
a non-nilpotent matrix in `M₂(A)`.  By Krempa's argument (Fund. Math. **76** (1972), Thm. 1), if
`R[X]` were NI then `A[X]` would be a nil ideal, hence in `J(R[X])`, making `1 - W X` a unit of
`M₂(R[X])` and `W` nilpotent (`R_100110.not_P_33_polynomial`).  Smoktunowicz's nil algebra
(J. Algebra **233** (2000)) is not needed. -/
@[dart_metaproperty]
theorem not_MP_12_P_33.{u} : ¬ MP_12.{u} P_33 := fun h => by
  obtain ⟨S, _, hS, hSX⟩ := R_100110.exists_P_33_not_P_33_polynomial.{u}
  exact hSX (h hS)

end DartLean
