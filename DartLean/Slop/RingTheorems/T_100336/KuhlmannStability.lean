module

public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.LocalGlobal
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.RankReduction
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.MixedChar
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.Core

@[expose] public section

/-!
# The generalized stability theorem and `V(x)` N-2

Source: F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans.
Amer.
Math. Soc. 362 (2010) 5697–5727, §5 (proof of (R4)), as used in S. Lyu, *The Japanese and
universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Corollary 19.
-/

/-!
## The stability theorem for Gauss extensions of algebraically closed fields

Helpers are in `KuhlmannStability/`.
Reference: Kuhlmann 2010 §5 (proof of (R4), Lemma 5.5).  Kuhlmann's Prop 2.18 (numeric defect
under unramified base change) is not needed: the core inducts on Galois extensions through the
inertia field, and Lemma 5.5 uses a residue-free count (`KuhlmannStability/Residual.lean`).

Exported:

* `IsGaussCompletion.of_finiteDimensional` — `𝒞` is closed under finite extensions.
* `isInertiallyGenerated_of_isGaussCompletion` — Kuhlmann Lemma 5.5 (residue-transcendental
  case): via "members of `𝒞` that are inertially generated have no proper immediate finite
  extension" (inertia field `T` of the normal hull, `E·T/T` immediate, a degree-`p` Galois or
  purely inseparable subextension of `E·T/T` would be immediate, contradicting
  `isDefectless_of_isGalois_of_charP`/`isDefectless_of_isGalois_of_charZero`).
* `isDefectless_of_isGaussCompletion` — **the core**: every finite extension of a member of `𝒞`
  is defectless (strong induction on the degree through the inertia field `exists_inertiaField`, the
  degree-`p` normal forms and towers `isDefectless_of_tower`).
* `isN2_gaussLoc_one` — `V(x)` is N-2 for every valuation ring `V` with algebraically
  closed fraction field (proved here from the rank reduction `KuhlmannStability/RankReduction.lean`,
  the
  local–global step `isN2_gaussLoc_one_of_core` and the core).
-/

universe u

namespace DartLean

/-- Finite extensions of members of `𝒞` are in `𝒞`. -/
theorem IsGaussCompletion.of_finiteDimensional {K N : Type u} [Field K] [IsAlgClosed K] [Field N]
    [Algebra K N] {O : ValuationSubring N} (hN : IsGaussCompletion K N O) (E : Type u) [Field E]
    [Algebra N E] [Algebra K E] [IsScalarTower K N E] [FiniteDimensional N E]
    (W : ValuationSubring E) (hW : W.comap (algebraMap N E) = O) :
    IsGaussCompletion K E W :=
  hN.of_finiteDimensional' E W hW

/-- **Kuhlmann 2010 Lemma 5.5.** Every member of `𝒞` is inertially generated. -/
theorem isInertiallyGenerated_of_isGaussCompletion {K N : Type u} [Field K] [IsAlgClosed K]
    [Field N] [Algebra K N] {O : ValuationSubring N} (hN : IsGaussCompletion K N O) :
    IsInertiallyGenerated K N O :=
  hN.isInertiallyGenerated

/-- **The core (generalized stability theorem, residue-transcendental Gauss case over an
algebraically closed base, complete rank one).** -/
theorem isDefectless_of_isGaussCompletion (K N : Type u) [Field K] [IsAlgClosed K] [Field N]
    [Algebra K N] (O : ValuationSubring N) (hN : IsGaussCompletion K N O) (E : Type u) [Field E]
    [Algebra N E] [FiniteDimensional N E] : IsDefectless O E :=
  isDefectless_of_isGaussCompletion' hN E

/-- For a valuation ring `V` with algebraically closed fraction field, `V(x)` is N-2. -/
theorem isN2_gaussLoc_one (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [IsAlgClosed (FractionRing V)] : IsN2 (GaussLoc V 1) :=
  isN2_gaussLoc_one_of_finite_rank
    (fun W _ _ _ _ d _ => isN2_gaussLoc_one_of_krullDimLE
      (fun W' _ _ _ _ _ => isN2_gaussLoc_one_of_core
        (fun K N _ _ _ _ O hN E _ _ _ => isDefectless_of_isGaussCompletion K N O hN E) W')
      W d) V

end DartLean
