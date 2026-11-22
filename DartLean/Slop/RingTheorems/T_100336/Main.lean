module

public import DartLean.Slop.RingTheorems.T_100336.AbsIntClosure
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability
public import DartLean.Slop.RingTheorems.T_100336.Theorem6
public import DartLean.Slop.RingTheorems.T_100336.Descent
public import DartLean.Slop.RingTheorems.T_100336.Lemma28
public import DartLean.Slop.RingTheorems.T_100336.Lemma29
public import DartLean.Slop.Excellence.JapaneseCompletion

@[expose] public section

/-!
# Lyu's Theorem 4: N-2 Prüfer domains are universally Japanese

Source: S. Lyu, *The Japanese and universally Japanese properties for valuation rings and Prüfer
domains*, J. Algebra (2025), arXiv:2502.12357, Theorem 4 (proof in §3.5), Theorem 7(iii).

* `isN2_gaussLoc` — `V(x₁,…,xₙ)` is N-2 for a valuation ring `V` with algebraically closed fraction
  field, by induction from the one-variable case `isN2_gaussLoc_one`
  (`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability.lean`).
* `isJapanese_of_finiteType_of_prufer` — Theorem 4 (used by `T_100336`).

The absolute integral closure `D∞` (`exists_absIntClosure`) is in `DartLean/Slop/RingTheorems/T_100336/AbsIntClosure.lean`.
-/

universe u

/-!
## `V(x₁,…,xₙ)` is N-2 (all `n`)


Induction on `n` from the one-variable case `isN2_gaussLoc_one` (`DartLean/Slop/RingTheorems/T_100336/KuhlmannStability.lean`),
avoiding Kuhlmann's reduction to transcendence
degree one over non-closed bases (Lemmas 5.1–5.2, Cor 2.25): for `W = V(x₁,…,xₙ)` (N-2 by
induction, a valuation ring), take `D∞ ⊇ W` from `exists_absIntClosure`; `D∞` is Prüfer with
algebraically closed
fraction field and its local rings `(D∞)_𝔪` are valuation rings with algebraically closed
fraction field, so `(D∞)_𝔪(y)` is N-2 by `isN2_gaussLoc_one`; Theorem 6 (`n = 1`) gives `D∞[y]` N-2,
Corollary 27 gives `W[y]` N-2, localization (`IsN2.localization`) gives `W(y)` N-2, and
`W(y) ≅ V(x₁,…,xₙ₊₁)` (`nonempty_ringEquiv_gaussLoc_succ`).  `n = 0`: `V(∅) ≅ V`, and `V` is N-2
since `Frac V` is
algebraically closed and `V` is normal.
-/

namespace DartLean

namespace T100336

open IsLocalRing

/-- An integrally closed domain whose fraction field is algebraically closed is N-2: every finite
extension of the fraction field is trivial, so the integral closure is `⊥`. -/
theorem isN2_of_isAlgClosed_fractionRing (R : Type u) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsAlgClosed (FractionRing R)] : IsN2 R := by
  intro K _ _ _ L _ _ _ _ hfin
  have : IsAlgClosed K :=
    IsAlgClosed.of_ringEquiv (FractionRing R) K (FractionRing.algEquiv R K).toRingEquiv
  have : Module.Finite K L := hfin
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite _ _
  have hsurj := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := L)).2
  have hbot : integralClosure R L = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := hsurj x
    have hy : IsIntegral R y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hx
    obtain ⟨z, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hy
    exact ⟨z, IsScalarTower.algebraMap_apply R K L z⟩
  rw [hbot]
  exact Subalgebra.finite_bot

/-- **Induction step.** If `W` is an N-2 valuation ring, then `W(y)` is N-2 (Lyu §3.5:
`D∞ ⊇ W` from `exists_absIntClosure`, Theorem 6 for `D∞[y]` via `isN2_gaussLoc_one` on the
`(D∞)_𝔪(y)`, Corollary 27 descends to
`W[y]`, then localize). -/
theorem isN2_gaussLoc_one_of_isN2 (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W]
    (hW : IsN2 W) : IsN2 (GaussLoc W 1) := by
  have hpr := isPrufer_of_valuationRing W
  obtain ⟨E, _, _, _, hinj, hE, hac, hdir⟩ := exists_absIntClosure hpr hW
  have hE1 : IsN2 (MvPolynomial (Fin 1) E) := by
    refine isN2_mvPolynomial_of_isAlgClosed hE 1 fun m _ => ?_
    have : IsDomain (Localization.AtPrime m) :=
      IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
    have := valuationRing_localization_atPrime hE m
    have : IsAlgClosed (FractionRing (Localization.AtPrime m)) :=
      isAlgClosed_fractionRing_localization m.primeCompl m.primeCompl_le_nonZeroDivisors
    have : IsDomain (Localization.AtPrime (gaussIdeal (Fin 1) m)) :=
      IsLocalization.isDomain_localization (gaussIdeal (Fin 1) m).primeCompl_le_nonZeroDivisors
    obtain ⟨e⟩ := nonempty_ringEquiv_gaussLoc_localization E m 1
    exact (isN2_gaussLoc_one _).of_ringEquiv e.symm
  have hW1 := isN2_mvPolynomial_of_isN2_union hinj hpr hdir 1 hE1
  exact IsN2.localization hW1 _ (gaussIdeal (Fin 1) (maximalIdeal W)).primeCompl_le_nonZeroDivisors

/-- For a valuation ring `V` with algebraically closed fraction field and every `n`,
`V(x₁,…,xₙ)` is N-2 (Lyu, §3.5 / proof of Theorem 7(iii); here by induction on `n` from
`isN2_gaussLoc_one`,
Theorem 6 (`n = 1`) and Corollary 27). -/
theorem isN2_gaussLoc (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [IsAlgClosed (FractionRing V)] (n : ℕ) : IsN2 (GaussLoc V n) := by
  induction n with
  | zero =>
    have : IsIntegrallyClosed V := isIntegrallyClosed_of_isPrufer (isPrufer_of_valuationRing V)
    have h0 : IsN2 (MvPolynomial (Fin 0) V) :=
      (isN2_of_isAlgClosed_fractionRing V).of_ringEquiv
        (MvPolynomial.isEmptyRingEquiv V (Fin 0)).symm
    exact IsN2.localization h0 _ (gaussIdeal (Fin 0) (maximalIdeal V)).primeCompl_le_nonZeroDivisors
  | succ n ih =>
    obtain ⟨e⟩ := nonempty_ringEquiv_gaussLoc_succ V n
    exact (isN2_gaussLoc_one_of_isN2 (GaussLoc V n) ih).of_ringEquiv e.symm

end T100336

/-!
## Assembly of Lyu's Theorem 4

Assembly of Lyu's proof (§3.5):

* `isN2_mvPolynomial_of_isPrufer_of_isAlgClosed` — Lyu Theorem 7(iii): an absolutely integrally
  closed Prüfer domain has N-2 polynomial rings (Theorem 6 + `isN2_gaussLoc` +
  `nonempty_ringEquiv_gaussLoc_localization`).
* `isN2_mvPolynomial_of_isPrufer_of_isN2` — Lyu §3.5 (`exists_absIntClosure` + Theorem 7(iii) +
  Corollary 27).
* `isN1_of_finiteType_of_injective` — Lemma 29 + §3.5.
* `isJapanese_of_finiteType_of_prufer` — **Lyu Theorem 4**: quotient by the kernel
  (`isPrufer_quotient`, Lemma 28),
  then `P139.isJapanese_of_forall_isN1_of_injective` (Stacks 0351 variant).
-/

namespace T100336

/-- **Lyu Theorem 7(iii).** -/
theorem isN2_mvPolynomial_of_isPrufer_of_isAlgClosed {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) [IsAlgClosed (FractionRing D)] (n : ℕ) :
    IsN2 (MvPolynomial (Fin n) D) := by
  refine isN2_mvPolynomial_of_isAlgClosed hpr n (fun m _ => ?_)
  obtain ⟨e⟩ := nonempty_ringEquiv_gaussLoc_localization D m n
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have : ValuationRing (Localization.AtPrime m) := valuationRing_localization_atPrime hpr m
  have : IsAlgClosed (FractionRing (Localization.AtPrime m)) :=
    isAlgClosed_fractionRing_localization _ m.primeCompl_le_nonZeroDivisors
  have : IsDomain (Localization.AtPrime (gaussIdeal (Fin n) m)) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)
  exact (isN2_gaussLoc _ n).of_ringEquiv e.symm

/-- **Lyu §3.5.** Polynomial rings over an N-2 Prüfer domain are N-2. -/
theorem isN2_mvPolynomial_of_isPrufer_of_isN2 {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (hN2 : IsN2 D) (n : ℕ) : IsN2 (MvPolynomial (Fin n) D) := by
  obtain ⟨E, _, _, _, hinj, hprE, hac, hdir⟩ := exists_absIntClosure hpr hN2
  have := hac
  exact isN2_mvPolynomial_of_isN2_union hinj hpr hdir n
    (isN2_mvPolynomial_of_isPrufer_of_isAlgClosed hprE n)

/-- Finite type domains containing an N-2 Prüfer domain are N-1. -/
theorem isN1_of_finiteType_of_injective {D : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (hJ : P138.IsJapanese D) (S : Type u) [CommRing S] [IsDomain S]
    [Algebra D S] (hft : Algebra.FiniteType D S) (hinj : Function.Injective (algebraMap D S)) :
    IsN1 S :=
  isN1_of_finiteType_of_forall_isN2 hpr
    (fun n => isN2_mvPolynomial_of_isPrufer_of_isN2 hpr (IsN2.of_isJapanese hJ) n) S hft hinj

/-- **Lyu Theorem 4 (hard direction).** An N-2 Prüfer domain is universally Japanese. -/
theorem isJapanese_of_finiteType_of_prufer {D A : Type u} [CommRing D] [IsDomain D]
    (hpr : IsPrufer D) (hJ : P138.IsJapanese D) [CommRing A] [Algebra D A] [IsDomain A]
    (hft : Algebra.FiniteType D A) : P138.IsJapanese A := by
  set 𝔭 := RingHom.ker (algebraMap D A)
  have : 𝔭.IsPrime := RingHom.ker_isPrime _
  let _ : Algebra (D ⧸ 𝔭) A := (RingHom.kerLift (algebraMap D A)).toAlgebra
  have : IsScalarTower D (D ⧸ 𝔭) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hft' : Algebra.FiniteType (D ⧸ 𝔭) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType D (D ⧸ 𝔭) A
  have hinj : Function.Injective (algebraMap (D ⧸ 𝔭) A) := RingHom.kerLift_injective _
  refine P139.isJapanese_of_forall_isN1_of_injective hft' hinj
    (fun S _ _ _ hS hSinj => ?_)
  exact isN1_of_finiteType_of_injective (isPrufer_quotient hpr 𝔭) (isJapanese_quotient hpr hJ 𝔭)
    S hS hSinj

end T100336

end DartLean
