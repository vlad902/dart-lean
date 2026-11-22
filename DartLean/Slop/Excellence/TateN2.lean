module

public import DartLean.Slop.Excellence.N2Japanese
public import DartLean.Slop.CommutativeAlgebra.TateCore
public import DartLean.Slop.CommutativeAlgebra.RegularLocalUFD

@[expose] public section

universe u

namespace DartLean

open PowerSeries

/-!
# Tate's theorem and N-2 for power series rings over a field

**Stacks [032P](https://stacks.math.columbia.edu/tag/032P)** (Algebra, Lemma 10.161.16, Tate) and
its corollary **[032Q](https://stacks.math.columbia.edu/tag/032Q)** (Lemma 10.161.17), specialised
to the only case Stacks [032W](https://stacks.math.columbia.edu/tag/032W) needs:
`k⟦X₁,…,X_e⟧` is N-2 for every field `k`.

The specialisation removes one input of 10.161.17 that would otherwise be needed, namely Algebra
Lemma 10.37.9 ("`R` normal `⟹` `R⟦x⟧` normal"): here the base of each induction step is
`A = k⟦X₁,…,X_e⟧`, which is *regular local*, so `A⟦X⟧` is regular local too
(`PowerSeries.isRegularLocalRing_of_isRegularLocalRing`) and therefore normal for free.
-/

/-- The kernel of `constantCoeff` is `(X)`. -/
theorem ker_constantCoeff (A : Type u) [CommRing A] :
    RingHom.ker (PowerSeries.constantCoeff (R := A)) = Ideal.span {(X : PowerSeries A)} := by
  ext g
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hg := PowerSeries.sub_const_eq_shift_mul_X g
    simp only [RingHom.mem_ker.mp h, map_zero, sub_zero] at hg
    rw [hg, Ideal.mem_span_singleton']
    exact ⟨(mk fun p ↦ (coeff (p + 1)) g), rfl⟩
  · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h
    simp [RingHom.mem_ker, ← hw]

/-- `A⟦X⟧ ⧸ (X) ≃ A`. -/
noncomputable def quotientSpanXEquiv (A : Type u) [CommRing A] :
    (PowerSeries A ⧸ Ideal.span {(X : PowerSeries A)}) ≃+* A :=
  (Ideal.quotEquivOfEq (ker_constantCoeff A).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := PowerSeries.constantCoeff (R := A)) fun a => ⟨PowerSeries.C a, by simp⟩)

/-- **Stacks [032N](https://stacks.math.columbia.edu/tag/032N)** (Algebra, Lemma 10.161.12,
Nagata): *a Noetherian domain is N-2 as soon as the integral closure in every finite **purely
inseparable** extension of its fraction field is finite* (TauCeti's
`IsJapanese.of_isPurelyInseparable`; no hypothesis on the characteristic is needed). -/
@[stacks 032N]
theorem isN2_of_forall_isPurelyInseparable {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R]
    (h : ∀ (K L : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra R L]
      [Algebra K L] [IsScalarTower R K L], Module.Finite K L → IsPurelyInseparable K L →
      Module.Finite R ↥(integralClosure R L)) :
    IsN2 R :=
  (isN2_iff_isJapanese R).mpr <| .of_isPurelyInseparable (FractionRing R) fun M _ _ _ _ _ _ ↦
    h (FractionRing R) M inferInstance inferInstance

/-- **Stacks [032P](https://stacks.math.columbia.edu/tag/032P)** (Algebra, Lemma 10.161.16,
**Tate**): *let `R` be a normal Noetherian domain, `x ∈ R`, and suppose `R ⧸ xR` is a domain and
N-2 and that `R` is `x`-adically complete.  Then `R` is N-2.* -/
@[stacks 032P]
theorem isN2_of_isAdicComplete_span_singleton {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (x : R) [IsAdicComplete (Ideal.span {x}) R]
    (hdom : IsDomain (R ⧸ Ideal.span {x})) (hN2 : IsN2 (R ⧸ Ideal.span {x})) : IsN2 R := by
  by_cases hx0 : x = 0
  · subst hx0
    refine IsN2.of_ringEquiv ?_ hN2
    refine (Ideal.quotEquivOfEq ?_).trans (RingHom.quotientKerEquivOfSurjective
      (f := RingHom.id R) Function.surjective_id)
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    ext z
    simp [RingHom.mem_ker]
  by_cases hchar : CharZero R
  · exact isN2_of_charZero R
  · have hp : CharP R (ringChar R) := ringChar.charP R
    have hpne : ringChar R ≠ 0 := fun h => hchar (by
      have : CharP R 0 := h ▸ hp
      exact CharP.charP_to_charZero R)
    have hpprime : Nat.Prime (ringChar R) :=
      (CharP.char_is_prime_or_zero R (ringChar R)).resolve_right hpne
    have _ : Fact (Nat.Prime (ringChar R)) := ⟨hpprime⟩
    have hxp : (Ideal.span {x}).IsPrime := Ideal.Quotient.isDomain_iff_prime _ |>.mp hdom
    refine isN2_of_forall_isPurelyInseparable fun K L _ _ _ _ _ _ _ hfin hins => ?_
    have _ : CharP K (ringChar R) :=
      charP_of_injective_algebraMap (IsFractionRing.injective R K) (ringChar R)
    have _ : Module.Finite K L := hfin
    have _ : IsPurelyInseparable K L := hins
    exact finite_integralClosure_of_isPurelyInseparable (R := R) (K := K) (L := L) x hx0 hxp hN2
      (ringChar R)

/-- **Stacks [032Q](https://stacks.math.columbia.edu/tag/032Q)** (Algebra, Lemma 10.161.17) in the
regular case: if `A` is a *regular local* domain which is N-2, then so is `A⟦X⟧`. -/
@[stacks 032Q]
theorem isN2_powerSeries {A : Type u} [CommRing A] [IsRegularLocalRing A] (h : IsN2 A) :
    IsN2 (PowerSeries A) := by
  have hdomA : IsDomain A := isDomain_of_isRegularLocalRing A
  have hreg : IsRegularLocalRing (PowerSeries A) := inferInstance
  have hdom : IsDomain (PowerSeries A) := isDomain_of_isRegularLocalRing _
  have huf : UniqueFactorizationMonoid (PowerSeries A) :=
    uniqueFactorizationMonoid_of_isRegularLocalRing (PowerSeries A)
  have hic : IsIntegrallyClosed (PowerSeries A) := inferInstance
  have hq : IsDomain (PowerSeries A ⧸ Ideal.span {(X : PowerSeries A)}) :=
    (quotientSpanXEquiv A).toMulEquiv.isDomain A
  exact isN2_of_isAdicComplete_span_singleton (X : PowerSeries A) hq
    (IsN2.of_ringEquiv (quotientSpanXEquiv A).symm h)

/-- **N-2 for a power series ring in finitely many variables over a field**, the case of Stacks
[032W](https://stacks.math.columbia.edu/tag/032W) that is not covered by the characteristic-zero
trace-form argument. -/
theorem isN2_mvPowerSeries_of_field (k : Type u) [Field k] (e : ℕ) :
    IsN2 (MvPowerSeries (Fin e) k) := by
  induction e with
  | zero =>
      exact IsN2.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) k).symm.toRingEquiv
        (isN2_of_field k)
  | succ e ih =>
      have hdom : IsDomain (MvPowerSeries (Fin e) k) :=
        isDomain_of_isRegularLocalRing (MvPowerSeries (Fin e) k)
      have hps : IsN2 (PowerSeries (MvPowerSeries (Fin e) k)) := isN2_powerSeries ih
      exact IsN2.of_ringEquiv (MvPowerSeries.finSuccEquiv k e).symm.toRingEquiv hps

end DartLean
