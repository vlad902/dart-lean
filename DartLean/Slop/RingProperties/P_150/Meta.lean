module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.RingTheory.Henselian.Quotient
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-- **A quotient of a Henselian local ring by a proper ideal is Henselian local.** -/
theorem henselianLocalRing_quotient {R : Type*} [CommRing R] [HenselianLocalRing R]
    (I : Ideal R) (hI : I ≠ ⊤) : HenselianLocalRing (R ⧸ I) :=
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  (Ideal.Quotient.mk I).henselianLocalRing_of_surjective Ideal.Quotient.mk_surjective

@[dart_metaproperty]
theorem MP_4_P_150 : MP_4 P_150 := by
  dsimp [MP_4, P_150, SymmetricRingProperty.ofCommRingProperty, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, hhens⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hcommQ : IsMulCommutative I.ringCon.Quotient :=
    I.ringCon.mk'_surjective.isMulCommutative
  refine ⟨hcommQ, ?_⟩
  let _ : CommRing I.ringCon.Quotient := IsMulCommutative.instCommRing
  have hInetop : I.asIdeal ≠ ⊤ := by
    intro heq
    apply hI
    refine TwoSidedIdeal.eq_top I ?_
    have h1 : (1 : R) ∈ I.asIdeal := heq ▸ Submodule.mem_top
    rwa [TwoSidedIdeal.mem_asIdeal] at h1
  have := henselianLocalRing_quotient I.asIdeal hInetop
  have hiso := TwoSidedIdeal.ringConQuotientRingEquiv I
  have : IsLocalRing I.ringCon.Quotient := hiso.symm.isLocalRing
  exact HenselianLocalRing.of_ringEquiv hiso.symm

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000150`).

`PROP_000150` ("Henselian local") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_150.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_150 : MP_10 P_150 := MP_10_of_isMulCommutative P_150 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000150`).

`PROP_000150` ("Henselian local") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_150.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_150 : MP_8 P_150 := MP_8_of_isMulCommutative P_150 fun ⟨h, _⟩ ↦ h

/-! ## Power series rings (`MP_14`) — **TRUE** -/

open PowerSeries in
/-- **`R⟦X⟧` is Henselian local whenever `R` is.**

The proof is the "composition of Henselian pairs" argument, Stacks
[0DYD](https://stacks.math.columbia.edu/tag/0DYD), specialised to the pair `((X), 𝔐)`:

* `R⟦X⟧` is `(X)`-adically complete (Mathlib's
  `PowerSeries.instIsAdicCompleteSpanSingletonX`), hence `HenselianRing R⟦X⟧ (Ideal.span {X})`
  (Mathlib's `IsAdicComplete.henselianRing`);
* `R⟦X⟧ ⧸ (X) ≅ R` is Henselian local by hypothesis.

Concretely, given a monic `g : R⟦X⟧[Y]` with `g.eval b₀ ∈ 𝔐` and `g'(b₀)` a unit, reduce along
`constantCoeff : R⟦X⟧ →+* R` and apply Hensel in `R` to get `a : R` with `gbar(a) = 0` and
`a - constantCoeff b₀ ∈ 𝔪`.  The constant series `C a` then satisfies `g.eval (C a) ∈ (X)` and
`g'(C a)` is still a unit (it differs from `g'(b₀)` by a multiple of `C a - b₀ ∈ 𝔐`), so the
`(X)`-adic Hensel step upgrades `C a` to an honest root.

No Noetherian, completeness or excellence hypothesis is needed — only that `R` itself is
Henselian local, exactly `P_150`'s predicate.  Contrast `METAPROP_000012`, DART-recorded
**false**: `R[X]` is not even local. -/
theorem henselianLocalRing_powerSeries (R : Type*) [CommRing R] [HenselianLocalRing R] :
    HenselianLocalRing R⟦X⟧ where
  is_henselian := by
    intro g hg b₀ hmem hunit
    classical
    -- Reduce modulo `(X)` along the constant-coefficient map.
    set φ : R⟦X⟧ →+* R := (constantCoeff : R⟦X⟧ →+* R) with hφ
    set gbar : Polynomial R := g.map φ with hgbar
    have hgbarM : gbar.Monic := hg.map φ
    have hevb : gbar.eval (φ b₀) = φ (g.eval b₀) := Polynomial.eval_map_apply φ b₀
    have hderb : gbar.derivative.eval (φ b₀) = φ (g.derivative.eval b₀) := by
      rw [hgbar, Polynomial.derivative_map]
      exact Polynomial.eval_map_apply φ b₀
    -- Hensel downstairs.
    have h1 : gbar.eval (φ b₀) ∈ IsLocalRing.maximalIdeal R := by
      rw [hevb]
      simpa [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff] using hmem
    have h2 : IsUnit (gbar.derivative.eval (φ b₀)) := by
      rw [hderb]; exact hunit.map φ
    obtain ⟨a, haroot, haclose⟩ :=
      HenselianLocalRing.is_henselian (R := R) gbar hgbarM (φ b₀) h1 h2
    -- The constant series `C a` is an approximate root modulo `(X)`.
    set c : R⟦X⟧ := C a with hc
    have hφc : φ c = a := by simp [hc, hφ]
    have hcb : c - b₀ ∈ IsLocalRing.maximalIdeal R⟦X⟧ := by
      rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap, map_sub, hφc]
      exact haclose
    have hroot : g.eval c ∈ Ideal.span {(X : R⟦X⟧)} := by
      have : φ (g.eval c) = 0 := by
        rw [← Polynomial.eval_map_apply φ c, hφc, ← hgbar]
        exact haroot
      exact Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr this)
    -- The derivative stays a unit at `c`, since `c ≡ b₀` modulo the maximal ideal.
    have hdiff : g.derivative.eval c - g.derivative.eval b₀ ∈ IsLocalRing.maximalIdeal R⟦X⟧ := by
      obtain ⟨k, hk⟩ := Polynomial.sub_dvd_eval_sub c b₀ g.derivative
      rw [hk]
      exact Ideal.mul_mem_right _ _ hcb
    have hunitc : IsUnit (g.derivative.eval c) := by
      by_contra hnu
      have hmem' : g.derivative.eval c ∈ IsLocalRing.maximalIdeal R⟦X⟧ :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have : g.derivative.eval b₀ ∈ IsLocalRing.maximalIdeal R⟦X⟧ := by
        have := sub_mem hmem' hdiff
        simpa using this
      exact ((IsLocalRing.mem_maximalIdeal _).mp this) hunit
    -- Hensel upstairs, at the ideal `(X)`.
    obtain ⟨r, hr, hrc⟩ := HenselianRing.is_henselian (R := R⟦X⟧) (I := Ideal.span {(X : R⟦X⟧)})
      g hg c hroot (hunitc.map (Ideal.Quotient.mk _))
    refine ⟨r, hr, ?_⟩
    have hXle : Ideal.span {(X : R⟦X⟧)} ≤ IsLocalRing.maximalIdeal R⟦X⟧ := by
      rw [Ideal.span_le]
      rintro _ rfl
      exact TauCeti.PowerSeries.X_mem_maximalIdeal
    have : r - b₀ = (r - c) + (c - b₀) := by ring
    rw [this]
    exact add_mem (hXle hrc) hcb

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000150`).  See `henselianLocalRing_powerSeries`. -/
@[dart_metaproperty]
theorem MP_14_P_150 : MP_14 P_150 := by
  dsimp [MP_14, P_150, RingProperty.left]
  rintro R _ ⟨hcomm, hhens⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : HenselianLocalRing R := hhens
  exact ⟨inferInstance, henselianLocalRing_powerSeries R⟩

/-! ### Adic completion (`MP_13`) — **TRUE**

DaRT-unrecorded.  The `I`-adic completion of a Henselian local ring at any proper
ideal (no finiteness of `I`) is Henselian local: `henselianLocalRing_adicCompletion` below. -/

section MP13
open Polynomial IsLocalRing

/-- **Uniqueness of Hensel lifts** in a local ring: two roots of `f` congruent mod `𝔪` to a
point `z` with `f'(z)` a unit coincide. -/
theorem hensel_root_unique {A : Type*} [CommRing A] [IsLocalRing A] (f : A[X]) {x y z : A}
    (hx : f.IsRoot x) (hy : f.IsRoot y) (hxz : x - z ∈ maximalIdeal A)
    (hyz : y - z ∈ maximalIdeal A) (hu : IsUnit (f.derivative.eval z)) : x = y := by
  have hxu : IsUnit (f.derivative.eval x) := by
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x z f.derivative
    by_contra hn
    have h1 : f.derivative.eval x ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hn
    have h2 : f.derivative.eval z = f.derivative.eval x - (x - z) * c := by rw [← hc]; ring
    exact (mem_maximalIdeal _).mp (h2 ▸ Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ hxz)) hu
  have hd : y - x ∈ maximalIdeal A := by
    have := Ideal.sub_mem _ hyz hxz
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨k, hk⟩ := Polynomial.binom_expansion f x (y - x)
  rw [add_sub_cancel, hy.eq_zero, hx.eq_zero] at hk
  have hu2 : IsUnit (f.derivative.eval x + k * (y - x)) := by
    by_contra hn
    have h1 : f.derivative.eval x + k * (y - x) ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hn
    have := Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ k hd)
    rw [add_sub_cancel_right] at this
    exact (mem_maximalIdeal _).mp this hxu
  have h0 : (y - x) * (f.derivative.eval x + k * (y - x)) = 0 := by
    linear_combination -hk
  have := (hu2.mul_left_eq_zero).mp h0
  exact (sub_eq_zero.mp this).symm

section AdicHensel

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The level-`n` coordinate of the adic completion, as a ring hom. -/
def adicProj (n : ℕ) : AdicCompletion I R →+* R ⧸ (I ^ n • ⊤ : Ideal R) where
  toFun x := x.val n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem adicProj_transition {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I R) :
    AdicCompletion.transitionMapₐ I hmn (adicProj I n x) = adicProj I m x := x.property hmn

theorem isUnit_of_isUnit_adicProj {n : ℕ} (hn : 1 ≤ n) {x : AdicCompletion I R}
    (hx : IsUnit (adicProj I n x)) : IsUnit x := by
  have h1 : IsUnit (adicProj I 1 x) := by
    rw [← adicProj_transition I hn]; exact hx.map _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  apply AdicCompletionEngines.isUnit_of_isUnit_evalOneₐ
  rw [AdicCompletionEngines.evalOneₐ_eq_mk I x r hr.symm]
  have hle : (I ^ 1 • ⊤ : Ideal R) ≤ I := by simp
  have : Ideal.Quotient.factor hle (adicProj I 1 x) = Ideal.Quotient.mk I r := by
    change Ideal.Quotient.factor hle (x.val 1) = _
    rw [← hr]; rfl
  rw [← this]; exact h1.map _

theorem pow_smul_top_ne_top (hI : I ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) : (I ^ n • ⊤ : Ideal R) ≠ ⊤ := by
  intro h
  apply hI
  rw [eq_top_iff, ← h]
  simp only [smul_eq_mul, Ideal.mul_top]
  exact Ideal.pow_le_self (by omega)

/-- **The `I`-adic completion of a Henselian local ring at a proper ideal is Henselian local.**
No finiteness of `I`: each level `R ⧸ Iⁿ` is Henselian local (a quotient), the Hensel roots at
the levels are unique (`hensel_root_unique`), hence compatible, and assemble to a root in `R̂`. -/
theorem henselianLocalRing_adicCompletion [HenselianLocalRing R] (hI : I ≠ ⊤) :
    HenselianLocalRing (AdicCompletion I R) := by
  let T := fun n : ℕ => R ⧸ (I ^ n • ⊤ : Ideal R)
  have hT : ∀ n, 1 ≤ n → HenselianLocalRing (T n) := fun n hn =>
    henselianLocalRing_quotient _ (pow_smul_top_ne_top I hI hn)
  have hT0 : Subsingleton (T 0) := by
    refine Ideal.Quotient.subsingleton_iff.mpr ?_
    simp
  have : IsLocalRing (R ⧸ I) := (henselianLocalRing_quotient I hI).toIsLocalRing
  have : IsLocalRing (AdicCompletion I R) := AdicCompletionEngines.isLocalRing I
  refine ⟨fun g hg b₀ hmem hunit => ?_⟩
  have hnu : ∀ n (hn : 1 ≤ n), ∀ x : AdicCompletion I R, x ∈ maximalIdeal _ →
      adicProj I n x ∈ @maximalIdeal (T n) _ (hT n hn).toIsLocalRing := by
    intro n hn x hx
    let _ := (hT n hn).toIsLocalRing
    exact (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal _).mp hx
      (isUnit_of_isUnit_adicProj I hn h)
  have key : ∀ n, ∃ a : T n, (g.map (adicProj I n)).IsRoot a ∧
      ∀ hn : 1 ≤ n, a - adicProj I n b₀ ∈ @maximalIdeal (T n) _ (hT n hn).toIsLocalRing := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, Subsingleton.elim _ _, fun h => absurd h (by omega)⟩
    let _ := hT n hn
    obtain ⟨a, ha, hclose⟩ := HenselianLocalRing.is_henselian (g.map (adicProj I n))
      (hg.map _) (adicProj I n b₀)
      (by rw [Polynomial.eval_map_apply]; exact hnu n hn _ hmem)
      (by rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact hunit.map _)
    exact ⟨a, ha, fun _ => hclose⟩
  choose a ha_root ha_close using key
  have compat : ∀ {m n : ℕ} (hmn : m ≤ n),
      AdicCompletion.transitionMapₐ I hmn (a n) = a m := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Subsingleton.elim _ _
    let _ := hT m hm
    let _ := hT n (hm.trans_le hmn)
    set t := (AdicCompletion.transitionMapₐ I hmn).toRingHom
    have ht : Function.Surjective t := by
      intro y
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ r, AdicCompletion.transitionMap_ideal_mk I hmn r⟩
    have hcomp : t.comp (adicProj I n) = adicProj I m :=
      RingHom.ext fun x => adicProj_transition I hmn x
    change t (a n) = a m
    refine (hensel_root_unique (g.map (adicProj I m)) (z := adicProj I m b₀) (ha_root m)
      ?_ (ha_close m hm) ?_ ?_).symm
    · rw [← hcomp, ← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map_apply,
        (ha_root n).eq_zero, map_zero]
    · have : t (a n) - adicProj I m b₀ = t (a n - adicProj I n b₀) := by
        rw [map_sub, ← hcomp]; rfl
      rw [this, ← IsLocalRing.map_maximalIdeal_of_surjective t ht]
      exact Ideal.mem_map_of_mem t (ha_close n (hm.trans_le hmn))
    · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]; exact hunit.map _
  let â : AdicCompletion I R := ⟨a, fun hmn => compat hmn⟩
  have hproj : ∀ n, adicProj I n â = a n := fun _ => rfl
  refine ⟨â, ?_, ?_⟩
  · refine AdicCompletion.ext fun n => ?_
    change adicProj I n (g.eval â) = adicProj I n 0
    rw [map_zero, ← Polynomial.eval_map_apply, hproj]
    exact ha_root n
  · rw [mem_maximalIdeal]
    intro hu
    let _ := hT 1 le_rfl
    have := hu.map (adicProj I 1)
    rw [map_sub, hproj] at this
    exact (mem_maximalIdeal _).mp (ha_close 1 le_rfl) this

end AdicHensel

/-- **`MP_13` (adic completion) is TRUE for `P_150` (Henselian local ring).**  DaRT-unrecorded.  See `henselianLocalRing_adicCompletion`. -/
@[dart_metaproperty]
theorem MP_13_P_150 : MP_13 P_150 := by
  intro R _ I _ hI hP
  have := hP.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_150.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hhens⟩ := hP
  exact ⟨inferInstance, henselianLocalRing_adicCompletion I hI⟩

end MP13

end DartLean
