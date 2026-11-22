module

public import DartLean.Slop.Completion.AdicCompletion
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.Defs

@[expose] public section

universe u v

namespace DartLean

open TrivSqZeroExt

-- Force the canonical `ℤ`-algebra structure everywhere, so that the `Derivation ℤ _ _`
-- produced by one construction in this file is accepted by the next.
attribute [local instance 2000] Ring.toIntAlgebra

/-! # Stacks 07PE: extending a derivation to a localization and to an adic completion

Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE) (Lemma 15.49.1) states that a derivation
`D : R → R`

1. extends canonically to the `I`-adic completion `R^∧`, for any ideal `I ⊆ R`, and
2. extends uniquely to any localization `S⁻¹R`.

Neither half is in Mathlib.  Both are proved here, in the forms the proof of Stacks
[07PR](https://stacks.math.columbia.edu/tag/07PR) consumes: `derivLocalization` and
`derivAdicCompletion`, each with a lemma computing it on the image of `R`.

The localization half is proved by the dual-number trick: a derivation `D : R → R` together with
a ring map `R → S` is the same thing as a ring map `R → S[ε] = TrivSqZeroExt S S`, `r ↦ (r, D r)`,
and `S[ε]` inverts the image of the multiplicative set because a dual number with unit first
component is a unit.  The universal property of the localization then produces `S → S[ε]`, whose
second component is the extended derivation (its first component is the identity, by uniqueness).

The completion half is the levelwise construction: `D (Iⁿ⁺¹) ⊆ Iⁿ` by the Leibniz rule, so `D`
induces additive maps `R ⧸ Iⁿ⁺¹ → R ⧸ Iⁿ` compatible with the transition maps, and hence a
*shifted* map on the inverse limit, `(D^∧ x)ₙ = D (x_{n+1})`.

A third, purely bookkeeping, ingredient is `derivCongr`: transport of a derivation along a ring
isomorphism.
-/

/-! ## Transport along a ring isomorphism -/

/-- **Transport of a derivation along a ring isomorphism.** -/
noncomputable def derivCongr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) : Derivation ℤ S S :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      (((e : R →+* S).toAddMonoidHom.comp (D.toLinearMap.toAddMonoidHom)).comp
        (e.symm : S →+* R).toAddMonoidHom))
    (fun a b ↦ by
      change e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
      rw [map_mul, D.leibniz]
      simp [smul_eq_mul])

@[simp]
theorem derivCongr_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) (s : S) :
    derivCongr e D s = e (D (e.symm s)) := rfl

theorem derivCongr_apply_apply {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (D : Derivation ℤ R R) (r : R) :
    derivCongr e D (e r) = e (D r) := by simp

/-! ## 07PE(2): extension to a localization -/

section Localization

variable {R : Type u} [CommRing R] (D : Derivation ℤ R R) (W : Submonoid R)
  (S : Type u) [CommRing S] [Algebra R S] [IsLocalization W S]

/-- A dual number with unit first component is a unit. -/
theorem isUnit_dualNumber {a b : S} (ha : IsUnit a) :
    IsUnit (inl a + inr b : TrivSqZeroExt S S) := by
  obtain ⟨u, rfl⟩ := ha
  refine IsUnit.of_mul_eq_one
    ((inl (↑u⁻¹ : S) + inr (-(b * ↑u⁻¹ * ↑u⁻¹)) : TrivSqZeroExt S S)) ?_
  have h : (u : S) * (↑u⁻¹ : S) = 1 := by simp
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [TrivSqZeroExt.fst_mul, h]
  · simp only [TrivSqZeroExt.snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
      zero_add, add_zero, smul_eq_mul, op_smul_eq_mul, snd_one]
    have h2 : (u : S) * (-(b * ↑u⁻¹ * ↑u⁻¹)) = -(b * ((u : S) * ↑u⁻¹) * ↑u⁻¹) := by ring
    rw [h2, h]
    ring

/-- The ring map `R →+* S[ε]` attached to a derivation `D : R → R`, namely `r ↦ (r, D r)`. -/
def dualHom : R →+* TrivSqZeroExt S S where
  toFun r := inl (algebraMap R S r) + inr (algebraMap R S (D r))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp)
    (by simp only [TrivSqZeroExt.snd_add, snd_inl, snd_inr, zero_add, map_add])
  map_mul' a b := by
    refine TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul]) ?_
    simp only [TrivSqZeroExt.snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
      zero_add, add_zero, smul_eq_mul, op_smul_eq_mul]
    rw [D.leibniz]
    simp [smul_eq_mul, mul_comm]

/-- The lift of `dualHom` through the localization, `S →+* S[ε]`. -/
noncomputable def dualLift : S →+* TrivSqZeroExt S S :=
  IsLocalization.lift (M := W) (g := dualHom D S)
    (fun w ↦ isUnit_dualNumber S (IsLocalization.map_units S w))

@[simp]
theorem dualLift_algebraMap (r : R) :
    dualLift D W S (algebraMap R S r) = dualHom D S r :=
  IsLocalization.lift_eq _ r

/-- The first component of `dualLift` is the identity: both are ring maps `S → S` restricting to
`algebraMap R S` on `R`. -/
theorem fst_dualLift (s : S) : (dualLift D W S s).fst = s := by
  have h : (TrivSqZeroExt.fstHom S S S).toRingHom.comp (dualLift D W S) = RingHom.id S := by
    refine IsLocalization.ringHom_ext W ?_
    ext r
    simp [dualLift, dualHom]
  exact congrFun (congrArg (fun f : S →+* S ↦ (f : S → S)) h) s

/-- **Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE)(2)**: a derivation `D : R → R`
extends to any localization `S = W⁻¹R` of `R`. -/
@[stacks 07PE "part (2)"]
noncomputable def derivLocalization : Derivation ℤ S S :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := fun s ↦ (dualLift D W S s).snd
        map_zero' := by simp
        map_add' := fun x y ↦ by simp })
    (fun a b ↦ by
      change (dualLift D W S (a * b)).snd = a • (dualLift D W S b).snd + b • (dualLift D W S a).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, fst_dualLift, fst_dualLift]
      simp [smul_eq_mul, mul_comm])

@[simp]
theorem derivLocalization_apply (s : S) :
    derivLocalization D W S s = (dualLift D W S s).snd := rfl

@[simp]
theorem derivLocalization_algebraMap (r : R) :
    derivLocalization D W S (algebraMap R S r) = algebraMap R S (D r) := by
  simp only [derivLocalization_apply, dualLift_algebraMap, dualHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add, snd_inl, snd_inr, zero_add]

end Localization

/-! ## 07PE(1): extension to an adic completion -/

section AdicCompletionDeriv

variable {R : Type u} [CommRing R] (D : Derivation ℤ R R) (I : Ideal R)

/-- **The Leibniz estimate `D (Iⁿ⁺¹) ⊆ Iⁿ`.** -/
theorem derivation_pow_succ_mem (n : ℕ) {x : R} (hx : x ∈ (I ^ (n + 1) : Ideal R)) :
    D x ∈ (I ^ n : Ideal R) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on (C := fun z ↦ D z ∈ (I ^ (m + 1) : Ideal R)) hx
        (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
      · rw [D.leibniz]
        simp only [smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have h1 : b * D a ∈ (I : Ideal R) * I ^ m := Ideal.mul_mem_mul hb (ih ha)
        rwa [← pow_succ'] at h1
      · simpa using Submodule.add_mem _ hu hv

/-- Level `n` of the shifted map induced by `D` on the adic tower: `R ⧸ Iⁿ⁺¹ → R ⧸ Iⁿ`. -/
noncomputable def derivLevel (n : ℕ) :
    (R ⧸ ((I ^ (n + 1)) • (⊤ : Ideal R))) →+ (R ⧸ ((I ^ n) • (⊤ : Ideal R))) where
  toFun x := Quotient.liftOn' x (fun a ↦ Ideal.Quotient.mk _ (D a)) (fun a b hab ↦ by
    have h : a - b ∈ ((I ^ (n + 1)) • (⊤ : Ideal R)) :=
      (Submodule.quotientRel_def _).mp hab
    rw [pow_smul_top_eq_pow] at h
    rw [Ideal.Quotient.eq, pow_smul_top_eq_pow, ← map_sub]
    exact derivation_pow_succ_mem D I n h)
  map_zero' := by
    change Ideal.Quotient.mk _ (D 0) = 0
    simp
  map_add' x y := by
    refine Quotient.inductionOn₂' x y (fun a b ↦ ?_)
    change Ideal.Quotient.mk _ (D (a + b)) = _
    rw [map_add]
    rfl

@[simp]
theorem derivLevel_mk (n : ℕ) (a : R) :
    derivLevel D I n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (D a) := rfl

theorem transitionMap_derivLevel {m n : ℕ} (h : m ≤ n)
    (x : R ⧸ ((I ^ (n + 1)) • (⊤ : Ideal R))) :
    AdicCompletion.transitionMap I R h (derivLevel D I n x) =
      derivLevel D I m (AdicCompletion.transitionMap I R (Nat.succ_le_succ h) x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The underlying function of the extension of `D` to the `I`-adic completion. -/
noncomputable def adicDerivApply (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨fun n ↦ derivLevel D I n (x.val (n + 1)), fun {m n} h ↦ by
    rw [transitionMap_derivLevel D I h, x.property (Nat.succ_le_succ h)]⟩

@[simp]
theorem adicDerivApply_val (x : AdicCompletion I R) (n : ℕ) :
    (adicDerivApply D I x).val n = derivLevel D I n (x.val (n + 1)) := rfl

/-- **Stacks [07PE](https://stacks.math.columbia.edu/tag/07PE)(1)**: a derivation `D : R → R`
extends to the `I`-adic completion of `R`, by `(D^∧ x)ₙ = D (x_{n+1})`. -/
@[stacks 07PE "part (1)"]
noncomputable def derivAdicCompletion :
    Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := adicDerivApply D I
        map_zero' := AdicCompletion.ext fun n ↦ by simp
        map_add' := fun x y ↦ AdicCompletion.ext fun n ↦ by
          simp [AdicCompletion.val_add_apply] })
    (fun x y ↦ by
      change adicDerivApply D I (x * y) = x • adicDerivApply D I y + y • adicDerivApply D I x
      refine AdicCompletion.ext fun n ↦ ?_
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.val (n + 1))
      have hxa : x.val n = Ideal.Quotient.mk _ a := by
        rw [← x.property (Nat.le_succ n), ← ha]; rfl
      have hyb : y.val n = Ideal.Quotient.mk _ b := by
        rw [← y.property (Nat.le_succ n), ← hb]; rfl
      have hlhs : (adicDerivApply D I (x * y)).val n = Ideal.Quotient.mk _ (D (a * b)) := by
        rw [adicDerivApply_val, AdicCompletion.val_mul, ← ha, ← hb]
        rfl
      rw [hlhs, D.leibniz]
      simp only [smul_eq_mul]
      rw [AdicCompletion.val_add_apply]
      change _ = (x * adicDerivApply D I y).val n + (y * adicDerivApply D I x).val n
      rw [AdicCompletion.val_mul, AdicCompletion.val_mul, adicDerivApply_val, adicDerivApply_val,
        hxa, hyb, ← ha, ← hb, derivLevel_mk, derivLevel_mk]
      rfl)

@[simp]
theorem derivAdicCompletion_apply_val (x : AdicCompletion I R) (n : ℕ) :
    (derivAdicCompletion D I x).val n = derivLevel D I n (x.val (n + 1)) := rfl

@[simp]
theorem derivAdicCompletion_of (r : R) :
    derivAdicCompletion D I (AdicCompletion.of I R r) = AdicCompletion.of I R (D r) :=
  AdicCompletion.ext fun _ ↦ rfl

theorem derivAdicCompletion_algebraMap (r : R) :
    derivAdicCompletion D I (algebraMap R (AdicCompletion I R) r) =
      algebraMap R (AdicCompletion I R) (D r) := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    derivAdicCompletion_of]
  simp

end AdicCompletionDeriv

end DartLean
