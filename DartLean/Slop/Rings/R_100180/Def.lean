module

public import DartLean.Slop.RingProperties.P_176.SemiNoetherian
public import DartLean.Slop.Rings.R_198.Def
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace DartLean

namespace R_100180

open Polynomial IsLocalRing

/-! # A semiprimitive ring with a non-semi-Noetherian localization

`D := ℚ[ℚ≥0]` (the additive monoid algebra, a domain) has the augmentation ideal
`𝔭 = ker (Xᑫ ↦ [q = 0])`, a nonzero prime with `𝔭 = 𝔭²` (`Xᑫ = X^{q/2} · X^{q/2}`).
`R := D[Y]` has `J(R) = 0` (`jacobson_polynomial_eq_bot`), hence is semi-Noetherian
(`P_176_of_jacobson_eq_bot`), while its localization `T := R_P` at the prime `P = 𝔭[Y]` is local
with nonzero idempotent maximal ideal `P T` — and a local ring with `𝔪 = 𝔪² ≠ 0` is not
semi-Noetherian (`not_P_176_of_maximalIdeal_le_sq`): a maximal proper submodule `M ⊊ 𝔪` would
contain `𝔪 · 𝔪 = 𝔪`. -/

/-- **A local ring with nonzero idempotent maximal ideal is not semi-Noetherian.**  If `M` is a
maximal proper submodule of `𝔪`, then `a y ∈ M` for all `a, y ∈ 𝔪` (otherwise
`M + (a y) = 𝔪` writes `y = m + t a y`, and `1 - t a` is a unit, so `y ∈ M`); hence
`𝔪 ⊆ 𝔪² ⊆ M`. -/
theorem not_P_176_of_maximalIdeal_le_sq {T : Type*} [CommRing T] [IsLocalRing T]
    (h0 : maximalIdeal T ≠ ⊥) (h : maximalIdeal T ≤ maximalIdeal T ^ 2) :
    ¬ P_176.left T := by
  intro hP
  obtain ⟨M, hMN, hMne, hmax⟩ := hP (maximalIdeal T) h0
  have key : ∀ a ∈ maximalIdeal T, ∀ y ∈ maximalIdeal T, a * y ∈ M := by
    intro a ha y hy
    by_contra hay
    have hle : M ≤ M ⊔ Ideal.span {a * y} := le_sup_left
    have hle' : M ⊔ Ideal.span {a * y} ≤ maximalIdeal T :=
      sup_le hMN ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mul_mem_left _ _ hy))
    rcases hmax _ hle hle' with h1 | h1
    · exact hay (h1 ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · have hy' : y ∈ M ⊔ Ideal.span {a * y} := h1 ▸ hy
      obtain ⟨m, hm, z, hz, hyz⟩ := Submodule.mem_sup.1 hy'
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      have hu : IsUnit (1 - t * a) := by
        by_contra hu
        have h1 : 1 - t * a ∈ maximalIdeal T := (mem_maximalIdeal _).2 hu
        have h2 : t * a ∈ maximalIdeal T := Ideal.mul_mem_left _ _ ha
        exact (maximalIdeal.isMaximal T).ne_top
          ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem h1 h2))
      have hmy : (1 - t * a) * y = m := by linear_combination -hyz
      have hyM : y ∈ M := by
        obtain ⟨u, hu'⟩ := hu
        have : y = (↑u⁻¹ : T) * m := by
          rw [← hmy, ← hu', ← mul_assoc, Units.inv_mul, one_mul]
        rw [this]
        exact M.mul_mem_left _ hm
      exact hay (M.mul_mem_left _ hyM)
  apply hMne
  refine le_antisymm hMN fun x hx => ?_
  have hx2 := h hx
  rw [pow_two] at hx2
  exact Submodule.mul_induction_on hx2 (fun a ha y hy => key a ha y hy) (fun _ _ => M.add_mem)

/-- `ℚ[ℚ≥0]`. -/
abbrev D : Type := AddMonoidAlgebra ℚ ℚ≥0

/-- The character `Xᑫ ↦ [q = 0]`. -/
noncomputable def chi : Multiplicative ℚ≥0 →* ℚ where
  toFun q := if q.toAdd = 0 then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, add_eq_zero]
    by_cases ha : a.toAdd = 0 <;> by_cases hb : b.toAdd = 0 <;> simp [ha, hb]

/-- The augmentation `ℚ[ℚ≥0] → ℚ`. -/
noncomputable def aug : D →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ ℚ≥0 chi).toRingHom

theorem aug_single (q : ℚ≥0) (c : ℚ) :
    aug (AddMonoidAlgebra.single q c) = if q = 0 then c else 0 := by
  simp [aug, chi]

/-- The augmentation ideal. -/
noncomputable def p : Ideal D := RingHom.ker aug

instance : p.IsPrime := RingHom.ker_isPrime _

theorem single_mem_p {q : ℚ≥0} (hq : q ≠ 0) (c : ℚ) : AddMonoidAlgebra.single q c ∈ p := by
  rw [p, RingHom.mem_ker, aug_single, ite_eq_right_of_eq_false _ _ (eq_false hq)]

theorem sub_mem_sq (g : D) : g - AddMonoidAlgebra.single 0 (aug g) ∈ p ^ 2 := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, AddMonoidAlgebra.single_add, add_sub_add_comm]
    exact add_mem hx hy
  | single q c =>
    rw [aug_single]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq), AddMonoidAlgebra.single_zero, sub_zero, pow_two]
      have hq2 : q / 2 ≠ 0 := by simpa using hq
      have : AddMonoidAlgebra.single q c =
          AddMonoidAlgebra.single (q / 2) c * AddMonoidAlgebra.single (q / 2) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, add_halves, mul_one]
      rw [this]
      exact Ideal.mul_mem_mul (single_mem_p hq2 c) (single_mem_p hq2 1)

theorem p_le_sq : p ≤ p ^ 2 := fun g hg => by
  have := sub_mem_sq g
  rwa [show aug g = 0 from hg, AddMonoidAlgebra.single_zero, sub_zero] at this

/-- The prime `P = 𝔭[Y]` of `D[Y]`. -/
noncomputable def P : Ideal D[X] := p.map C

instance : P.IsPrime := Ideal.isPrime_map_C_of_isPrime

/-- The localization `T = D[Y]_P`. -/
abbrev T : Type := Localization.AtPrime P

theorem P_176_R : P_176.left D[X] := P_176_of_jacobson_eq_bot (jacobson_polynomial_eq_bot D)

theorem not_P_176_T : ¬ P_176.left T := by
  have hmax : P.map (algebraMap D[X] T) = maximalIdeal T :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P T
  refine not_P_176_of_maximalIdeal_le_sq (T := T) ?_ ?_
  · rw [← hmax]
    intro hbot
    have hmem :
        algebraMap D[X] T (C (AddMonoidAlgebra.single 1 1)) ∈ P.map (algebraMap D[X] T) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (single_mem_p one_ne_zero 1))
    rw [hbot, Ideal.mem_bot,
      IsLocalization.to_map_eq_zero_iff T P.primeCompl_le_nonZeroDivisors, C_eq_zero] at hmem
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp hmem)
  · rw [← hmax, ← Ideal.map_pow]
    refine Ideal.map_mono ?_
    rw [P, ← Ideal.map_pow]
    exact Ideal.map_mono p_le_sq

theorem localizationOf : LocalizationOf T D[X] := ⟨P.primeCompl, ⟨RingEquiv.refl _⟩⟩

end R_100180

end DartLean
