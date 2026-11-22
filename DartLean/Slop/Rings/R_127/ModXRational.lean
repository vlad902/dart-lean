module

public import DartLean.Slop.Rings.R_127.MapToA
public import Mathlib.RingTheory.Henselian

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` reduced modulo `x` lands in `k[y]_(y) ⊂ k⟦y⟧`

`ψ : R → k⟦x⟧⟦y⟧ → k⟦y⟧` (`W ↦ y + w`, then `x ↦ 0`) sends every element of `R` to a power
series `f` with `q·f = p` for polynomials `p, q`, `q(0) ≠ 0` (`R_127.rational_ψ`): the
generators of `T = k[x, y, z₁, …]` go to `0, y, y², 0, …` (`a₀ = 0`), elements of `T ∖ 𝔪` go to
polynomials with nonzero constant term, and `W ↦ y`.  Since `1 + y` is not a square in `k(y)`,
any local ring `B` with such a map `ψ`, `ψ(b) = y` and `2 ∈ Bˣ` is not Henselian
(`R_127.not_henselianLocalRing`): the monic `T² − (1 + b)` has the simple root `1` modulo
`𝔪_B`. -/

namespace R_127

open Polynomial

variable {k : Type u} [Field k]

/-- `f ∈ k⟦y⟧` is a quotient `p/q` of polynomials with `q(0) ≠ 0`. -/
def IsRat (f : PowerSeries k) : Prop :=
  ∃ p q : k[X], q.coeff 0 ≠ 0 ∧ (q : PowerSeries k) * f = p

theorem isRat_coe (p : k[X]) : IsRat (p : PowerSeries k) :=
  ⟨p, 1, by simp, by simp⟩

theorem IsRat.add {f g : PowerSeries k} (hf : IsRat f) (hg : IsRat g) : IsRat (f + g) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨p', q', hq', h'⟩ := hg
  refine ⟨p * q' + q * p', q * q', ?_, ?_⟩
  · rw [mul_coeff_zero]; exact mul_ne_zero hq hq'
  · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h']
    ring

theorem IsRat.mul {f g : PowerSeries k} (hf : IsRat f) (hg : IsRat g) : IsRat (f * g) := by
  obtain ⟨p, q, hq, h⟩ := hf
  obtain ⟨p', q', hq', h'⟩ := hg
  refine ⟨p * p', q * q', ?_, ?_⟩
  · rw [mul_coeff_zero]; exact mul_ne_zero hq hq'
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h, ← h']
    ring

theorem IsRat.neg {f : PowerSeries k} (hf : IsRat f) : IsRat (-f) := by
  obtain ⟨p, q, hq, h⟩ := hf
  exact ⟨-p, q, hq, by rw [Polynomial.coe_neg, ← h, mul_neg]⟩

/-- The subring of rational power series. -/
def ratSubring (k : Type u) [Field k] : Subring (PowerSeries k) where
  carrier := {f | IsRat f}
  zero_mem' := by simpa using isRat_coe (0 : k[X])
  one_mem' := by simpa using isRat_coe (1 : k[X])
  add_mem' := IsRat.add
  mul_mem' := IsRat.mul
  neg_mem' := IsRat.neg

/-- `1 + y` is not the square of a rational power series. -/
theorem IsRat.sq_ne {f : PowerSeries k} (hf : IsRat f) : f ^ 2 ≠ 1 + PowerSeries.X := by
  intro h
  obtain ⟨p, q, hq, hpq⟩ := hf
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hpoly : p ^ 2 = q ^ 2 * (X + C 1) := by
    apply Polynomial.coe_injective (R := k)
    rw [Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add,
      Polynomial.coe_C, Polynomial.coe_X, ← hpq, mul_pow, h, map_one, add_comm]
  have h1X : (X + C 1 : k[X]) ≠ 0 := X_add_C_ne_zero 1
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hpoly
    exact mul_ne_zero (pow_ne_zero 2 hq0) h1X hpoly.symm
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hq0) h1X, natDegree_pow,
    natDegree_X_add_C] at hdeg
  omega

/-- **A local ring mapping into the rational power series, with `y ↦ y` and `2` a unit, is not
Henselian.** -/
theorem not_henselianLocalRing {B : Type*} [CommRing B] [IsLocalRing B]
    (ψ : B →+* PowerSeries k) (hψ : ∀ b, IsRat (ψ b)) (yB : B) (hy : ψ yB = PowerSeries.X)
    (h2 : IsUnit (2 : B)) : ¬ HenselianLocalRing B := by
  intro H
  let f : B[X] := X ^ 2 - C (1 + yB)
  have hf : f.Monic := monic_X_pow_sub_C _ two_ne_zero
  have h₁ : f.eval 1 ∈ IsLocalRing.maximalIdeal B := by
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, one_pow, sub_add_cancel_left]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map ψ
    rw [map_neg, hy, IsUnit.neg_iff, PowerSeries.isUnit_iff_constantCoeff] at this
    simp at this
  have h₂ : IsUnit (f.derivative.eval 1) := by
    simpa [f, one_add_one_eq_two] using h2
  obtain ⟨t, ht, -⟩ := H.is_henselian f hf 1 h₁ h₂
  have ht' : t ^ 2 = 1 + yB := by
    have := ht.eq_zero
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  exact (hψ t).sq_ne (by rw [← map_pow, ht', map_add, map_one, hy])

end R_127

namespace R_127

open Polynomial R_127.N

variable (prm : R_127.Param.{u})

theorem modX_T (t : R_127T prm) :
    ∃ p : (R_127k prm)[X], R_127.N.modX _ (t : R_127.Core.A (R_127k prm)) = p := by
  obtain ⟨a, ha⟩ := t
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, by simp [R_127.N.modX_xA]⟩
    · exact ⟨X, by simp [R_127.Core.yA]⟩
    · cases i with
      | zero =>
        refine ⟨X ^ 2, ?_⟩
        have hw : R_127.N.modX _ (R_127.Core.wA prm.w) = 0 := by
          simp [R_127.Core.wA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, prm.constantCoeff_eq]
        simp [R_127.Core.zs, R_127.Core.zA, hw, R_127.Core.yA]
      | succ i => exact ⟨0, by simp [R_127.Core.zs, R_127.N.modX_xA]⟩
  | algebraMap c => exact ⟨C c, by simp [R_127.Core.algebraMap_A]⟩
  | add a b _ _ iha ihb =>
    obtain ⟨p, hp⟩ := iha
    obtain ⟨q, hq⟩ := ihb
    exact ⟨p + q, by simp only [map_add, hp, hq, Polynomial.coe_add]⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨p, hp⟩ := iha
    obtain ⟨q, hq⟩ := ihb
    exact ⟨p * q, by simp only [map_mul, hp, hq, Polynomial.coe_mul]⟩

theorem isRat_toA (s : S_127 prm) : IsRat (R_127.N.modX _ (toA prm s)) := by
  obtain ⟨⟨t, u⟩, rfl⟩ := IsLocalization.mk'_surjective (I_127 prm).primeCompl s
  obtain ⟨p, hp⟩ := modX_T prm t
  obtain ⟨q, hq⟩ := modX_T prm (u : R_127T prm)
  refine ⟨p, q, ?_, ?_⟩
  · have hu : (u : R_127T prm) ∉ R_127.Core.I prm.w := u.property
    rw [← R_127.Core.ker_augT prm.w prm.constantCoeff_eq, RingHom.mem_ker] at hu
    have := congrArg PowerSeries.constantCoeff hq
    rw [Polynomial.constantCoeff_coe] at this
    rw [← this]
    have hc : ∀ a : R_127.Core.A (R_127k prm), PowerSeries.constantCoeff (R_127.N.modX _ a) =
        PowerSeries.constantCoeff (PowerSeries.constantCoeff a) := fun a => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hc]
    simpa [R_127.Core.augT, R_127.Core.aug] using hu
  · have h := congrArg (fun s => R_127.N.modX _ (toA prm s))
      (IsLocalization.mk'_spec (S_127 prm) t u)
    simp only [map_mul, toA_algebraMap] at h
    rw [← hq, ← hp, ← h, mul_comm]

/-- `ψ : R → k⟦y⟧`, `W ↦ y`, `x ↦ 0`. -/
noncomputable def ψ : R_127 prm →+* PowerSeries (R_127k prm) :=
  (R_127.N.modX _).comp (R_127.toAR prm)

theorem isRat_ψ (r : R_127 prm) : IsRat (ψ prm r) := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hS : ∀ s, IsRat ((R_127.N.modX _).comp (toA prm) s) := isRat_toA prm
  have hW : IsRat (R_127.N.modX _ (R_127.Core.yA (R_127k prm) + R_127.Core.wA prm.w)) := by
    have hw : R_127.N.modX _ (R_127.Core.wA prm.w) = 0 := by
      simp [R_127.Core.wA, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, prm.constantCoeff_eq]
    rw [map_add, hw, add_zero]
    simpa [R_127.Core.yA] using isRat_coe (X : (R_127k prm)[X])
  have he : ψ prm (Ideal.Quotient.mk _ g) =
      g.eval₂ ((R_127.N.modX _).comp (toA prm))
        (R_127.N.modX _ (R_127.Core.yA (R_127k prm) + R_127.Core.wA prm.w)) := by
    change R_127.N.modX _ (g.eval₂ (toA prm) (R_127.Core.yA (R_127k prm) + R_127.Core.wA prm.w)) = _
    rw [Polynomial.hom_eval₂]
  rw [he]
  clear he
  induction g using Polynomial.induction_on with
  | C a => simpa using hS a
  | add p q hp hq => rw [eval₂_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, eval₂_mul_X]
    exact ih.mul hW

end R_127

end DartLean
