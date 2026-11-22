module

public import DartLean.Slop.Rings.R_63.Properties
public import DartLean.Slop.RingTheorems.T_154
public import DartLean.Slop.RingTheorems.T_155
public import DartLean.Slop.RingTheorems.T_212
public import DartLean.Slop.RingTheorems.T_590
public import DartLean.Slop.Socle.SocleZeroCells
public import Mathlib.RingTheory.Localization.Away.Basic
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Idealization.TrivialExtensionOverInt

@[expose] public section

namespace DartLean

namespace LocR63

open _root_.TrivSqZeroExt

/-! # `R_63 = ℤ ⋉ ℤ(2^∞)` localized at `s = (2, 0)` is `ℤ[1/2]`

`R_63` is subdirectly irreducible with minimum nonzero ideal `0 ⋉ ⟨e 1⟩` (`R_63/Socle.lean`),
so it has simple, essential, nonzero socle, is finitely cogenerated and subdirectly irreducible
(`P_98`, `P_100`, `P_101`, `P_103`, `P_178`).  Every element of `ℤ(2^∞)` is killed by a power of
`2`, so inverting `s = (2, 0)` kills `0 ⋉ ℤ(2^∞)` and `R_63[1/s] ≅ ℤ[1/2]`: a domain that is not
a field (`3` is a nonzero nonunit), hence has zero socle and is not subdirectly irreducible. -/

/-- `ℤ[1/2]`. -/
abbrev Z2 : Type := Localization.Away (2 : ℤ)

/-- `R_63 → ℤ[1/2]`, `(a, m) ↦ a`. -/
noncomputable def toZ2 : R_63T.{0} →+* Z2 :=
  (algebraMap ℤ Z2).comp (TrivInt.fstR Pru2.PruferTwo.{0})

instance : IsDomain Z2 :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)

noncomputable instance : Algebra R_63T.{0} Z2 := toZ2.toAlgebra

/-- The element `s = (2, 0)`. -/
def s : R_63T.{0} := inl 2

theorem algebraMap_eq (x : R_63T.{0}) : algebraMap R_63T.{0} Z2 x = algebraMap ℤ Z2 x.fst := rfl

theorem isLocalization : IsLocalization.Away s Z2 where
  map_units := by
    rintro ⟨_, n, rfl⟩
    change IsUnit (algebraMap R_63T.{0} Z2 (s ^ n))
    rw [map_pow]
    refine IsUnit.pow _ ?_
    rw [algebraMap_eq, s, fst_inl]
    exact IsLocalization.Away.algebraMap_isUnit 2
  surj z := by
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (2 : ℤ)) z
    refine ⟨(inl a, ⟨s ^ n, n, rfl⟩), ?_⟩
    change _ * algebraMap R_63T.{0} Z2 (s ^ n) = algebraMap R_63T.{0} Z2 (inl a)
    rw [algebraMap_eq, algebraMap_eq, fst_inl, s, inl_pow, fst_inl]
    exact IsLocalization.mk'_spec Z2 a _
  exists_of_eq {x y} h := by
    rw [algebraMap_eq, algebraMap_eq] at h
    have hinj : Function.Injective (algebraMap ℤ Z2) :=
      IsLocalization.injective Z2 (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
    have hfst : x.fst = y.fst := hinj h
    obtain ⟨k, hk⟩ := Pru2.PruferTwo.exists_order_exponent (x - y).snd
    refine ⟨⟨s ^ k, k, rfl⟩, ?_⟩
    have hxy : x - y = inr (x - y).snd :=
      TrivSqZeroExt.ext (by rw [fst_sub, hfst, sub_self, fst_inr]) (by rw [snd_inr])
    have : (s ^ k : R_63T.{0}) * (x - y) = 0 := by
      rw [hxy, s, inl_pow, R_63T.inl_mul_inr', (hk _).mpr dvd_rfl, inr_zero]
    change s ^ k * x = s ^ k * y
    rw [← sub_eq_zero, ← mul_sub, this]

theorem localizationOf : LocalizationOf Z2 R_63T.{0} :=
  have := isLocalization
  ⟨Submonoid.powers s, ⟨(IsLocalization.algEquiv (Submonoid.powers s) Z2
    (Localization (Submonoid.powers s))).toRingEquiv⟩⟩

theorem three_ne_zero : (3 : Z2) ≠ 0 := by
  rw [show (3 : Z2) = algebraMap ℤ Z2 3 by simp, Ne,
    IsLocalization.to_map_eq_zero_iff Z2 (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)]
  norm_num

theorem not_isUnit_three : ¬ IsUnit (3 : Z2) := by
  intro h
  have h2 : IsUnit ((Int.castRingHom (ZMod 3)) 2) := by decide
  have := h.map (IsLocalization.Away.lift (2 : ℤ) (S := Z2) h2)
  rw [show (3 : Z2) = algebraMap ℤ Z2 3 by simp, IsLocalization.Away.lift_eq] at this
  exact absurd this (by decide)

theorem socle_eq_bot : Ring.socle Z2 = ⊥ :=
  socle_eq_bot_of_not_mul_eq_one three_ne_zero fun r hr =>
    not_isUnit_three (⟨⟨3, r, by rw [mul_comm]; exact hr, hr⟩, rfl⟩)

theorem not_isField : ¬ IsField Z2 := fun h => by
  let := h.toField
  exact not_isUnit_three (isUnit_iff_ne_zero.mpr three_ne_zero)

/-! ### `R_63` side -/

theorem P_103_R_63T : P_103.left R_63T.{0} := T_212.mpr ⟨P_101_left_R_63, T_155 P_98_left_R_63⟩

/-! ### `ℤ[1/2]` side -/

theorem not_P_100_Z2 : ¬ P_100.left Z2 := not_P_100_of_socle_eq_bot socle_eq_bot
theorem not_P_101_Z2 : ¬ P_101.left Z2 := not_P_101_of_socle_eq_bot socle_eq_bot
theorem not_P_103_Z2 : ¬ P_103.left Z2 := fun h => not_P_101_Z2 (T_212.mp h).1
theorem not_P_178_Z2 : ¬ P_178 Z2 := fun h =>
  not_isField (T_590 ⟨inferInstanceAs (IsMulCommutative Z2), h, inferInstanceAs (IsDomain Z2)⟩)

end LocR63

end DartLean
