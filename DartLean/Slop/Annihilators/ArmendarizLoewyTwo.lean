module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Radicals.LocalRingBasic
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

/-!
# Armendariz rings with square-zero Jacobson radical

* `ArmLoewyTwo.coeff_mul_mem_of`: coefficient extraction — if every term `fᵢ gⱼ` (`i + j = m + k`,
  `i ≠ m`) of the `X^(m+k)`-coefficient of `f g` lies in an additive subgroup `I`, and so does
  that coefficient, then so does `f_m g_k`.
* `ArmLoewyTwo.P_155_of_ideal`: if a two-sided ideal `J` has `J·J = 0`, `1 ∉ J`, and every element
  outside `J` is a unit, then `R` is Armendariz (R. Mazurek and M. Ziembowski, *Right Gaussian rings
  and skew power series rings*, J. Algebra 330 (2011) 130–146, Proposition 1.8(a), whose proof
  this follows; no commutativity).
* `ArmLoewyTwo.P_155_of_isLocalRing`: a (possibly noncommutative) local ring with
  `J(R) * J(R) = ⊥` is Armendariz.
* `ArmLoewyTwo.P_155_of_comm`: a commutative ring with `J(R) * J(R) = ⊥` and `R ⧸ J(R)` von Neumann
  regular is Armendariz: every localization at a maximal ideal is local with square-zero maximal
  ideal, and Armendariz-ness is checked locally.
-/

universe u

namespace DartLean

namespace ArmLoewyTwo

open Polynomial

section Ring

variable {R : Type u} [Ring R]

/-- Coefficient extraction from a product of polynomials, relative to an additive subgroup. -/
theorem coeff_mul_mem_of {I : AddSubgroup R} {f g : R[X]} {m k : ℕ}
    (hfg : (f * g).coeff (m + k) ∈ I)
    (h : ∀ i j, i + j = m + k → i ≠ m → f.coeff i * g.coeff j ∈ I) :
    f.coeff m * g.coeff k ∈ I := by
  classical
  have hmem : (m, k) ∈ Finset.antidiagonal (m + k) := Finset.mem_antidiagonal.2 rfl
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hfg
  have hs : ∑ x ∈ (Finset.antidiagonal (m + k)).erase (m, k), f.coeff x.1 * g.coeff x.2 ∈ I :=
    I.sum_mem fun x hx => by
      obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
      rw [Finset.mem_antidiagonal] at hx
      refine h x.1 x.2 hx fun hm => hne ?_
      ext
      · exact hm
      · simp only; omega
  simpa using I.sub_mem hfg hs

/-- **Mazurek–Ziembowski, Proposition 1.8(a)**, in ideal form: if `J` is a two-sided ideal with
`J·J = 0`, `1 ∉ J`, and every element outside `J` a unit, then `R` is Armendariz.

If `f, g ∈ J[X]` every `aᵢbⱼ ∈ J² = 0`. If `f ∈ J[X]` and `g ∉ J[X]`, with `m` the least index of
a nonzero coefficient of `f` and `k` the least index of a coefficient of `g` outside `J`, the
`X^(m+k)`-coefficient of `fg = 0` is `a_m b_k` (the other terms vanish), and `b_k` is a unit, so
`a_m = 0`: hence `f = 0`. The case `f ∉ J[X]`, `g ∈ J[X]` is symmetric, and if neither lies in
`J[X]` the same extraction modulo `J` puts the product of two units in `J`. -/
theorem P_155_of_ideal (J : Ideal R) [J.IsTwoSided] (hJJ : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
    (hu : ∀ x, x ∉ J → IsUnit x) (h1 : (1 : R) ∉ J) : P_155 R := by
  classical
  intro f g hfg
  have hc : ∀ n, (f * g).coeff n = 0 := fun n => by rw [hfg, coeff_zero]
  by_cases hf : ∀ i, f.coeff i ∈ J
  · by_cases hg : ∀ j, g.coeff j ∈ J
    · exact fun i j => hJJ _ (hf i) _ (hg j)
    · push Not at hg
      suffices hf0 : ∀ i, f.coeff i = 0 by intro i j; rw [hf0, zero_mul]
      by_contra hne
      push Not at hne
      have hm : f.coeff (Nat.find hne) ≠ 0 := Nat.find_spec hne
      have hk : g.coeff (Nat.find hg) ∉ J := Nat.find_spec hg
      have key : f.coeff (Nat.find hne) * g.coeff (Nat.find hg) ∈ (⊥ : AddSubgroup R) := by
        refine coeff_mul_mem_of (by rw [hc, AddSubgroup.mem_bot]) fun i j hij him => ?_
        rw [AddSubgroup.mem_bot]
        rcases lt_or_gt_of_ne him with hi | hi
        · have := Nat.find_min hne hi
          rw [not_not] at this
          rw [this, zero_mul]
        · have := Nat.find_min hg (show j < Nat.find hg by omega)
          rw [not_not] at this
          exact hJJ _ (hf i) _ this
      rw [AddSubgroup.mem_bot] at key
      exact hm ((hu _ hk).mul_left_eq_zero.1 key)
  · push Not at hf
    have hm : f.coeff (Nat.find hf) ∉ J := Nat.find_spec hf
    by_cases hg : ∀ j, g.coeff j ∈ J
    · suffices hg0 : ∀ j, g.coeff j = 0 by intro i j; rw [hg0, mul_zero]
      by_contra hne
      push Not at hne
      have hk : g.coeff (Nat.find hne) ≠ 0 := Nat.find_spec hne
      have key : f.coeff (Nat.find hf) * g.coeff (Nat.find hne) ∈ (⊥ : AddSubgroup R) := by
        refine coeff_mul_mem_of (by rw [hc, AddSubgroup.mem_bot]) fun i j hij him => ?_
        rw [AddSubgroup.mem_bot]
        rcases lt_or_gt_of_ne him with hi | hi
        · have := Nat.find_min hf hi
          rw [not_not] at this
          exact hJJ _ this _ (hg j)
        · have := Nat.find_min hne (show j < Nat.find hne by omega)
          rw [not_not] at this
          rw [this, mul_zero]
      rw [AddSubgroup.mem_bot] at key
      exact hk ((hu _ hm).mul_right_eq_zero.1 key)
    · push Not at hg
      exfalso
      have hk : g.coeff (Nat.find hg) ∉ J := Nat.find_spec hg
      have key : f.coeff (Nat.find hf) * g.coeff (Nat.find hg) ∈ J.toAddSubgroup := by
        refine coeff_mul_mem_of (by rw [hc]; exact zero_mem _) fun i j hij him => ?_
        rcases lt_or_gt_of_ne him with hi | hi
        · have := Nat.find_min hf hi
          rw [not_not] at this
          exact J.mul_mem_right _ this
        · have := Nat.find_min hg (show j < Nat.find hg by omega)
          rw [not_not] at this
          exact J.mul_mem_left _ this
      obtain ⟨u, hu'⟩ := (hu _ hm).mul (hu _ hk)
      apply h1
      have := J.mul_mem_left (↑u⁻¹ : R) (show (u : R) ∈ J by rw [hu']; exact key)
      rwa [Units.inv_mul] at this

/-- A (possibly noncommutative) local ring with `J(R) * J(R) = ⊥` is Armendariz (Mazurek–Ziembowski,
Proposition 1.8(a)). -/
theorem P_155_of_isLocalRing [IsLocalRing R] (h : Ring.jacobson R * Ring.jacobson R = ⊥) :
    P_155 R := by
  refine P_155_of_ideal (Ring.jacobson R) (fun a ha b hb => ?_)
    (fun x hx => not_not.1 fun hx' => hx (IsLocalRing.mem_jacobson_of_not_isUnit hx'))
    ((Ideal.ne_top_iff_one _).1 (Ring.jacobson_lt_top R).ne)
  have := Submodule.mul_mem_mul ha hb
  rwa [h, Submodule.mem_bot] at this

end Ring

section Comm

variable {R : Type u} [CommRing R]

/-- In a commutative ring with `R ⧸ J(R)` von Neumann regular, the maximal ideal of `R_P` lies in
the extension of `J(R)`: for `p ∈ P` with `p - p y p ∈ J`, `t = 1 - p y ∉ P` and `t p ∈ J`. -/
theorem jacobson_localization_le_map (hreg : ∀ x : R, ∃ y, x - x * y * x ∈ Ring.jacobson R)
    (P : Ideal R) [P.IsMaximal] :
    Ring.jacobson (Localization.AtPrime P) ≤
      (Ring.jacobson R).map (algebraMap R (Localization.AtPrime P)) := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_le_iff_le_comap]
  intro p hp
  obtain ⟨y, hy⟩ := hreg p
  have ht : (1 - p * y) ∈ P.primeCompl := fun h =>
    (Ideal.IsMaximal.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2
      (by simpa using P.add_mem h (P.mul_mem_right y hp)))
  rw [Ideal.mem_comap]
  have hunit := IsLocalization.map_units (Localization.AtPrime P) (⟨_, ht⟩ : P.primeCompl)
  refine (Ideal.unit_mul_mem_iff_mem _ hunit).1 ?_
  rw [← map_mul]
  exact Ideal.mem_map_of_mem _ (by convert hy using 1; ring)

/-- A commutative ring with `J(R) * J(R) = ⊥` and `R ⧸ J(R)` von Neumann regular is Armendariz:
each `R_P` (`P` maximal) is local with square-zero maximal ideal, hence Armendariz
(`P_155_of_isLocalRing`), and a coefficient product vanishing in every `R_P` vanishes. -/
theorem P_155_of_comm (hJJ : Ring.jacobson R * Ring.jacobson R = ⊥)
    (hreg : ∀ x : R, ∃ y, x - x * y * x ∈ Ring.jacobson R) : P_155 R := by
  intro f g hfg i j
  refine eq_zero_of_localization _ fun P hP => ?_
  have hle := jacobson_localization_le_map hreg P
  have hloc : Ring.jacobson (Localization.AtPrime P) * Ring.jacobson (Localization.AtPrime P)
      = ⊥ := by
    refine eq_bot_iff.2 ((Ideal.mul_mono hle hle).trans ?_)
    rw [← Ideal.map_mul, hJJ, Ideal.map_bot]
  have := P_155_of_isLocalRing hloc (f.map (algebraMap R (Localization.AtPrime P)))
    (g.map (algebraMap R (Localization.AtPrime P)))
    (by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]) i j
  simpa [Polynomial.coeff_map] using this

end Comm

end ArmLoewyTwo

end DartLean
