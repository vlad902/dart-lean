module

public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Annihilators.McCoyKaschQuasiDuo
public import DartLean.Slop.Distributive.McCoyRules
public import DartLean.Slop.ChainConditions.PFSymmetry
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.RingTheorems.T_126

@[expose] public section

universe u

namespace DartLean

/-! # `T_100892` — finite ∧ right McCoy ⟹ left Kasch

**Proof.**  Let `R` be finite and right McCoy (`f g = 0`, `f, g ≠ 0` ⟹ `f r = 0` for some
`r ≠ 0`).

1. *Two-sided maximal left ideals.*  A finite ring is π-regular, hence exchange (`T_126`), and
   exchange ∧ McCoy ⟹ quasi-duo (`ExchangeMcCoy.P_96_of_P_47_of_P_156`, i.e. `T_100405`).  So every
   maximal left ideal `L` is two-sided.
2. *Pigeonhole.*  Let `f ∈ R[X]` have coefficients in a proper left ideal `L` that is closed under
   right multiplication, `n = deg f + 1`.  For `g` of degree `< d`, `f g` has coefficients in `L`
   and degree `< d + n`.  As `|R| = c · |L|` with `c = [R : L] ≥ 2`, taking `d = |L|ⁿ` gives
   `|R|^d = |L|^d c^d > |L|^{d+n}`, so `g ↦ f g` is not injective on polynomials of degree `< d`:
   `f g = 0` for some `g ≠ 0`.
3. *Kasch.*  For a maximal left ideal `L ≠ 0`, let `f` list all elements of `L` as coefficients.
   By step 2 it is a left zero-divisor, so right McCoy gives `r ≠ 0` with `L r = 0`.  So every
   maximal left ideal has a nonzero right annihilator, i.e. `R` is left Kasch
   (`p81_left_of_forall_isMaximal_ann`).

Step 2 replaces the localization argument of the source (lemma Z: `R[t] ⊗ (ℤ/pᵏ)(t)` Artinian).
No literature source is known; the converse
direction for finite rings (left Kasch ∧ left quasi-duo ⟹ right McCoy) is `T_100832`.
-/

namespace FiniteMcCoyKasch

open Polynomial

variable {R : Type u} [Ring R]

/-- `aⁿ < c^(aⁿ)` for `c ≥ 2`, the arithmetic of the pigeonhole step. -/
theorem pow_lt_pow_pow {a c n : ℕ} (hc : 2 ≤ c) : a ^ n < c ^ (a ^ n) :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hc _)

/-- **Pigeonhole.**  In a finite ring, a polynomial whose coefficients lie in a proper left ideal
closed under right multiplication is a left zero-divisor in `R[X]`. -/
theorem exists_mul_eq_zero [Finite R] (L : Ideal R) (hL : L ≠ ⊤)
    (hright : ∀ x ∈ L, ∀ r : R, x * r ∈ L) (f : R[X]) (hf : ∀ i, f.coeff i ∈ L) :
    ∃ g : R[X], g ≠ 0 ∧ f * g = 0 := by
  classical
  set n := f.natDegree + 1 with hn
  set a := Nat.card L with ha
  set c := L.toAddSubgroup.index with hc
  set d := a ^ n with hd
  have hcard : Nat.card L.toAddSubgroup * c = Nat.card R := AddSubgroup.card_mul_index _
  have hc2 : 2 ≤ c := by
    have : L.toAddSubgroup ≠ ⊤ := fun h => hL (by
      rw [eq_top_iff]; intro x _
      have : x ∈ L.toAddSubgroup := h ▸ AddSubgroup.mem_top x
      exact this)
    exact AddSubgroup.one_lt_index_of_ne_top this
  have ha0 : 0 < a := Nat.card_pos
  -- the map `g ↦ (coefficients of f g below d + n)`
  let Φ : degreeLT R d → (Fin (d + n) → L) := fun g k =>
    ⟨(f * g.val).coeff k, by
      rw [coeff_mul]
      exact Ideal.sum_mem _ fun x _ => hright _ (hf _) _⟩
  have hlt : Nat.card (Fin (d + n) → L) < Nat.card (degreeLT R d) := by
    rw [Nat.card_congr (degreeLTEquiv R d).toEquiv, Nat.card_fun, Nat.card_fun, Nat.card_fin,
      Nat.card_fin, ← hcard]
    change a ^ (d + n) < (a * c) ^ d
    rw [pow_add, mul_pow]
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_pow hc2) (pow_pos ha0 _)
  have : Finite (degreeLT R d) := Finite.of_injective _ (degreeLTEquiv R d).injective
  have hninj : ¬ Function.Injective Φ := fun hinj =>
    absurd (Nat.card_le_card_of_injective Φ hinj) (not_le.mpr hlt)
  simp only [Function.Injective, not_forall] at hninj
  obtain ⟨g₁, g₂, heq, hne⟩ := hninj
  refine ⟨g₁.val - g₂.val, sub_ne_zero.mpr fun h => hne (Subtype.ext h), ?_⟩
  have hg : g₁.val - g₂.val ∈ degreeLT R d := sub_mem g₁.property g₂.property
  ext k
  rw [coeff_zero]
  by_cases hk : k < d + n
  · have := congrArg Subtype.val (congrFun heq ⟨k, hk⟩)
    simp only [Φ] at this
    rw [mul_sub, coeff_sub, this, sub_self]
  · apply coeff_eq_zero_of_natDegree_lt
    by_cases h0 : g₁.val - g₂.val = 0
    · rw [h0, mul_zero, natDegree_zero]; omega
    have hdeg : (g₁.val - g₂.val).natDegree < d := by
      rw [mem_degreeLT] at hg
      exact (natDegree_lt_iff_degree_lt h0).mpr hg
    calc (f * (g₁.val - g₂.val)).natDegree ≤ f.natDegree + (g₁.val - g₂.val).natDegree :=
          natDegree_mul_le
      _ < k := by omega

/-- In a finite right McCoy ring, a maximal left ideal closed under right multiplication has a
nonzero right annihilator. -/
theorem exists_ne_zero_mul_eq_zero [Finite R] (h156 : P_156.right R) {L : Ideal R}
    (hL : L.IsMaximal) (hright : ∀ x ∈ L, ∀ r : R, x * r ∈ L) :
    ∃ y : R, y ≠ 0 ∧ ∀ x ∈ L, x * y = 0 := by
  classical
  have : Nontrivial R := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hL.ne_top (Subsingleton.elim _ _)
  by_cases hL0 : L = ⊥
  · exact ⟨1, one_ne_zero, fun x hx => by
      rw [hL0, Submodule.mem_bot] at hx; rw [hx, zero_mul]⟩
  set a := Nat.card L
  let e : L ≃ Fin a := Finite.equivFin L
  let p := (degreeLTEquiv R a).symm (fun i => (e.symm i : R))
  set f : R[X] := p.val with hfdef
  have hcoeff : ∀ i : Fin a, f.coeff i = e.symm i := fun i => by
    have := congrFun ((degreeLTEquiv R a).apply_symm_apply (fun i => (e.symm i : R))) i
    exact this
  have hfL : ∀ i, f.coeff i ∈ L := by
    intro i
    by_cases hi : i < a
    · rw [hcoeff ⟨i, hi⟩]; exact (e.symm _).property
    · rw [show f.coeff i = 0 from ?_]
      · exact L.zero_mem
      have hp := p.property
      rw [mem_degreeLT] at hp
      exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hp (by exact_mod_cast not_lt.mp hi))
  obtain ⟨x₀, hx₀L, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hf0 : f ≠ 0 := by
    intro h
    have := hcoeff (e ⟨x₀, hx₀L⟩)
    rw [h, coeff_zero, Equiv.symm_apply_apply] at this
    exact hx₀ this.symm
  obtain ⟨g, hg0, hfg⟩ := exists_mul_eq_zero L hL.ne_top hright f hfL
  obtain ⟨r, hr0, hr⟩ :=
    McCoyKaschQD.exists_mul_coeff_eq_zero_of_P_156_right h156 hf0 hg0 hfg
  refine ⟨r, hr0, fun x hx => ?_⟩
  have := hr (e ⟨x, hx⟩)
  rwa [hcoeff, Equiv.symm_apply_apply] at this

/-- **T_100892**: a finite right McCoy ring is left Kasch. -/
theorem P_81_left_of_finite_of_P_156_right [Finite R] (h156 : P_156.right R) : P_81.left R := by
  have h47 : P_47 R := T_126 fun a => PiNilIndex.exists_pow_mul_mul_pow a
  have h96 : P_96.left R := (ExchangeMcCoy.P_96_of_P_47_of_P_156 h47 (Or.inr h156)).1
  exact p81_left_of_forall_isMaximal_ann fun L hL =>
    exists_ne_zero_mul_eq_zero h156 hL (h96 L hL)

end FiniteMcCoyKasch

variable {R : Type u} [Ring R]

/-- **T_100892** (matching `T_100892/LOG.yaml`, side codes `0:43 ∧ 3:156 ⟹ 2:81`):
*finite ∧ right McCoy ⟹ left Kasch.* -/
@[dart_ring_theorem]
theorem T_100892 : P_43 R ∧ P_156.right R → P_81.left R := fun ⟨h43, h156⟩ =>
  haveI : Finite R := h43
  FiniteMcCoyKasch.P_81_left_of_finite_of_P_156_right h156

/-- **T_100892, mirror** (`0:43 ∧ 2:156 ⟹ 3:81`), applied to `Rᵐᵒᵖ`. -/
theorem T_100892_right : P_43 R ∧ P_156.left R → P_81.right R := fun ⟨h43, h156⟩ =>
  T_100892 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_43).mp h43,
    (RingProperty.left_iff_right_op (P := P_156) R).mp h156⟩

end DartLean
