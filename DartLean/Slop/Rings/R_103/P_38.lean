module

public import DartLean.Slop.Rings.R_103.Def
public import Mathlib.Algebra.Group.WithOne.Basic
public import DartLean.Slop.RingProperties.P_38.Def
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

open Polynomial

namespace DartLean

namespace R_103

/-! # `RING_000103` is directly irreducible (`PROP_000038`)

Hochster's ring is `R = ℚ[M]` with `M = L ∪ {1}`, `L = ℚ × ℕ^{>0}` and
`(x, m)·(y, n) = (min x y, …)`.  That the only idempotents are `0` and `1` follows from one
`ℚ`-algebra map per rational level `w`:

`χ_w : M → ℚ[T]`,  `g ↦ 0` if `val g < w`,  `T^{len g}` if `val g = w`,  `1` if `val g > w`
(and `1 ↦ 1`).

This is multiplicative precisely because the product takes the **minimum** of the levels and adds
the lengths on a tie.  The induced `ψ_w : R → ℚ[T]` sends an idempotent to an idempotent of the
*domain* `ℚ[T]`, hence to `0` or `1`; either way every coefficient in positive degree vanishes.
But the coefficient of `T^{n}` in `ψ_w(f)` is exactly the coefficient of the basis element
`(w, n) ∈ M` in `f`.  So `f` is supported on the identity of `M`, i.e. `f = c·1` with `c² = c`. -/

/-- The level-`w` component map `L → ℚ[T]`, as a semigroup hom. -/
noncomputable def chiL (w : ℚ) : L_103 →ₙ* Polynomial ℚ where
  toFun g := if g.val < w then 0 else if g.val = w then X ^ ((g.len : ℕ)) else 1
  map_mul' p q := by
    show (if (p * q).val < w then 0 else if (p * q).val = w then X ^ (((p * q).len : ℕ)) else 1)
        = (if p.val < w then 0 else if p.val = w then X ^ ((p.len : ℕ)) else 1) *
          (if q.val < w then 0 else if q.val = w then X ^ ((q.len : ℕ)) else 1)
    rcases lt_trichotomy p.val w with hp | hp | hp
    · have h1 : (p * q).val < w := by
        rw [L_103.mul_val]; exact lt_of_le_of_lt (min_le_left _ _) hp
      rw [ite_eq_left h1, ite_eq_left hp, zero_mul]
    · rcases lt_trichotomy q.val w with hq | hq | hq
      · have h1 : (p * q).val < w := by
          rw [L_103.mul_val]; exact lt_of_le_of_lt (min_le_right _ _) hq
        rw [ite_eq_left h1, ite_eq_left hq, mul_zero]
      · have hpq : p.val = q.val := by rw [hp, hq]
        have hv : (p * q).val = w := by rw [L_103.mul_val, hp, hq, min_self]
        have hl : (p * q).len = p.len + q.len := by
          rw [L_103.mul_len, ite_eq_right (by rw [hpq]; exact lt_irrefl _),
            ite_eq_right (by rw [hpq]; exact lt_irrefl _)]
        rw [ite_eq_right (by rw [hv]; exact lt_irrefl _), ite_eq_left hv, hl,
          ite_eq_right (by rw [hp]; exact lt_irrefl _), ite_eq_left hp,
          ite_eq_right (by rw [hq]; exact lt_irrefl _), ite_eq_left hq, PNat.add_coe, pow_add]
      · have hlt : p.val < q.val := by rw [hp]; exact hq
        have hv : (p * q).val = w := by rw [L_103.mul_val, min_eq_left hlt.le, hp]
        have hl : (p * q).len = p.len := by rw [L_103.mul_len, ite_eq_left hlt]
        rw [ite_eq_right (by rw [hv]; exact lt_irrefl _), ite_eq_left hv, hl,
          ite_eq_right (by rw [hp]; exact lt_irrefl _), ite_eq_left hp,
          ite_eq_right (not_lt.mpr hq.le), ite_eq_right hq.ne', mul_one]
    · rcases lt_trichotomy q.val w with hq | hq | hq
      · have h1 : (p * q).val < w := by
          rw [L_103.mul_val]; exact lt_of_le_of_lt (min_le_right _ _) hq
        rw [ite_eq_left h1, ite_eq_left hq, mul_zero]
      · have hlt : q.val < p.val := by rw [hq]; exact hp
        have hv : (p * q).val = w := by rw [L_103.mul_val, min_eq_right hlt.le, hq]
        have hl : (p * q).len = q.len := by
          rw [L_103.mul_len, ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt]
        rw [ite_eq_right (by rw [hv]; exact lt_irrefl _), ite_eq_left hv, hl,
          ite_eq_right (not_lt.mpr hp.le), ite_eq_right hp.ne',
          ite_eq_right (by rw [hq]; exact lt_irrefl _), ite_eq_left hq, one_mul]
      · have h1 : ¬ (p * q).val < w := by
          rw [L_103.mul_val]; exact not_lt.mpr (le_min hp.le hq.le)
        have h2 : (p * q).val ≠ w := by
          rw [L_103.mul_val]; exact (lt_min hp hq).ne'
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_lt.mpr hp.le), ite_eq_right hp.ne',
          ite_eq_right (not_lt.mpr hq.le), ite_eq_right hq.ne', mul_one]

theorem chiL_apply (w : ℚ) (g : L_103) :
    chiL w g = if g.val < w then 0 else if g.val = w then X ^ ((g.len : ℕ)) else 1 := rfl

/-- `χ_w` as a monoid hom on `M = L ∪ {1}`. -/
noncomputable def chi (w : ℚ) : M_103 →* Polynomial ℚ := WithOne.lift (chiL w)

theorem chi_one (w : ℚ) : chi w 1 = 1 := WithOne.lift_one _

theorem chi_coe (w : ℚ) (g : L_103) : chi w (g : M_103) = chiL w g := WithOne.lift_coe _ _

/-- The induced `ℚ`-algebra map `ψ_w : ℚ[M] → ℚ[T]`. -/
noncomputable def psi (w : ℚ) : MonoidAlgebra ℚ M_103 →ₐ[ℚ] Polynomial ℚ :=
  MonoidAlgebra.lift ℚ (Polynomial ℚ) M_103 (chi w)

/-- Reading the coefficient of a basis element of `ℚ[M]`, as an additive hom. -/
noncomputable def coeffAt (g : M_103) : MonoidAlgebra ℚ M_103 →+ ℚ where
  toFun x := MonoidAlgebra.coeff x g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeffAt_apply (g : M_103) (x : MonoidAlgebra ℚ M_103) :
    coeffAt g x = MonoidAlgebra.coeff x g := rfl

/-- **The key identity**: the coefficient of `T^{len g}` in `ψ_{val g}(x)` is the coefficient of
the basis element `g` in `x`. -/
theorem coeff_psi_eq (g : L_103) (x : MonoidAlgebra ℚ M_103) :
    (psi g.val x).coeff ((g.len : ℕ)) = coeffAt (g : M_103) x := by
  have hlen : ((g.len : ℕ)) ≠ 0 := g.len.pos.ne'
  have hext : ((Polynomial.lcoeff ℚ ((g.len : ℕ))).toAddMonoidHom.comp
      ((psi g.val : MonoidAlgebra ℚ M_103 →+* Polynomial ℚ) :
        MonoidAlgebra ℚ M_103 →+ Polynomial ℚ)) = coeffAt (g : M_103) := by
    refine MonoidAlgebra.addMonoidHom_ext ?_
    intro m r
    change (psi g.val (MonoidAlgebra.single m r)).coeff ((g.len : ℕ)) =
      coeffAt (g : M_103) (MonoidAlgebra.single m r)
    rw [psi, MonoidAlgebra.lift_single, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeffAt_apply,
      MonoidAlgebra.coeff_single]
    induction m using WithOne.cases_on
    · have hne1 : (1 : M_103) ≠ (g : M_103) := fun h => WithOne.coe_ne_one h.symm
      rw [chi_one, Polynomial.coeff_one, ite_eq_right hlen, mul_zero,
        Finsupp.single_eq_of_ne' hne1]
    · rename_i p
      rw [chi_coe, chiL_apply]
      rcases lt_trichotomy p.val g.val with hp | hp | hp
      · have hne : (p : M_103) ≠ (g : M_103) :=
          fun h => hp.ne (congrArg L_103.val (WithOne.coe_inj.mp h))
        rw [ite_eq_left hp, Polynomial.coeff_zero, mul_zero, Finsupp.single_eq_of_ne' hne]
      · rw [ite_eq_right (by rw [hp]; exact lt_irrefl _), ite_eq_left hp, Polynomial.coeff_X_pow]
        by_cases hpl : (p.len : ℕ) = (g.len : ℕ)
        · have hpg : (p : M_103) = (g : M_103) :=
            congrArg WithOne.coe (L_103.ext' hp (PNat.coe_injective hpl))
          rw [ite_eq_left hpl.symm, mul_one, hpg, Finsupp.single_eq_same]
        · have hne : (p : M_103) ≠ (g : M_103) :=
            fun h => hpl (congrArg (fun q : L_103 => (q.len : ℕ)) (WithOne.coe_inj.mp h))
          rw [ite_eq_right (fun h => hpl h.symm), mul_zero, Finsupp.single_eq_of_ne' hne]
      · have hne : (p : M_103) ≠ (g : M_103) :=
          fun h => hp.ne' (congrArg L_103.val (WithOne.coe_inj.mp h))
        rw [ite_eq_right (not_lt.mpr hp.le), ite_eq_right hp.ne', Polynomial.coeff_one,
          ite_eq_right hlen, mul_zero, Finsupp.single_eq_of_ne' hne]
  exact congrFun (congrArg (fun h : MonoidAlgebra ℚ M_103 →+ ℚ => (h : MonoidAlgebra ℚ M_103 → ℚ))
    hext) x

/-- Every coefficient of an idempotent at a *non-identity* basis element vanishes. -/
theorem coeffAt_eq_zero_of_isIdempotentElem {e : MonoidAlgebra ℚ M_103} (he : IsIdempotentElem e)
    (g : L_103) : coeffAt (g : M_103) e = 0 := by
  have hidem : IsIdempotentElem (psi g.val e) := by
    unfold IsIdempotentElem
    rw [← map_mul, he.eq]
  rw [← coeff_psi_eq]
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem with h | h
  · rw [h, Polynomial.coeff_zero]
  · rw [h, Polynomial.coeff_one, ite_eq_right g.len.pos.ne']

/-- **`PROP_000038` (directly irreducible) holds for `RING_000103`**, Hochster's connected,
non-domain, locally-domain ring: the only idempotents of `ℚ[M]` are `0` and `1`. -/
theorem isIdempotentElem_eq (e : MonoidAlgebra ℚ M_103) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have hsupp : MonoidAlgebra.coeff e = Finsupp.single (1 : M_103) (MonoidAlgebra.coeff e 1) := by
    refine Finsupp.ext fun m => ?_
    induction m using WithOne.cases_on
    · rw [Finsupp.single_eq_same]
    · rename_i p
      have hne1 : (1 : M_103) ≠ (p : M_103) := fun h => WithOne.coe_ne_one h.symm
      rw [Finsupp.single_eq_of_ne' hne1]
      exact coeffAt_eq_zero_of_isIdempotentElem he p
  have he_eq : e = MonoidAlgebra.single (1 : M_103) (MonoidAlgebra.coeff e 1) := by
    refine MonoidAlgebra.coeffEquiv.injective ?_
    change MonoidAlgebra.coeff e
      = MonoidAlgebra.coeff (MonoidAlgebra.single (1 : M_103) (MonoidAlgebra.coeff e 1))
    rw [MonoidAlgebra.coeff_single]
    exact hsupp
  set c : ℚ := MonoidAlgebra.coeff e 1 with hc
  have hcc : c * c = c := by
    have h := he.eq
    rw [he_eq, MonoidAlgebra.single_mul_single, one_mul] at h
    have h2 := congrArg (fun x : MonoidAlgebra ℚ M_103 => MonoidAlgebra.coeff x (1 : M_103)) h
    simpa [MonoidAlgebra.coeff_single] using h2
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hcc) with h0 | h1
  · left
    rw [he_eq, h0]
    simp
  · right
    have hc1 : c = 1 := by linarith [sub_eq_zero.mp h1]
    rw [he_eq, hc1]
    exact MonoidAlgebra.one_def.symm

end R_103

/-- **`PROP_000038` (directly irreducible) holds for `RING_000103`**. -/
@[dart_ring_property]
theorem P_38_R_103 : P_38 R_103 := fun e he _ => R_103.isIdempotentElem_eq e he

end DartLean
