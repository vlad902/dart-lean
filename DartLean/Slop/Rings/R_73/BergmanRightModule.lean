module

public import DartLean.Slop.Rings.R_73.Def

@[expose] public section

namespace DartLean

open Polynomial

/-! # Bergman's right `A`-module `ℚ(X)`, and the operator `r ↦ r*`

This file builds the module used in Proposition 1 of G. M. Bergman, *A ring primitive on the
right but not on the left*, Proc. Amer. Math. Soc. **15** (1964) 473–475: the field `D = ℚ(X)`
carries a **right** module structure over `A = D[Y; α]` (`α : r(X) ↦ r(X²)`) in which `D` acts by
multiplication and `Y` acts by Bergman's operator `r ↦ r*`, where `r*` is the unique element with
`r*(X²) = (r(X) + r(−X))/2`.

The only thing that has to be checked for this to be a module is Bergman's identity
`r* · s = (r · α(s))*`, i.e. `T (r * α s) = T r * s` (`evenT_mul_alphaRat` below): `T` is
"`α`-semilinear in reverse".

## Contents

* `negXHom`, `sigmaRat` — the involution `X ↦ −X` of `ℚ[X]` and of `ℚ(X)`.
* `evenT` — Bergman's `r ↦ r*`, characterised by `alphaRat_evenT`.
* `evenT_algebraMap` — on polynomials `T` is Mathlib's `Polynomial.contract 2`
  (`coeff n (T p) = coeff (2n) p`).
* `BergmanA.act` — the right action `r ◃ a = ∑ᵢ Tⁱ (r · aᵢ)`, packaged as
  `instModuleBergmanAop : Module BergmanAᵐᵒᵖ (RatFunc ℚ)`.
-/

/-! ### The involution `X ↦ −X` -/

/-- `q(X) ↦ q(−X)` on `ℚ[X]`, as a ring homomorphism. -/
noncomputable def negXHom : ℚ[X] →+* ℚ[X] :=
  (Polynomial.aeval (-Polynomial.X : ℚ[X])).toRingHom

theorem negXHom_apply (p : ℚ[X]) :
    negXHom p = Polynomial.aeval (-Polynomial.X : ℚ[X]) p := rfl

theorem negXHom_monomial (n : ℕ) (a : ℚ) :
    negXHom (Polynomial.monomial n a) = Polynomial.monomial n ((-1) ^ n * a) := by
  rw [negXHom_apply, Polynomial.aeval_monomial, neg_pow, ← Polynomial.C_eq_algebraMap,
    ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg,
    Polynomial.C_1]
  ring

@[simp] theorem negXHom_coeff (p : ℚ[X]) (n : ℕ) :
    (negXHom p).coeff n = (-1) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial k a =>
      rw [negXHom_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
        Finsupp.single_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · rw [mul_zero]

theorem negXHom_negXHom (p : ℚ[X]) : negXHom (negXHom p) = p := by
  ext n
  simp [← mul_assoc, ← pow_add, ← two_mul, pow_mul]

theorem negXHom_injective : Function.Injective negXHom :=
  Function.LeftInverse.injective negXHom_negXHom

/-- A polynomial fixed by `X ↦ −X` is a polynomial in `X²`. -/
theorem eq_expand_contract_of_negXHom_eq {p : ℚ[X]} (hp : negXHom p = p) :
    p = Polynomial.expand ℚ 2 (Polynomial.contract 2 p) := by
  ext n
  rw [Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [Polynomial.coeff_contract (by norm_num)]
    congr 1
    omega
  · have hodd : ¬ (2 ∣ n) := h
    have h1 : (-1 : ℚ) ^ n = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    have := congrArg (fun q => q.coeff n) hp
    simp only [negXHom_coeff, h1, neg_one_mul] at this
    linarith [this]

/-- `X ↦ −X` on `ℚ(X)`. -/
noncomputable def sigmaRat : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift (A := ℚ[X]) (K := RatFunc ℚ) (L := RatFunc ℚ)
    (g := (algebraMap ℚ[X] (RatFunc ℚ)).comp negXHom)
    (by
      rw [RingHom.coe_comp]
      exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp negXHom_injective)

@[simp] theorem sigmaRat_algebraMap (q : ℚ[X]) :
    sigmaRat (algebraMap ℚ[X] (RatFunc ℚ) q) = algebraMap ℚ[X] (RatFunc ℚ) (negXHom q) :=
  IsFractionRing.lift_algebraMap _ q

theorem sigmaRat_div (p q : ℚ[X]) :
    sigmaRat (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
      = algebraMap ℚ[X] (RatFunc ℚ) (negXHom p) / algebraMap ℚ[X] (RatFunc ℚ) (negXHom q) := by
  rw [map_div₀, sigmaRat_algebraMap, sigmaRat_algebraMap]

theorem alphaRat_div (p q : ℚ[X]) :
    alphaRat (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
      = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.expand ℚ 2 p)
        / algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.expand ℚ 2 q) := by
  rw [map_div₀, alphaRat_algebraMap, alphaRat_algebraMap]

theorem negXHom_expand (p : ℚ[X]) :
    negXHom (Polynomial.expand ℚ 2 p) = Polynomial.expand ℚ 2 p := by
  ext n
  rw [negXHom_coeff, Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · have h1 : (-1 : ℚ) ^ n = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    rw [h1, one_mul]
  · rw [mul_zero]

/-- `σ ∘ α = α`: `r(X²)` is even. -/
theorem sigmaRat_alphaRat (r : RatFunc ℚ) : sigmaRat (alphaRat r) = alphaRat r := by
  induction r using RatFunc.induction_on with
  | _ p q hq =>
    rw [alphaRat_div, sigmaRat_div, negXHom_expand, negXHom_expand]

/-! ### Bergman's operator `r ↦ r*` -/

/-- A left inverse of the injective (non-surjective) endomorphism `α`. -/
noncomputable def alphaInv : RatFunc ℚ → RatFunc ℚ := Function.invFun alphaRat

@[simp] theorem alphaInv_alphaRat (t : RatFunc ℚ) : alphaInv (alphaRat t) = t :=
  Function.leftInverse_invFun alphaRat_injective t

/-- The image of `α` is exactly the fixed field of `σ`; this is the surjectivity half, which is
what makes Bergman's `r*` well defined. -/
theorem exists_alphaRat_eq_evenPart (r : RatFunc ℚ) :
    ∃ t : RatFunc ℚ, alphaRat t = (r + sigmaRat r) / 2 := by
  induction r using RatFunc.induction_on with
  | _ p q hq =>
    have hq' : negXHom q ≠ 0 := fun h => hq (negXHom_injective (by rw [h, map_zero]))
    have hqa : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := fun h =>
      hq ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))
    have hqa' : algebraMap ℚ[X] (RatFunc ℚ) (negXHom q) ≠ 0 := fun h =>
      hq' ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))
    set N : ℚ[X] := p * negXHom q + negXHom p * q with hN
    set M : ℚ[X] := 2 * (q * negXHom q) with hM
    have hNeven : negXHom N = N := by
      rw [hN, map_add, map_mul, map_mul, negXHom_negXHom, negXHom_negXHom]; ring
    have hMeven : negXHom M = M := by
      rw [hM, map_mul, map_mul, negXHom_negXHom, map_ofNat]; ring
    have hM0 : M ≠ 0 := by
      rw [hM]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hq hq')
    have hNe := eq_expand_contract_of_negXHom_eq hNeven
    have hMe := eq_expand_contract_of_negXHom_eq hMeven
    have hM1 : Polynomial.contract 2 M ≠ 0 := by
      intro h
      rw [h, map_zero] at hMe
      exact hM0 hMe
    refine ⟨algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.contract 2 N)
      / algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.contract 2 M), ?_⟩
    rw [alphaRat_div, ← hNe, ← hMe, sigmaRat_div]
    have hMa : algebraMap ℚ[X] (RatFunc ℚ) M ≠ 0 := fun h =>
      hM0 ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))
    rw [hN, hM]
    push_cast [map_add, map_mul, map_ofNat]
    rw [hM] at hMa
    push_cast [map_mul, map_ofNat] at hMa
    field_simp

/-- **Bergman's `r ↦ r*`**: the unique `r*` with `r*(X²) = (r(X) + r(−X))/2`. -/
noncomputable def evenT (r : RatFunc ℚ) : RatFunc ℚ := alphaInv ((r + sigmaRat r) / 2)

@[simp] theorem alphaRat_evenT (r : RatFunc ℚ) : alphaRat (evenT r) = (r + sigmaRat r) / 2 := by
  obtain ⟨t, ht⟩ := exists_alphaRat_eq_evenPart r
  rw [evenT, ← ht, alphaInv_alphaRat, ht]

theorem evenT_add (r s : RatFunc ℚ) : evenT (r + s) = evenT r + evenT s := by
  refine alphaRat_injective ?_
  simp only [map_add, alphaRat_evenT]
  ring

@[simp] theorem evenT_zero : evenT 0 = 0 := by
  refine alphaRat_injective ?_
  rw [alphaRat_evenT, map_zero, map_zero]
  ring

/-- **The module identity** (Bergman, Proposition 1): `T` is `α`-semilinear in reverse,
`(r · α(s))* = r* · s`. -/
theorem evenT_mul_alphaRat (r s : RatFunc ℚ) : evenT (r * alphaRat s) = evenT r * s := by
  refine alphaRat_injective ?_
  simp only [map_mul, alphaRat_evenT, sigmaRat_alphaRat]
  ring

/-! ### `T` on polynomials is `Polynomial.contract 2` -/

theorem add_negXHom_eq (p : ℚ[X]) :
    p + negXHom p = 2 * Polynomial.expand ℚ 2 (Polynomial.contract 2 p) := by
  ext n
  rw [Polynomial.coeff_add, negXHom_coeff, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [Polynomial.coeff_contract (by norm_num),
      show n / 2 * 2 = n by omega,
      Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
    ring
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
    ring

@[simp] theorem evenT_algebraMap (p : ℚ[X]) :
    evenT (algebraMap ℚ[X] (RatFunc ℚ) p)
      = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.contract 2 p) := by
  refine alphaRat_injective ?_
  rw [alphaRat_evenT, alphaRat_algebraMap, sigmaRat_algebraMap, ← map_add, add_negXHom_eq]
  rw [map_mul]
  push_cast [map_ofNat]
  ring

/-! ### Iterates -/

theorem evenT_iterate_mul_alphaRat_iterate (i : ℕ) (r s : RatFunc ℚ) :
    evenT^[i] (r * (⇑alphaRat)^[i] s) = evenT^[i] r * s := by
  induction i generalizing r with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply' (⇑alphaRat), Function.iterate_succ_apply evenT,
      evenT_mul_alphaRat, ih, ← Function.iterate_succ_apply evenT]

theorem contract_iterate_coeff (i : ℕ) (p : ℚ[X]) (n : ℕ) :
    ((Polynomial.contract 2)^[i] p).coeff n = p.coeff (n * 2 ^ i) := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_contract (by norm_num)]
    congr 1
    ring

theorem evenT_iterate_algebraMap (i : ℕ) (p : ℚ[X]) :
    evenT^[i] (algebraMap ℚ[X] (RatFunc ℚ) p)
      = algebraMap ℚ[X] (RatFunc ℚ) ((Polynomial.contract 2)^[i] p) := by
  induction i generalizing p with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, evenT_algebraMap, ih, Function.iterate_succ_apply]

theorem evenT_iterate_zero (i : ℕ) : evenT^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, evenT_zero]

theorem evenT_iterate_add (i : ℕ) (r s : RatFunc ℚ) :
    evenT^[i] (r + s) = evenT^[i] r + evenT^[i] s := by
  induction i generalizing r s with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      evenT_add, ih]

/-! ### The right `A`-module structure on `ℚ(X)` -/

/-- **Bergman's right action** of `A = ℚ(X)[Y; α]` on `ℚ(X)`: `D` acts by multiplication and `Y`
acts by `r ↦ r*`, so `r ◃ ∑ᵢ dᵢ Yⁱ = ∑ᵢ Tⁱ (r · dᵢ)`. -/
noncomputable def act (r : RatFunc ℚ) (a : BergmanA) : RatFunc ℚ :=
  a.sum fun i d => evenT^[i] (r * d)

theorem act_eq_sum (r : RatFunc ℚ) (a : BergmanA) {s : Finset ℕ} (hs : a.support ⊆ s) :
    act r a = ∑ i ∈ s, evenT^[i] (r * a.coeff i) := by
  rw [act, SkewPolynomial.sum_def]
  refine Finset.sum_subset hs fun i _ hi => ?_
  rw [SkewPolynomial.notMem_support_iff.mp hi, mul_zero, evenT_iterate_zero]

@[simp] theorem act_zero_right (r : RatFunc ℚ) : act r 0 = 0 := by
  rw [act_eq_sum r 0 (s := (∅ : Finset ℕ)) (by simp)]
  simp

theorem act_zero_left (a : BergmanA) : act 0 a = 0 := by
  rw [act_eq_sum 0 a Finset.Subset.rfl]
  simp [evenT_iterate_zero]

theorem act_add_right (r : RatFunc ℚ) (a b : BergmanA) : act r (a + b) = act r a + act r b := by
  classical
  have h1 : a.support ⊆ a.support ∪ b.support ∪ (a + b).support :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have h2 : b.support ⊆ a.support ∪ b.support ∪ (a + b).support :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have h3 : (a + b).support ⊆ a.support ∪ b.support ∪ (a + b).support := Finset.subset_union_right
  rw [act_eq_sum r a h1, act_eq_sum r b h2, act_eq_sum r (a + b) h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [SkewPolynomial.coeff_add, mul_add, evenT_iterate_add]

theorem act_sub_right (r : RatFunc ℚ) (a b : BergmanA) : act r (a - b) = act r a - act r b := by
  have h := act_add_right r (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem act_add_left (r s : RatFunc ℚ) (a : BergmanA) : act (r + s) a = act r a + act s a := by
  rw [act_eq_sum (r + s) a Finset.Subset.rfl, act_eq_sum r a Finset.Subset.rfl,
    act_eq_sum s a Finset.Subset.rfl, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_mul, evenT_iterate_add]

theorem act_monomial (r : RatFunc ℚ) (i : ℕ) (d : RatFunc ℚ) :
    act r (SkewPolynomial.monomial i d) = evenT^[i] (r * d) := by
  rw [act_eq_sum r _ (SkewPolynomial.support_monomial_subset i), Finset.sum_singleton,
    SkewPolynomial.coeff_monomial]
  simp

theorem act_one (r : RatFunc ℚ) : act r 1 = r := by
  rw [← SkewPolynomial.monomial_zero_one, act_monomial]
  simp

theorem act_monomial_mul_monomial (r : RatFunc ℚ) (i j : ℕ) (d e : RatFunc ℚ) :
    act (act r (SkewPolynomial.monomial i d)) (SkewPolynomial.monomial j e)
      = act r (SkewPolynomial.monomial i d * SkewPolynomial.monomial j e) := by
  rw [SkewPolynomial.monomial_mul_monomial, act_monomial, act_monomial, act_monomial,
    phi_eq_alphaRat, ← mul_assoc, show i + j = j + i from Nat.add_comm i j,
    Function.iterate_add_apply, evenT_iterate_mul_alphaRat_iterate]

theorem act_monomial_mul (r : RatFunc ℚ) (i : ℕ) (d : RatFunc ℚ) (b : BergmanA) :
    act (act r (SkewPolynomial.monomial i d)) b
      = act r (SkewPolynomial.monomial i d * b) := by
  induction b using SkewPolynomial.induction with
  | h0 => rw [mul_zero, act_zero_right, act_zero_right]
  | ha j e q _ _ ih =>
    rw [act_add_right, ih, mul_add, act_add_right, act_monomial_mul_monomial]

/-- **Associativity of the action**: `(r ◃ a) ◃ b = r ◃ (a·b)`. -/
theorem act_act (r : RatFunc ℚ) (a b : BergmanA) : act (act r a) b = act r (a * b) := by
  induction a using SkewPolynomial.induction with
  | h0 => rw [act_zero_right, act_zero_left, zero_mul, act_zero_right]
  | ha i d q _ _ ih =>
    rw [act_add_right, act_add_left, ih, add_mul, act_add_right, act_monomial_mul]

/-! ### `ℚ(X)` as a left `Bᵐᵒᵖ`-module -/

variable {prm : R_73.Param}

/-- `B ↪ A`, as a ring homomorphism out of `R_73`. -/
noncomputable def R_73toA : R_73 prm →+* BergmanA := (R_73Sub prm).subtype

theorem R_73toA_injective : Function.Injective (R_73toA : R_73 prm →+* BergmanA) :=
  Subtype.val_injective

noncomputable instance : SMul (R_73 prm)ᵐᵒᵖ (RatFunc ℚ) :=
  ⟨fun b r => act r (R_73toA b.unop)⟩

theorem R_73op_smul_def (b : (R_73 prm)ᵐᵒᵖ) (r : RatFunc ℚ) :
    b • r = act r (R_73toA b.unop) := rfl

noncomputable instance : Module (R_73 prm)ᵐᵒᵖ (RatFunc ℚ) where
  one_smul r := by rw [R_73op_smul_def, MulOpposite.unop_one, map_one, act_one]
  mul_smul a b r := by
    rw [R_73op_smul_def, R_73op_smul_def, R_73op_smul_def, MulOpposite.unop_mul, map_mul, act_act]
  smul_zero a := by rw [R_73op_smul_def, act_zero_left]
  smul_add a r s := by rw [R_73op_smul_def, R_73op_smul_def, R_73op_smul_def, act_add_left]
  add_smul a b r := by
    rw [R_73op_smul_def, R_73op_smul_def, R_73op_smul_def, MulOpposite.unop_add, map_add,
      act_add_right]
  zero_smul r := by rw [R_73op_smul_def, MulOpposite.unop_zero, map_zero, act_zero_right]

end DartLean
