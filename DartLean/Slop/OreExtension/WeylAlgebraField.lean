module

public import DartLean.Slop.OreExtension.DiffPolyCoeffDeriv
public import DartLean.Slop.OreExtension.DifferentialPolynomialCommField
public import DartLean.Slop.Rings.R_28.DifferentialPolynomialXRegular
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace DartLean

universe u

/-! # The first Weyl algebra `A₁(K) = K[q][p; ∂_q]` over a field, with a coefficient derivation

* `WeylK.A1 K := DiffPoly (∂_q on K[q])`, simple for `K` a field of characteristic `0`
  (`WeylK.isSimpleRing`, via `DiffPoly.isSimpleRing_of_comm`: a nonzero `∂_q`-stable ideal of
  `K[q]` contains a nonzero constant).
* For a derivation `δ` of `K`, `WeylK.polyD δ` is `δ` on the coefficients of `K[q]`, and
  `WeylK.weylD δ` its extension to `A₁(K)` with `p ↦ 0` (`DiffPoly.coeffRingDeriv`).
* `DiffPoly.P_163_coeffRingDeriv`: for commutative `k`, the involution `a ↦ a, x ↦ −x` of
  `k[x; d]` commutes with every coefficientwise derivation, so `k[x; d][y; D]` is involutive.
-/

theorem RingDerivation.map_natCast {k : Type u} [Ring k] (d : RingDerivation k) (n : ℕ) :
    d (n : k) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, RingDerivation.map_add, ih, RingDerivation.map_one, add_zero]

theorem RingDerivation.map_neg {k : Type u} [Ring k] (d : RingDerivation k) (a : k) :
    d (-a) = -d a :=
  d.toAddMonoidHom.map_neg a

namespace DiffPoly

variable {k : Type u} [CommRing k] {d : RingDerivation k} (D : RingDerivation (DiffPoly d))

/-- If a derivation `D` of `k[x; d]` (commutative `k`) satisfies `D (C a) ∈ C k` compatibly and
`D x = 0`, then it commutes with the involution `invφ` (`a ↦ a`, `x ↦ −x`). -/
theorem invφ_comm_of (hC : ∀ a, ∃ b, D (C d a) = C d b) (hX : D (X d) = 0) (a : DiffPoly d) :
    (invφ d (D a)).unop = D (invφ d a).unop := by
  let P : DiffPoly d → Prop := fun a => (invφ d (D a)).unop = D (invφ d a).unop
  have hmul : ∀ a b, P a → P b → P (a * b) := fun a b ha hb => by
    change (invφ d (D (a * b))).unop = D (invφ d (a * b)).unop
    simp only [D.leibniz, map_add, map_mul, MulOpposite.unop_add, MulOpposite.unop_mul]
    rw [ha, hb, add_comm]
  have h1 : P 1 := by
    change (invφ d (D 1)).unop = D (invφ d 1).unop
    rw [RingDerivation.map_one, map_zero, MulOpposite.unop_zero, map_one, MulOpposite.unop_one,
      RingDerivation.map_one]
  have hCc : ∀ c, P (C d c) := fun c => by
    change (invφ d (D (C d c))).unop = D (invφ d (C d c)).unop
    obtain ⟨b, hb⟩ := hC c
    rw [hb, invφ_C, invφ_C, MulOpposite.unop_op, MulOpposite.unop_op, hb]
  have hXX : P (X d) := by
    change (invφ d (D (X d))).unop = D (invφ d (X d)).unop
    rw [hX, map_zero, invφ_X, MulOpposite.unop_op, RingDerivation.map_neg, hX, neg_zero,
      MulOpposite.unop_zero]
  have hpow : ∀ n, P (X d ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih hXX
  induction a using induction_on' with
  | h0 => simp only [RingDerivation.map_zero, map_zero, MulOpposite.unop_zero]
  | hadd f g hf hg =>
    rw [RingDerivation.map_add, map_add, MulOpposite.unop_add, hf, hg, map_add,
      MulOpposite.unop_add, RingDerivation.map_add]
  | hmon n c => exact hmul _ _ (hCc c) (hpow n)

/-- `k[x; d][y; D]` is involutive for commutative `k` and `D` a coefficientwise derivation. -/
theorem P_163_of_coeffDeriv (hC : ∀ a, ∃ b, D (C d a) = C d b) (hX : D (X d) = 0) :
    DartLean.P_163 (DiffPoly D) :=
  P_163_of_anti D (invφ d) (antiHomSq_invφ d) (invφ_comm_of D hC hX)

end DiffPoly

namespace WeylK

open _root_.Polynomial

variable (K : Type u) [Field K]

/-- `∂_q` on `K[q]`. -/
noncomputable def dq : RingDerivation K[X] :=
  RingDerivation.ofDerivation (Polynomial.derivative' (R := K))

theorem dq_apply (p : K[X]) : dq K p = derivative p := rfl

/-- The first Weyl algebra `A₁(K) = K[q][p; ∂_q]`. -/
abbrev A1 : Type u := DiffPoly (dq K)

/-- The nonzero `∂_q`-stable ideals of `K[q]` are `⊤` (characteristic `0`). -/
theorem dq_stable [CharZero K] (J : Ideal K[X]) (hJ : J ≠ ⊥) (hd : ∀ a ∈ J, dq K a ∈ J) :
    J = ⊤ := by
  classical
  have hex : ∃ n, ∃ g ∈ J, g ≠ 0 ∧ g.natDegree = n := by
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    exact ⟨_, g, hg, hg0, rfl⟩
  obtain ⟨g, hgJ, hg0, hgn⟩ := Nat.find_spec hex
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hpos
  · rw [h0] at hgn
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hgn
    have hc : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hgC, hc, map_zero])
    exact Ideal.eq_top_of_isUnit_mem J hgJ (hgC ▸ isUnit_C.mpr (Ne.isUnit hc))
  · exfalso
    have hdeg : g.natDegree ≠ 0 := hgn ▸ hpos
    have hlt := natDegree_derivative_lt hdeg
    have hmin := Nat.find_min' hex ⟨derivative g, hd g hgJ, derivative_ne_zero.mpr hdeg, rfl⟩
    omega

theorem isSimpleRing [CharZero K] : IsSimpleRing (A1 K) :=
  DiffPoly.isSimpleRing_of_comm (dq K) ⟨X, by rw [dq_apply, derivative_X]; exact one_ne_zero⟩
    (dq_stable K)

variable {K}

/-- A `RingDerivation` of a field as a Mathlib `ℤ`-derivation. -/
noncomputable def toDer (δ : RingDerivation K) : Derivation ℤ K K :=
  Derivation.mk' δ.toAddMonoidHom.toIntLinearMap fun a b => by
    change δ (a * b) = a • δ b + b • δ a
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (δ a), add_comm]

/-- `δ` on the coefficients of `K[q]`. -/
noncomputable def polyD (δ : RingDerivation K) : RingDerivation K[X] :=
  RingDerivation.ofDerivation (PolynomialModule.equivPolynomialSelf.compDer (toDer δ).mapCoeffs)

theorem coeff_polyD (δ : RingDerivation K) (p : K[X]) (i : ℕ) :
    (polyD δ p).coeff i = δ (p.coeff i) := rfl

theorem polyD_C (δ : RingDerivation K) (c : K) : polyD δ (C c) = C (δ c) := by
  ext i
  rw [coeff_polyD, coeff_C, coeff_C]
  split_ifs <;> simp

theorem dq_polyD (δ : RingDerivation K) (p : K[X]) : dq K (polyD δ p) = polyD δ (dq K p) := by
  ext i
  rw [dq_apply, dq_apply, coeff_derivative, coeff_polyD, coeff_polyD, coeff_derivative,
    δ.leibniz, show ((i : K) + 1) = ((i + 1 : ℕ) : K) by push_cast; ring, δ.map_natCast,
    mul_zero, add_zero]

/-- `δ` extended to `A₁(K)`: coefficientwise on `K[q]`, and `p ↦ 0`. -/
noncomputable def weylD (δ : RingDerivation K) : RingDerivation (A1 K) :=
  DiffPoly.coeffRingDeriv (polyD δ) (dq_polyD δ)

theorem weylD_C (δ : RingDerivation K) (a : K[X]) :
    weylD δ (DiffPoly.C (dq K) a) = DiffPoly.C (dq K) (polyD δ a) :=
  DiffPoly.coeffRingDeriv_C _ _ a

theorem weylD_X (δ : RingDerivation K) : weylD δ (DiffPoly.X (dq K)) = 0 :=
  DiffPoly.coeffRingDeriv_X _ _

/-- A constant `c ∈ K` is central in `A₁(K)`. -/
theorem C_C_central (c : K) (y : A1 K) :
    y * DiffPoly.C (dq K) (C c) = DiffPoly.C (dq K) (C c) * y := by
  have hX : Commute (DiffPoly.X (dq K)) (DiffPoly.C (dq K) (C c)) := by
    rw [Commute, SemiconjBy, DiffPoly.X_mul_C, dq_apply, derivative_C, map_zero, add_zero]
  induction y using DiffPoly.induction_on' with
  | h0 => rw [zero_mul, mul_zero]
  | hadd f g hf hg => rw [add_mul, mul_add, hf, hg]
  | hmon n a =>
    rw [mul_assoc, (hX.pow_left n).eq, ← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc]

/-- `weylD δ` is not inner as soon as `δ ≠ 0`: it moves a central element. -/
theorem not_isInner_weylD (δ : RingDerivation K) {c : K} (hc : δ c ≠ 0) :
    ¬ (weylD δ).IsInner := by
  rintro ⟨e, he⟩
  have h := he (DiffPoly.C (dq K) (C c))
  rw [weylD_C, polyD_C, ← C_C_central c e, sub_self] at h
  have h1 : (C (δ c) : K[X]) = C 0 := DiffPoly.C_injective _ (by rw [h, map_zero, map_zero])
  exact hc (C_injective h1)

/-- `A₁(K)[x; weylD δ]` is involutive. -/
theorem P_163_weylD (δ : RingDerivation K) : DartLean.P_163 (DiffPoly (weylD δ)) :=
  DiffPoly.P_163_of_coeffDeriv (weylD δ) (fun a => ⟨_, weylD_C δ a⟩) (weylD_X δ)

/-- `A₁(K)[x; weylD δ]` is **not left Bezout**: `R p + R x` is not principal. -/
theorem not_isBezout_weylD (δ : RingDerivation K) : ¬ IsBezout (DiffPoly (weylD δ)) := by
  have : NoZeroDivisors (A1 K) := DiffPoly.noZeroDivisors
  exact DiffPoly.not_isBezout_of DiffPoly.X_ne_zero (weylD_X δ) DiffPoly.mul_X_ne_one

end WeylK

end DartLean
