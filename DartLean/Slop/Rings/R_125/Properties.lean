module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.Rings.R_66.Properties
public import DartLean.Slop.OreExtension.DifferentialPolynomialCommField
public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_64.Def

@[expose] public section

/-! # Ring properties of the second Weyl algebra -/

namespace DartLean

open Polynomial

namespace R_125

private theorem stableIdeal_eq_top (J : TwoSidedIdeal R_66[X]) (hJ : J ≠ ⊥)
    (hd : ∀ a ∈ J, derivative a ∈ J) : J = ⊤ := by
  classical
  have : IsDomain R_66 := R_66_isDomain
  have : CharZero R_66 := charZero_of_injective_ringHom (R := ℚ)
    (algebraMap ℚ R_66 |>.injective)
  obtain ⟨x, hxJ, hx0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hJ)
  have hx0' : x ≠ 0 := fun h => hx0 (h ▸ TwoSidedIdeal.zero_mem _)
  have hex : ∃ n, ∃ g ∈ J, g ≠ 0 ∧ g.natDegree = n := ⟨_, x, hxJ, hx0', rfl⟩
  obtain ⟨g, hgJ, hg0, hgn⟩ := Nat.find_spec hex
  by_cases hn : Nat.find hex = 0
  · have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (hgn.trans hn)
    let I := J.comap (C : R_66 →+* R_66[X])
    have hc : g.coeff 0 ∈ I := (TwoSidedIdeal.mem_comap (f := C)).mpr (by rw [← hgC]; exact hgJ)
    have hc0 : g.coeff 0 ≠ 0 := fun h => hg0 (by rw [hgC, h, map_zero])
    have hI : I ≠ ⊥ := fun h => hc0 (by simpa [h] using hc)
    have : IsSimpleRing R_66 := R_66_isSimpleRing
    have hit : I = ⊤ := (eq_bot_or_eq_top I).resolve_left hI
    rw [← J.one_mem_iff]
    have hi : 1 ∈ I := by rw [hit]; trivial
    simpa using (TwoSidedIdeal.mem_comap (f := C)).mp hi
  · have hn' : g.natDegree ≠ 0 := hgn ▸ hn
    obtain ⟨m, hm⟩ : ∃ m, g.natDegree = m + 1 := ⟨g.natDegree - 1, by omega⟩
    have hd0 : Polynomial.derivative g ≠ 0 := by
      intro h
      have hh := coeff_derivative g m
      rw [h, coeff_zero, ← hm] at hh
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg0)
        (Nat.cast_add_one_ne_zero m) hh.symm
    have hm' := Nat.find_min' hex ⟨Polynomial.derivative g, hd g hgJ, hd0, rfl⟩
    have := natDegree_derivative_lt hn'
    omega

/-- Apply the first pair's involution to the coefficients of a polynomial in the second variable. -/
noncomputable def polyOp : R_66[X] →+* (R_66[X])ᵐᵒᵖ :=
  eval₂RingHom' ((RingHom.op (C : R_66 →+* R_66[X])).comp R_66.opHom.toRingHom)
    (MulOpposite.op X) fun _ => MulOpposite.unop_injective (commute_X _).eq

theorem polyOp_C (a : R_66) : polyOp (C a) = MulOpposite.op (C (R_66.opHom a).unop) :=
  eval₂_C _ _

private theorem polyOp_X : polyOp X = MulOpposite.op X := eval₂_X _ _

private theorem polyOp_monomial (n : ℕ) (a : R_66) :
    (polyOp (monomial n a)).unop = monomial n (R_66.opHom a).unop := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polyOp_C, polyOp_X,
    MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op, MulOpposite.unop_op,
    (commute_X _).pow_left n |>.eq, C_mul_X_pow_eq_monomial]

theorem polyOp_sq : antiHomSq polyOp = RingHom.id _ := by
  apply RingHom.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [antiHomSq_apply, polyOp_monomial, polyOp_monomial]
    change monomial n (R_66.opInv (R_66.opHom a)) = monomial n a
    congr 1
    exact DFunLike.congr_fun R_66.opInv_comp_opHom a

theorem polyOp_derivative (a : R_66[X]) :
    (polyOp (derivative a)).unop = derivative (polyOp a).unop := by
  change (polyOp (Polynomial.derivative a)).unop = Polynomial.derivative (polyOp a).unop
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MulOpposite.unop_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial, polyOp_monomial, polyOp_monomial, derivative_monomial]
    simp [Nat.cast_comm]

end R_125

open R_125 in
/-- The second Weyl algebra is simple. -/
@[dart_ring_property]
theorem P_3_R_125 : P_3 R_125 := by
  have : IsDomain R_66 := R_66_isDomain
  have : CharZero R_66 := charZero_of_injective_ringHom (R := ℚ)
    (algebraMap ℚ R_66 |>.injective)
  have : CharZero (R_66[X]) := charZero_of_injective_ringHom (f := C) C_injective
  exact DiffPoly.isSimpleRing_of_central R_125.derivative X
    (fun p => (commute_X p).symm.eq)
    (by change Polynomial.derivative X ≠ 0; rw [derivative_X]; exact one_ne_zero)
    stableIdeal_eq_top

open R_125 in
/-- The coefficient involution fixes the second variable and negates its differential operator. -/
@[dart_ring_property]
theorem P_163_R_125 : P_163 R_125 :=
  DiffPoly.P_163_of_anti derivative polyOp polyOp_sq polyOp_derivative

/-- The second Weyl algebra is left Ore. -/
@[dart_ring_property]
theorem P_69_left_R_125 : P_69.left R_125 := ⟨inferInstance, ⟨inferInstance⟩⟩

/-- The second Weyl algebra is right Noetherian by the involution. -/
@[dart_ring_property]
theorem P_64_right_R_125 : P_64.right R_125 := by
  obtain ⟨star⟩ := P_163_R_125
  let := star
  exact P_64.well_defined (starRingEquiv (R := R_125)) R_125.leftNoetherian

/-- The second Weyl algebra is countable by its finite coefficient support. -/
@[dart_ring_property]
theorem P_149_R_125 : P_149 R_125 := by
  change Countable R_125
  have : Countable R_66 := P_149_R_66
  have : Countable (R_66[X]) := Function.Injective.countable
    (f := fun p : R_66[X] => (show AddMonoidAlgebra R_66 ℕ from p).coeff) (by
      intro a b h
      exact AddMonoidAlgebra.ext h)
  exact (inferInstance : Countable (ℕ →₀ R_66[X]))

end DartLean
