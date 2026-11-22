module

public import DartLean.Slop.Rings.R_148.Coeff
public import DartLean.Slop.Rings.R_158.P_157

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000148` is not left UGP (`PROP_000157`)

In `R = T[Y; σ]` put
`b = x₋₁x₀ + x₋₂x₂ Y²`, `a = (1 + x₁) b` and `s = 1 − x₁ + x₋₂x₁ Y²`.  Then `s a = b`
(using `x₋₁x₀x₁ = x₁x₂x₃ = x₋₂x₁x₄ = 0`), so `R a = R b`.  If `a = U b` with `U` a unit, the
constant coefficient `π(U)` is a unit of `T`, hence a rational constant (`eq_cst_of_isUnit`), and
comparing the `x₋₁x₀`-coefficients of `π(a) = π(U) π(b)` gives `π(U) = 1`.  So `l = (1 + x₁) − U`
has `l b = 0` and `l₀ = x₁`.  The `Y²`-coefficient of `l b` is `l₂ x₁x₂ + x₁x₋₂x₂ = 0`, so the
`x₋₂`-coefficient of `l₂` is `−1`; the `Y⁴`-coefficient is `l₄ x₃x₄ + l₂ x₀x₄ = 0`, whose
`x₋₂x₀x₄`-coefficient (`{-2, 0, 4}` is progression-free) is the `x₋₂`-coefficient of `l₂` —
a contradiction. -/

namespace R_148

local notation "φ" => ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)

theorem x_ap (z a : ℤ) (ha : 0 < a) :
    R_158.x z * R_158.x (z + a) * R_158.x (z + 2 * a) = 0 := by
  rw [R_158.x, R_158.x, R_158.x, ← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (R_158Ideal_gen z a ha)

/-- **The units of `T` are the nonzero rational constants.** -/
theorem eq_cst_of_isUnit {t : R_158} (ht : IsUnit t) : t = R_158.cst (constantCoeffQuot t) := by
  obtain ⟨u, rfl⟩ := ht
  refine R_158.eq_of_forall_piS fun V hV => ?_
  rw [R_158.piS_cst]
  have h1 : R_158.piS V hV ↑u * R_158.piS V hV ↑u⁻¹ = 1 := by
    rw [← map_mul, u.mul_inv, map_one]
  obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced (P := R_158.piS V hV ↑u)).mp
    (IsUnit.of_mul_eq_one _ h1)
  have hr' : r = constantCoeffQuot ↑u := by
    have := R_158.constantCoeff_piS V hV ↑u
    rw [hr, constantCoeff_C] at this
    exact this
  rw [hr, hr']

/-! ### The elements `a`, `b`, `s` -/

/-- `b = x₋₁x₀ + x₋₂x₂ Y²`. -/
noncomputable def ugpB : SkewPolynomial R_158 :=
  SkewPolynomial.monomial 0 (R_158.x (-1) * R_158.x 0) +
    SkewPolynomial.monomial 2 (R_158.x (-2) * R_158.x 2)

/-- `1 + x₁`. -/
noncomputable def ugpU : R_158 := 1 + R_158.x 1

/-- `a = (1 + x₁) b`. -/
noncomputable def ugpA : SkewPolynomial R_158 := SkewPolynomial.C ugpU * ugpB

/-- `s = 1 − x₁ + x₋₂x₁ Y²`. -/
noncomputable def ugpS : SkewPolynomial R_158 :=
  SkewPolynomial.monomial 0 (1 - R_158.x 1) + SkewPolynomial.monomial 2 (R_158.x (-2) * R_158.x 1)

theorem ugpS_mul_ugpA : ugpS * ugpA = ugpB := by
  have h1 : R_158.x (-1) * R_158.x 0 * R_158.x 1 = 0 := by simpa using x_ap (-1) 1 one_pos
  have h2 : R_158.x 1 * R_158.x 2 * R_158.x 3 = 0 := by simpa using x_ap 1 1 one_pos
  have h3 : R_158.x (-2) * R_158.x 1 * R_158.x 4 = 0 := by simpa using x_ap (-2) 3 (by norm_num)
  have e0 : (1 - R_158.x 1) * ((1 + R_158.x 1) * (R_158.x (-1) * R_158.x 0))
      = R_158.x (-1) * R_158.x 0 := by
    linear_combination (-R_158.x 1) * h1
  have e2 : (1 - R_158.x 1) * ((1 + R_158.x 1) * (R_158.x (-2) * R_158.x 2)) +
      R_158.x (-2) * R_158.x 1 * φ^[2] ((1 + R_158.x 1) * (R_158.x (-1) * R_158.x 0))
      = R_158.x (-2) * R_158.x 2 := by
    rw [← RingHom.coe_pow, map_mul, map_mul, map_add, map_one, RingHom.coe_pow, phi_iter_x,
      phi_iter_x, phi_iter_x]
    simp only [Nat.cast_ofNat, Int.reduceAdd]
    linear_combination (R_158.x (-2) * R_158.x 1) * h2
  have e4 : R_158.x (-2) * R_158.x 1 * φ^[2] ((1 + R_158.x 1) * (R_158.x (-2) * R_158.x 2))
      = 0 := by
    rw [← RingHom.coe_pow, map_mul, map_mul, map_add, map_one, RingHom.coe_pow, phi_iter_x,
      phi_iter_x, phi_iter_x]
    simp only [Nat.cast_ofNat, Int.reduceAdd]
    linear_combination (R_158.x 0 + R_158.x 3 * R_158.x 0) * h3
  rw [ugpS, ugpA, ugpB, ugpU, mul_add, SkewPolynomial.C_mul_monomial,
    SkewPolynomial.C_mul_monomial, add_mul, mul_add, mul_add,
    SkewPolynomial.monomial_mul_monomial, SkewPolynomial.monomial_mul_monomial,
    SkewPolynomial.monomial_mul_monomial, SkewPolynomial.monomial_mul_monomial]
  simp only [Function.iterate_zero, id_eq, Nat.zero_add, Nat.add_zero]
  rw [e0, e4, SkewPolynomial.monomial_zero_right, add_zero, add_assoc,
    ← SkewPolynomial.monomial_add, e2]

end R_148

local notation "φ" => ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)

open R_148 in
/-- **`RING_000148` is not left UGP** (`PROP_000157`, `lacks:2`). -/
@[dart_ring_property]
theorem not_P_157_left_R_148 : ¬ P_157.left R_148 := by
  intro hP
  have hset : {y : SkewPolynomial R_158 | ∃ r, y = r * ugpA} =
      {y : SkewPolynomial R_158 | ∃ r, y = r * ugpB} := by
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * SkewPolynomial.C ugpU, by rw [ugpA, mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * ugpS, by rw [mul_assoc, ugpS_mul_ugpA]⟩
  obtain ⟨U, hU, haU⟩ : ∃ U : SkewPolynomial R_158, IsUnit U ∧ ugpA = U * ugpB :=
    hP ugpA ugpB hset
  -- the constant coefficient of `U` is `1`
  set π := DartLean.SkewPolynomial.constantCoeffHom (R := R_158)
  have hπU := eq_cst_of_isUnit (hU.map π)
  have hπb : π ugpB = R_158.x (-1) * R_158.x 0 := by
    rw [DartLean.SkewPolynomial.constantCoeffHom_apply, ugpB, SkewPolynomial.coeff_add,
      SkewPolynomial.coeff_monomial, SkewPolynomial.coeff_monomial]
    simp
  have hπa : π ugpA = ugpU * (R_158.x (-1) * R_158.x 0) := by
    rw [ugpA, map_mul, hπb, DartLean.SkewPolynomial.constantCoeffHom_apply,
      SkewPolynomial.coeff_C_zero]
  have hv_mono : R_158.x (-1) * R_158.x 0 = monoT (Finsupp.single (-1) 1 + Finsupp.single 0 1) := by
    rw [monoT_add]; rfl
  have hpf0 : ProgFree (Finsupp.single (-1) 1 + Finsupp.single 0 1 : ℤ →₀ ℕ) := by
    refine progFree_of_support {-1, 0} (fun i hi => ?_) (fun z a ha => ?_)
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs at hi <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  have hc : constantCoeffQuot (π U) = 1 := by
    have e := congrArg π haU
    rw [map_mul, hπa, hπb, hπU, hv_mono] at e
    have e' := congrArg (cT (Finsupp.single (-1) 1 + Finsupp.single 0 1)) e
    simp only [cT_mul_monoT hpf0, le_refl, ite_true, tsub_self, cT_zero_eq] at e'
    have hcu : constantCoeffQuot ugpU = 1 := by simp [ugpU, R_158.x]
    rw [hcu, R_158.cst, constantCoeffQuot_mk, constantCoeff_C] at e'
    exact e'.symm
  have hπU1 : π U = 1 := by
    rw [hπU, hc, R_158.cst, MvPolynomial.C_1, map_one]
  -- `l = (1 + x₁) − U` kills `b` and has `l₀ = x₁`
  set l := SkewPolynomial.C ugpU - U with hl
  have hlb : l * ugpB = 0 := by rw [hl, sub_mul, ← ugpA, haU, sub_self]
  have hl0 : l.coeff 0 = R_158.x 1 := by
    have : π l = R_158.x 1 := by
      rw [hl, map_sub, hπU1, DartLean.SkewPolynomial.constantCoeffHom_apply,
        SkewPolynomial.coeff_C_zero, ugpU, add_sub_cancel_left]
    simpa [π] using this
  have hbsplit : ∀ n : ℕ, (l * ugpB).coeff (n + 2) =
      l.coeff (n + 2) * φ^[n + 2] (R_158.x (-1) * R_158.x 0) +
        l.coeff n * φ^[n] (R_158.x (-2) * R_158.x 2) := by
    intro n
    rw [ugpB, mul_add, SkewPolynomial.coeff_add, SkewPolynomial.monomial_zero_left, coeff_mul_C,
      coeff_mul_monomial_add]
  have E2 := hbsplit 0
  have E4 := hbsplit 2
  rw [hlb, SkewPolynomial.coeff_zero, phi_iter_xx, phi_iter_xx] at E2 E4
  rw [hl0] at E2
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.zero_add, Nat.reduceAdd, Int.reduceAdd,
    add_zero] at E2 E4
  -- coefficient extraction
  set γ2 : ℤ →₀ ℕ := Finsupp.single (-2) 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  set γ4 : ℤ →₀ ℕ := Finsupp.single (-2) 1 + Finsupp.single 0 1 + Finsupp.single 4 1
  have pf2 : ProgFree γ2 := by
    refine progFree_of_support {-2, 1, 2} (fun i hi => ?_) (fun z a ha => ?_)
    · simp only [γ2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs at hi <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  have pf4 : ProgFree γ4 := by
    refine progFree_of_support {-2, 0, 4} (fun i hi => ?_) (fun z a ha => ?_)
    · simp only [γ4, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      split_ifs at hi <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  have le2 : Finsupp.single 1 1 + Finsupp.single 2 1 ≤ γ2 := by
    intro i
    simp only [γ2, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have sub2 : γ2 - (Finsupp.single 1 1 + Finsupp.single 2 1) = Finsupp.single (-2) 1 := by
    ext i
    simp only [γ2, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply]
    split_ifs <;> omega
  have le4 : Finsupp.single 0 1 + Finsupp.single 4 1 ≤ γ4 := by
    intro i
    simp only [γ4, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have sub4 : γ4 - (Finsupp.single 0 1 + Finsupp.single 4 1) = Finsupp.single (-2) 1 := by
    ext i
    simp only [γ4, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply]
    split_ifs <;> omega
  have nle4 : ¬ Finsupp.single 3 1 + Finsupp.single 4 1 ≤ γ4 := by
    intro h
    have := h 3
    simp only [γ4, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at this
    norm_num at this
  have hm2 : R_158.x 1 * (R_158.x (-2) * R_158.x 2) = monoT γ2 := by
    rw [x_eq_monoT, x_eq_monoT, x_eq_monoT, ← monoT_add, ← monoT_add]
    congr 1
    simp only [γ2]
    abel
  rw [hm2, x_eq_monoT 1, x_eq_monoT 2, ← monoT_add] at E2
  rw [x_eq_monoT 3, x_eq_monoT 4, x_eq_monoT 0, ← monoT_add, ← monoT_add] at E4
  have C2 := congrArg (cT γ2) E2
  have C4 := congrArg (cT γ4) E4
  rw [cT_zero, cT_add, cT_mul_monoT pf2, ite_eq_left le2, sub2, cT_monoT pf2, ite_eq_left rfl] at C2
  rw [cT_zero, cT_add, cT_mul_monoT pf4, ite_eq_right nle4, cT_mul_monoT pf4, ite_eq_left le4, sub4,
    zero_add] at C4
  rw [← C4, zero_add] at C2
  exact one_ne_zero C2.symm

end DartLean
