module

public import DartLean.Slop.Rings.R_148.Properties
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_158.Dimension
public import DartLean.Slop.Dimension.WeakGlobalDimRetract

@[expose] public section

/-!
# Dimensions of `R_148 = T[Y; σ]` (`T = R_158`)

Cardinality, classical Krull dimension and (weak) global dimension.
-/

namespace DartLean

/-! ## Weak global dimension of `R_148 = T[Y; σ]` (`T = R_158`)

`T` is a ring retract of `R = T[Y; σ]` (inclusion of constants `C`, constant coefficient `ε`),
and `R` is free on the powers `Yⁿ` both as a left `T`-module (`C t * p` scales coefficients) and
as a right `T`-module (`p * C t` twists the `n`-th coefficient by `σⁿ`, an automorphism).  So
`WeakGlobalDimRetract.weakGlobalDim_le_of_retract` gives `weakGlobalDim T ≤ weakGlobalDim R` and,
for `Rᵐᵒᵖ` (via `T ≅ Tᵐᵒᵖ`, `T` commutative), `weakGlobalDim T ≤ weakGlobalDim Rᵐᵒᵖ`; with
`weakGlobalDim R_158 = ⊤` both are `⊤`.
-/

namespace R_148

open WeakGlobalDimRetract

/-- The inclusion of constants `T → R`. -/
noncomputable abbrev incl : R_158 →+* R_148 := SkewPolynomial.CRingHom

/-- The constant-coefficient retraction `R → T`. -/
noncomputable abbrev retr : R_148 →+* R_158 := DartLean.SkewPolynomial.constantCoeffHom

theorem retr_incl (t : R_158) : retr (incl t) = t := SkewPolynomial.coeff_C_zero

/-- Every skew polynomial is the sum of its monomials over its support. -/
theorem eq_sum_monomial (p : SkewPolynomial R_158) :
    p = ∑ n ∈ p.support, SkewPolynomial.monomial n (p.coeff n) := by
  conv_lhs => rw [← SkewPolynomial.sum_monomial p]
  rw [SkewPolynomial.sum_def]

/-- **`R` is a flat left `T`-module** (free on the `Yⁿ`). -/
theorem isFlat_left :
    IsFlat R_158 ((ModuleCat.restrictScalars incl).obj (ModuleCat.of R_148 R_148)) := by
  let M := (ModuleCat.restrictScalars incl).obj (ModuleCat.of R_148 R_148)
  let π : ℕ → M →ₗ[R_158] R_158 := fun n ↦
    { toFun := fun p ↦ SkewPolynomial.coeff (show SkewPolynomial R_158 from p) n
      map_add' := fun p q ↦ SkewPolynomial.coeff_add _ _ n
      map_smul' := fun t p ↦ coeff_C_mul t _ n }
  refine @isFlat_of_coords _ _ M _ _ ℕ π (fun n ↦ (show R_148 from SkewPolynomial.monomial n 1))
    (fun p ↦ SkewPolynomial.support (show SkewPolynomial R_158 from p))
    (fun p n hn ↦ SkewPolynomial.notMem_support_iff.mp hn) (fun p ↦ ?_)
  change (show SkewPolynomial R_158 from p) = ∑ n ∈ SkewPolynomial.support _,
    SkewPolynomial.C (SkewPolynomial.coeff _ n) * SkewPolynomial.monomial n 1
  conv_lhs => rw [eq_sum_monomial (show SkewPolynomial R_158 from p)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [SkewPolynomial.C_mul_monomial, mul_one]

/-- `σ⁻ⁿ`, the inverse of the `n`-th iterate of the twist. -/
noncomputable def phiInv (n : ℕ) : R_158 →+* R_158 := (R_158Shift.symm : R_158 →+* R_158) ^ n

theorem phi_iterate_phiInv (n : ℕ) (t : R_158) :
    ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] (phiInv n t) = t := by
  have hφ : ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158) = R_158Shift :=
    funext phi_apply
  rw [hφ, phiInv, RingHom.coe_pow]
  exact Function.LeftInverse.iterate (fun x ↦ R_158Shift.apply_symm_apply x) n t

/-- The inclusion of constants into `Rᵐᵒᵖ` (a ring map since `T` is commutative). -/
noncomputable abbrev inclOp : R_158 →+* R_148ᵐᵒᵖ :=
  (RingHom.op incl).comp (RingEquiv.toOpposite R_158).toRingHom

/-- The constant-coefficient retraction `Rᵐᵒᵖ → T`. -/
noncomputable abbrev retrOp : R_148ᵐᵒᵖ →+* R_158 :=
  (RingEquiv.toOpposite R_158).symm.toRingHom.comp (RingHom.op retr)

theorem retrOp_inclOp (t : R_158) : retrOp (inclOp t) = t := SkewPolynomial.coeff_C_zero

/-- **`R` is a flat right `T`-module** (free on the `Yⁿ`; the coordinates are twisted by
`σ⁻ⁿ`). -/
theorem isFlat_right :
    IsFlat R_158 ((ModuleCat.restrictScalars inclOp).obj (ModuleCat.of R_148ᵐᵒᵖ R_148ᵐᵒᵖ)) := by
  let M := (ModuleCat.restrictScalars inclOp).obj (ModuleCat.of R_148ᵐᵒᵖ R_148ᵐᵒᵖ)
  let un : M → SkewPolynomial R_158 := fun p ↦ MulOpposite.unop (show R_148ᵐᵒᵖ from p)
  let π : ℕ → M →ₗ[R_158] R_158 := fun n ↦
    { toFun := fun p ↦ phiInv n (SkewPolynomial.coeff (un p) n)
      map_add' := fun p q ↦ by
        change phiInv n (SkewPolynomial.coeff (un p + un q) n) = _
        rw [SkewPolynomial.coeff_add, map_add]
      map_smul' := fun t p ↦ by
        change phiInv n (SkewPolynomial.coeff (un p * SkewPolynomial.C t) n) = t * _
        rw [coeff_mul_C, map_mul, mul_comm]
        congr 1
        apply phi_iterate_injective n
        rw [phi_iterate_phiInv] }
  refine @isFlat_of_coords _ _ M _ _ ℕ π (fun n ↦ (show R_148ᵐᵒᵖ from MulOpposite.op
      (SkewPolynomial.X ^ n : SkewPolynomial R_158)))
    (fun p ↦ SkewPolynomial.support (un p))
    (fun p n hn ↦ by
      change phiInv n (SkewPolynomial.coeff (un p) n) = 0
      rw [SkewPolynomial.notMem_support_iff.mp hn, map_zero]) (fun p ↦ ?_)
  apply MulOpposite.unop_injective
  change un p = MulOpposite.unop (∑ n ∈ SkewPolynomial.support (un p),
    MulOpposite.op (SkewPolynomial.X ^ n * SkewPolynomial.C (phiInv n (SkewPolynomial.coeff (un p) n))))
  rw [Finset.unop_sum]
  conv_lhs => rw [eq_sum_monomial (un p)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MulOpposite.unop_op, ← SkewPolynomial.monomial_zero_left,
    SkewPolynomial.X_pow_mul_monomial, zero_add, phi_iterate_phiInv]

/-- **`weakGlobalDim R_148ᵐᵒᵖ = ⊤`** (right weak global dimension). -/
theorem weakGlobalDim_op_eq_top : weakGlobalDim R_148ᵐᵒᵖ = ⊤ := by
  have h := weakGlobalDim_le_of_retract inclOp retrOp retrOp_inclOp isFlat_right
  rw [R_158_weakGlobalDim_eq] at h
  exact top_le_iff.mp h

end R_148

/-- **`#R_148 = ℵ₀`** (DART `DIM_000003`): countable and not finite. -/
@[dart_ring_fact]
theorem R_148_card_eq : Cardinal.mk R_148 = Cardinal.aleph0 := by
  have : Countable R_148 := P_149_R_148
  exact mk_eq_aleph0_of_not_finite not_P_43_R_148

/-- **`DIM_000001` for `RING_000148`: classical Krull dimension `∞`.**  The constant-coefficient
map `T[x; σ] ↠ T = R_158` (killing the two-sided ideal `xR = Rx`) is a surjective ring
homomorphism, so primes of `R_158` pull back to a chain of primes of `R_148` of the same length,
and `R_158` (commutative) has Krull dimension `∞`. -/
@[dart_ring_fact]
theorem R_148_krullDim_eq : ringClassicalKrullDim R_148 = ⊤ := by
  have h := ringClassicalKrullDim_le_of_surjective
    (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) R_148.constantCoeffHom_surjective
  rw [ringClassicalKrullDim_eq_ringKrullDim, ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_158_krullDim_eq)] at h
  exact top_le_iff.mp h

/-- **`DIM_000005` for `RING_000148`: weak global dimension `∞`.**  `T = R_158` is a ring retract
of `R = T[x; σ]` (constants / constant coefficient) and `R` is a free left `T`-module, so
`∞ = weakGlobalDim T ≤ weakGlobalDim R` (`WeakGlobalDimRetract.weakGlobalDim_le_of_retract`). -/
@[dart_ring_fact]
theorem R_148_weakGlobalDim_eq : weakGlobalDim R_148 = ⊤ := by
  have h := WeakGlobalDimRetract.weakGlobalDim_le_of_retract R_148.incl R_148.retr
    R_148.retr_incl R_148.isFlat_left
  rw [R_158_weakGlobalDim_eq] at h
  exact top_le_iff.mp h

/-- **`DIM_000004` (left) for `RING_000148`: global dimension `∞`** (`≥` the weak one). -/
@[dart_ring_fact]
theorem R_148_globalDimension_eq : globalDimension.{0} R_148 = ⊤ :=
  top_le_iff.mp (R_148_weakGlobalDim_eq ▸ weakGlobalDim_le_globalDimension R_148)

/-- **`DIM_000004` (right) for `RING_000148`: right global dimension `∞`**: `R` is also a free
right `T`-module, so the right weak global dimension is `∞` too. -/
@[dart_ring_fact]
theorem R_148_globalDimension_op_eq : globalDimension.{0} R_148ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp (R_148.weakGlobalDim_op_eq_top ▸ weakGlobalDim_le_globalDimension R_148ᵐᵒᵖ)

end DartLean
