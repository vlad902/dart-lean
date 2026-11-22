module

public import DartLean.Slop.Rings.R_148.Def
public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.OreExtension.SkewPolynomialConstantCoeff

@[expose] public section

namespace DartLean

open MvPolynomial Multiplicative

/-! # Shared infrastructure for `RING_000148`, Ram's Ore extension ring `R = T[x; σ]`

Three groups of facts, all used by several of the `P_*` files for this ring.

* **Coefficient formulas.** `R_148 = SkewPolynomial R_158` with `Y · t = σ(t) · Y`, so a
  *constant* on the left just scales coefficients (`coeff_C_mul`) while a constant on the right
  twists them (`coeff_mul_C`).  Both are immediate from `DartLean.SkewPolynomial.coeff_mul`.
* **The twist is the shift.** `SkewPolynomial.φ` for this action is literally `R_158Shift`
  (`phi_apply`); in particular it is injective, which the degree layer needs everywhere.
* **Quotients.** For any `ℚ`-algebra `A` and any assignment `v : ℤ → A` killing one variable of
  every three-term arithmetic progression, `aeval v` kills `R_158Ideal` and so descends to
  `R_158`.  Composing with the constant-coefficient map `R_148 ↠ R_158` exhibits DART's quotients
  `ℚ[x₀]` and `ℚ[x₀, x₁]` of Ram's ring.  The *set* of indices used has to be progression-free,
  and `{0}`, `{0,1}` are, simply because three distinct integers never fit in a two-element
  set. -/

namespace R_148

/-! ### The twisting endomorphism -/

theorem phi_apply (t : R_158) : (SkewPolynomial.φ : R_158 →+* R_158) t = R_158Shift t := by
  change ((Multiplicative.ofAdd 1 : Multiplicative ℕ) • t) = _
  change (powersHom (RingAut R_158) R_158Shift (Multiplicative.ofAdd 1)) t = _
  simp

theorem phi_injective : Function.Injective (SkewPolynomial.φ : R_158 →+* R_158) := by
  intro a b hab
  rw [phi_apply, phi_apply] at hab
  exact R_158Shift.injective hab

theorem phi_iterate_injective (n : ℕ) :
    Function.Injective ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] :=
  phi_injective.iterate n

theorem phi_iterate_eq_zero_iff (n : ℕ) (t : R_158) :
    ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] t = 0 ↔ t = 0 := by
  have hz : ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] 0 = 0 :=
    Function.iterate_fixed (map_zero _) _
  constructor
  · intro h
    refine phi_iterate_injective n ?_
    rw [h, hz]
  · rintro rfl
    exact hz

/-! ### Coefficient formulas -/

/-- A constant on the **left** just scales every coefficient — no twist. -/
theorem coeff_C_mul (t : R_158) (f : SkewPolynomial R_158) (n : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C t * f) n = t * SkewPolynomial.coeff f n := by
  rw [show (SkewPolynomial.C t) = SkewPolynomial.monomial 0 t from rfl,
    DartLean.SkewPolynomial.coeff_monomial_mul]
  simp

/-- A constant on the **right** twists the `n`-th coefficient by `σⁿ`. -/
theorem coeff_mul_C (t : R_158) (f : SkewPolynomial R_158) (n : ℕ) :
    SkewPolynomial.coeff (f * SkewPolynomial.C t) n
      = SkewPolynomial.coeff f n
        * ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] t := by
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 0 := by
      rintro rfl
      have hin : i = n := by omega
      exact hne (by rw [hin])
    simp [SkewPolynomial.coeff_C, hj]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (n, 0))).mpr (by omega)) hmem

theorem leadingCoeff_X :
    DartLean.SkewPolynomial.leadingCoeff (SkewPolynomial.X : SkewPolynomial R_158) = 1 := by
  rw [DartLean.SkewPolynomial.leadingCoeff, DartLean.SkewPolynomial.natDegree_X]
  exact SkewPolynomial.coeff_X_one

/-- `Y` is left-regular: `f · Y = 0` forces `f = 0`. -/
theorem eq_zero_of_mul_X_eq_zero {f : SkewPolynomial R_158}
    (h : f * SkewPolynomial.X = 0) : f = 0 := by
  by_contra hf
  have hlc : DartLean.SkewPolynomial.leadingCoeff f ≠ 0 :=
    DartLean.SkewPolynomial.leadingCoeff_ne_zero hf
  have key := DartLean.SkewPolynomial.coeff_natDegree_add_mul f (SkewPolynomial.X)
  have hone : ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[
      DartLean.SkewPolynomial.natDegree f] 1 = 1 := Function.iterate_fixed (map_one _) _
  rw [h, SkewPolynomial.coeff_zero, leadingCoeff_X, hone, mul_one] at key
  exact hlc key.symm

/-- `Y` is right-regular: `Y · f = 0` forces `f = 0`. -/
theorem eq_zero_of_X_mul_eq_zero {f : SkewPolynomial R_158}
    (h : SkewPolynomial.X * f = 0) : f = 0 := by
  refine DartLean.SkewPolynomial.eq_zero_of_forall_coeff_eq_zero fun m => ?_
  have key := DartLean.SkewPolynomial.coeff_monomial_mul (R := R_158) 1 1 f (1 + m)
  rw [show (SkewPolynomial.monomial 1 (1 : R_158)) = SkewPolynomial.X from rfl, h] at key
  simp only [SkewPolynomial.coeff_zero, le_add_iff_nonneg_right, zero_le, ite_eq_left,
    one_mul] at key
  have h2 : (1 : ℕ) + m - 1 = m := by omega
  rw [h2] at key
  exact (phi_iterate_eq_zero_iff 1 _).mp key.symm

/-- `Y` is not a unit: it dies under the constant-coefficient map. -/
theorem not_isUnit_X : ¬ IsUnit (SkewPolynomial.X : SkewPolynomial R_158) := by
  intro hu
  have hmap := hu.map (DartLean.SkewPolynomial.constantCoeffHom (R := R_158))
  rw [DartLean.SkewPolynomial.constantCoeffHom_apply, SkewPolynomial.coeff_X_zero] at hmap
  exact not_isUnit_zero hmap

theorem constantCoeffHom_surjective :
    Function.Surjective (DartLean.SkewPolynomial.constantCoeffHom (R := R_158)) :=
  fun t => ⟨SkewPolynomial.C t, by
    rw [DartLean.SkewPolynomial.constantCoeffHom_apply, SkewPolynomial.coeff_C_zero]⟩

/-! ### Quotients of `T = R_158` -/

/-- If `v` kills one variable of every three-term arithmetic progression, `aeval v` kills
`R_158Ideal`. -/
theorem R_158Ideal_le_ker_aeval {A : Type*} [CommRing A] [Algebra ℚ A] (v : ℤ → A)
    (hv : ∀ z a : ℤ, 0 < a → v z = 0 ∨ v (z + a) = 0 ∨ v (z + 2 * a) = 0) :
    R_158Ideal ≤ RingHom.ker ((aeval v : MvPolynomial ℤ ℚ →ₐ[ℚ] A) : MvPolynomial ℤ ℚ →+* A) := by
  rw [R_158Ideal, Ideal.span_le]
  rintro _ ⟨g, ⟨z, a, ha, rfl⟩, rfl⟩
  have hmon : (monomial (Finsupp.single z 1 + Finsupp.single (z + a) 1 +
      Finsupp.single (z + 2 * a) 1) (1 : ℚ)) = X z * X (z + a) * X (z + 2 * a) := by
    simp [X, monomial_mul_monomial]
  rw [SetLike.mem_coe, RingHom.mem_ker]
  change (aeval v) ((monomial (Finsupp.single z 1 + Finsupp.single (z + a) 1 +
    Finsupp.single (z + 2 * a) 1)) (1 : ℚ)) = 0
  rw [hmon]
  simp only [map_mul, aeval_X]
  rcases hv z a ha with h | h | h <;> simp [h]

/-- The induced map on `T = R_158`. -/
noncomputable def lift {A : Type*} [CommRing A] [Algebra ℚ A] (v : ℤ → A)
    (hv : ∀ z a : ℤ, 0 < a → v z = 0 ∨ v (z + a) = 0 ∨ v (z + 2 * a) = 0) : R_158 →+* A :=
  Ideal.Quotient.lift R_158Ideal ((aeval v : MvPolynomial ℤ ℚ →ₐ[ℚ] A) : MvPolynomial ℤ ℚ →+* A)
    (fun _g hg => R_158Ideal_le_ker_aeval v hv hg)

@[simp] theorem lift_mk {A : Type*} [CommRing A] [Algebra ℚ A] (v : ℤ → A) (hv) (g : MvPolynomial ℤ ℚ) :
    lift v hv (R_158.mk g) = aeval v g := rfl

/-- Three distinct integers never all lie in a set that is progression-free, so any assignment
supported on such a set kills every generator. -/
theorem aeval_hyp_of_support {A : Type*} [Zero A] (w : ℤ → A) (S : Set ℤ)
    (hw : ∀ i, i ∉ S → w i = 0) (hS : ∀ z a : ℤ, 0 < a → ¬(z ∈ S ∧ z + a ∈ S ∧ z + 2 * a ∈ S))
    (z a : ℤ) (ha : 0 < a) : w z = 0 ∨ w (z + a) = 0 ∨ w (z + 2 * a) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  refine hS z a ha ⟨?_, ?_, ?_⟩ <;> by_contra hmem
  · exact h1 (hw _ hmem)
  · exact h2 (hw _ hmem)
  · exact h3 (hw _ hmem)


@[simp] theorem phi_iterate_zero (n : ℕ) :
    ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[n] 0 = 0 :=
  Function.iterate_fixed (map_zero _) _

/-- **Separating the variables of `T`.**  For each `j : ℤ` the assignment `x_j ↦ 1`,
`x_i ↦ 0` for `i ≠ j`, kills `I` (a three-term progression has three *distinct* indices, so it
cannot sit inside the singleton `{j}`) and hence gives a ring map `T → ℚ`. -/
noncomputable def sep (j : ℤ) : R_158 →+* ℚ :=
  lift (fun i => if i = j then (1 : ℚ) else 0)
    (by
      refine aeval_hyp_of_support _ {j} (fun i hi => ?_) ?_
      · simp only [Set.mem_singleton_iff] at hi
        simp [hi]
      · rintro z a ha ⟨h1, h2, h3⟩
        simp only [Set.mem_singleton_iff] at h1 h2 h3
        omega)

@[simp] theorem sep_x (j i : ℤ) : sep j (R_158.x i) = if i = j then 1 else 0 := by
  rw [R_158.x, sep, lift_mk, aeval_X]

/-- Distinct variables of `T` are distinct: they are separated by `sep`. -/
theorem x_ne_x {i j : ℤ} (h : i ≠ j) : R_158.x i ≠ R_158.x j := by
  intro hx
  have := congrArg (sep j) hx
  rw [sep_x, sep_x, ite_eq_right h, ite_eq_left rfl] at this
  exact zero_ne_one this

end R_148

end DartLean
