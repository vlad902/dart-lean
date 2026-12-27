module

public import DartLean.Slop.OreExtension.SkewPolynomialDomain
public import DartLean.Slop.TauCetiBridge.OreExtension
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.OreLocalization.OreSet
public import DartLean.Slop.Divisibility.PrincipalIdealOfLeftDiv

@[expose] public section

namespace DartLean

open Finset Multiplicative _root_.SkewPolynomial
open scoped nonZeroDivisors

/-! # A degree theory for `SkewPolynomial`

Mathlib's `Mathlib/Algebra/SkewPolynomial/Basic.lean` supplies no degree function at all, and
`DartLean/Slop/OreExtension/SkewPolynomialDomain.lean` deliberately works with *lowest* coefficients so as to
avoid one.  Bergman's Proposition 2 (`Rings/R_73/P_74.lean`) needs the genuine article: the
`Y`-degree of a product, and the left division algorithm that makes `D[Y; φ]` a left principal
ideal ring for a division ring `D`.

Everything is derived from a single computation, `coeff_monomial_mul`:

  `coeff (monomial k c * g) m = if k ≤ m then c * φ^[k] (coeff g (m - k)) else 0`,

which is `SkewPolynomial.coeff_mul` with the sum collapsed to one antidiagonal term.  Note that
left multiplication by `monomial k c` shifts indices by `k` and twists the coefficients of `g` by
`φ^k` — it does *not* twist `c`, which is why the leading coefficient of a product is
`leadingCoeff f * φ^[natDegree f] (leadingCoeff g)`.

`natDegree 0 = 0`, exactly as for `Polynomial`.

(`SkewPolynomial R` is a reducible abbreviation for `SkewMonoidAlgebra R (Multiplicative ℕ)`, so
dot notation such as `p.natDegree` does *not* resolve; everything below is written in prefix
form.) -/

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- The `Y`-degree of a skew polynomial, with the usual junk value `natDegree 0 = 0`. -/
def natDegree (p : SkewPolynomial R) : ℕ := (support p).sup id

/-- The coefficient of `p` in its top degree. -/
def leadingCoeff (p : SkewPolynomial R) : R := coeff p (natDegree p)

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem le_natDegree_of_ne_zero {p : SkewPolynomial R} {n : ℕ} (h : coeff p n ≠ 0) :
    n ≤ natDegree p :=
  Finset.le_sup (f := id) (mem_support_iff.mpr h)

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_eq_zero_of_natDegree_lt {p : SkewPolynomial R} {n : ℕ} (h : natDegree p < n) :
    coeff p n = 0 := by
  by_contra hc
  exact absurd (le_natDegree_of_ne_zero hc) (by omega)

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_mem_support {p : SkewPolynomial R} (hp : p ≠ 0) :
    natDegree p ∈ support p := by
  have hne : (support p).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact fun h => hp (support_eq_empty.mp h)
  have hmax : (support p).sup id = (support p).max' hne := by
    rw [Finset.max'_eq_sup', Finset.sup'_eq_sup]
  change (support p).sup id ∈ support p
  rw [hmax]
  exact (support p).max'_mem hne

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem leadingCoeff_ne_zero {p : SkewPolynomial R} (hp : p ≠ 0) : leadingCoeff p ≠ 0 :=
  mem_support_iff.mp (natDegree_mem_support hp)

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem ne_zero_of_leadingCoeff_ne_zero {p : SkewPolynomial R} (hp : leadingCoeff p ≠ 0) :
    p ≠ 0 := by
  rintro rfl
  exact hp (by simp [leadingCoeff])

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_lt_of_forall_coeff_eq_zero {p : SkewPolynomial R} {n : ℕ} (hp : p ≠ 0)
    (h : ∀ m, n ≤ m → coeff p m = 0) : natDegree p < n := by
  by_contra hc
  exact (mem_support_iff.mp (natDegree_mem_support hp)) (h _ (by omega))

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem eq_zero_of_forall_coeff_eq_zero {p : SkewPolynomial R} (h : ∀ m, coeff p m = 0) : p = 0 :=
  SkewPolynomial.ext fun m => by rw [h m]; exact (coeff_zero m).symm

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_le_iff {p : SkewPolynomial R} {n : ℕ} :
    natDegree p ≤ n ↔ ∀ m, n < m → coeff p m = 0 := by
  constructor
  · intro h m hm; exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    by_contra hc
    rcases eq_or_ne p 0 with rfl | hp
    · exact hc (by simp [natDegree])
    · exact (mem_support_iff.mp (natDegree_mem_support hp)) (h _ (by omega))

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_monomial_le (n : ℕ) (a : R) : natDegree (monomial n a) ≤ n := by
  rw [natDegree_le_iff]
  intro m hm
  rw [coeff_monomial, ite_eq_right (by omega)]

omit [MulSemiringAction (Multiplicative ℕ) R] in
@[simp] theorem natDegree_C (a : R) : natDegree (C a) = 0 := by
  simpa using natDegree_monomial_le 0 a

omit [MulSemiringAction (Multiplicative ℕ) R] in
@[simp] theorem natDegree_one : natDegree (1 : SkewPolynomial R) = 0 := by
  rw [← C_1]; exact natDegree_C 1

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem eq_C_of_natDegree_eq_zero {p : SkewPolynomial R} (h : natDegree p = 0) :
    p = C (coeff p 0) := by
  refine SkewPolynomial.ext fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [coeff_C_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_C, ite_eq_right (by omega)]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_monomial (n : ℕ) {a : R} (ha : a ≠ 0) : natDegree (monomial n a) = n := by
  refine le_antisymm (natDegree_monomial_le n a) (le_natDegree_of_ne_zero ?_)
  rw [coeff_monomial, ite_eq_left rfl]
  exact ha

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_X [Nontrivial R] : natDegree (X : SkewPolynomial R) = 1 := by
  rw [← monomial_one_one_eq_X]
  exact natDegree_monomial 1 one_ne_zero

/-! ### Coefficients of a product -/

/-- Left multiplication by a monomial: index shift plus a `φ^k`-twist of the *right* factor. -/
theorem coeff_monomial_mul (k : ℕ) (c : R) (g : SkewPolynomial R) (m : ℕ) :
    coeff (monomial k c * g) m
      = if k ≤ m then c * (⇑(φ : R →+* R))^[k] (coeff g (m - k)) else 0 := by
  classical
  rw [coeff_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single (k, m - k)]
    · rw [coeff_monomial, ite_eq_left rfl]
    · rintro ⟨i, j⟩ hij hne
      simp only [Finset.mem_antidiagonal] at hij
      rw [coeff_monomial, ite_eq_right, zero_mul]
      rintro rfl
      exact hne (by simp only [Prod.mk.injEq, true_and]; omega)
    · intro hmem
      exact absurd ((Finset.mem_antidiagonal (a := (k, m - k))).mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun ij hij => ?_
    simp only [Finset.mem_antidiagonal] at hij
    rw [coeff_monomial, ite_eq_right (by omega), zero_mul]

theorem coeff_monomial_mul_add (k : ℕ) (c : R) (g : SkewPolynomial R) (m : ℕ) :
    coeff (monomial k c * g) (k + m) = c * (⇑(φ : R →+* R))^[k] (coeff g m) := by
  rw [coeff_monomial_mul, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem natDegree_monomial_mul_le (k : ℕ) (c : R) (g : SkewPolynomial R) :
    natDegree (monomial k c * g) ≤ k + natDegree g := by
  rw [natDegree_le_iff]
  intro m hm
  rw [coeff_monomial_mul, ite_eq_left (by omega),
    coeff_eq_zero_of_natDegree_lt (n := m - k) (by omega), iterate_map_zero, mul_zero]

/-- The coefficient of a product in the sum of the two degrees. -/
theorem coeff_natDegree_add_mul (f g : SkewPolynomial R) :
    coeff (f * g) (natDegree f + natDegree g)
      = leadingCoeff f * (⇑(φ : R →+* R))^[natDegree f] (leadingCoeff g) := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (natDegree f, natDegree g)]
  · rfl
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    rcases lt_or_gt_of_ne (show i ≠ natDegree f from fun h => hne (by
      simp only [Prod.mk.injEq]; omega)) with hi | hi
    · rw [coeff_eq_zero_of_natDegree_lt (p := g) (n := j) (by omega), iterate_map_zero, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (p := f) (n := i) hi, zero_mul]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (natDegree f, natDegree g))).mpr rfl) hmem

theorem natDegree_mul_le (f g : SkewPolynomial R) :
    natDegree (f * g) ≤ natDegree f + natDegree g := by
  classical
  rw [natDegree_le_iff]
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  simp only [Finset.mem_antidiagonal] at hij
  rcases Nat.lt_or_ge (natDegree f) ij.1 with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := g) (n := ij.2) (by omega), iterate_map_zero, mul_zero]

section NoZeroDivisors

variable [NoZeroDivisors R]

theorem natDegree_mul (hφ : Function.Injective (φ : R →+* R)) {f g : SkewPolynomial R}
    (hf : f ≠ 0) (hg : g ≠ 0) : natDegree (f * g) = natDegree f + natDegree g := by
  refine le_antisymm (natDegree_mul_le f g) (le_natDegree_of_ne_zero ?_)
  rw [coeff_natDegree_add_mul]
  refine mul_ne_zero (leadingCoeff_ne_zero hf) fun h => ?_
  exact leadingCoeff_ne_zero hg (hφ.iterate (natDegree f) (by simpa using h))

theorem leadingCoeff_mul (hφ : Function.Injective (φ : R →+* R)) {f g : SkewPolynomial R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingCoeff (f * g)
      = leadingCoeff f * (⇑(φ : R →+* R))^[natDegree f] (leadingCoeff g) := by
  rw [leadingCoeff, natDegree_mul hφ hf hg, coeff_natDegree_add_mul]

/-- **A unit of `R[Y; φ]` has degree `0`**: `natDegree` is additive on nonzero factors
(`natDegree_mul`), and a unit's inverse is nonzero, so `natDegree f + natDegree f⁻¹ = natDegree 1
= 0`. -/
theorem natDegree_eq_zero_of_isUnit [Nontrivial R] (hφ : Function.Injective (φ : R →+* R))
    {f : SkewPolynomial R} (hf : IsUnit f) : natDegree f = 0 := by
  obtain ⟨u, rfl⟩ := hf
  have h := natDegree_mul hφ u.ne_zero u⁻¹.ne_zero
  rw [u.mul_inv, natDegree_one] at h
  omega

/-- **`Y` is not a unit of `R[Y; φ]`** (`φ` injective): it has degree `1 ≠ 0`. -/
theorem not_isUnit_X [Nontrivial R] (hφ : Function.Injective (φ : R →+* R)) :
    ¬ IsUnit (X : SkewPolynomial R) := fun h => by
  have h0 := natDegree_eq_zero_of_isUnit hφ h
  rw [natDegree_X] at h0
  exact one_ne_zero h0

end NoZeroDivisors

/-! ### Comparison with TauCeti's Ore extension -/

/-- The bridge to TauCeti's Ore extension preserves the degree. -/
@[simp] theorem natDegree_equivOreExtension (p : SkewPolynomial R) :
    TauCeti.OreExtension.natDegree (equivOreExtension R p) = natDegree p := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.OreExtension.natDegree_le_iff]
    intro i hi
    rw [coeff_equivOreExtension]
    exact coeff_eq_zero_of_natDegree_lt hi
  · rw [natDegree_le_iff]
    intro i hi
    rw [← coeff_equivOreExtension]
    exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hi

@[simp] theorem natDegree_equivOreExtension_symm
    (p : TauCeti.OreExtension ((SkewPolynomial.φ : R →+* R).toIntAlgHom)
      (0 : TauCeti.SigmaDerivation ((SkewPolynomial.φ : R →+* R).toIntAlgHom))) :
    natDegree ((equivOreExtension R).symm p) = TauCeti.OreExtension.natDegree p := by
  rw [← natDegree_equivOreExtension ((equivOreExtension R).symm p),
    RingEquiv.apply_symm_apply]

/-- The bridge to TauCeti's Ore extension preserves the leading coefficient. -/
@[simp] theorem leadingCoeff_equivOreExtension (p : SkewPolynomial R) :
    TauCeti.OreExtension.leadingCoeff (equivOreExtension R p) = leadingCoeff p := by
  rw [TauCeti.OreExtension.leadingCoeff_def, leadingCoeff, natDegree_equivOreExtension,
    coeff_equivOreExtension]

@[simp] theorem leadingCoeff_equivOreExtension_symm
    (p : TauCeti.OreExtension ((SkewPolynomial.φ : R →+* R).toIntAlgHom)
      (0 : TauCeti.SigmaDerivation ((SkewPolynomial.φ : R →+* R).toIntAlgHom))) :
    leadingCoeff ((equivOreExtension R).symm p) = TauCeti.OreExtension.leadingCoeff p := by
  rw [← leadingCoeff_equivOreExtension ((equivOreExtension R).symm p),
    RingEquiv.apply_symm_apply]

end SkewPolynomial

/-! ### The left division algorithm over a division ring -/

namespace SkewPolynomial

variable {D : Type*} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

/-- **Left division with remainder in `D[Y; φ]`**: for `g ≠ 0` and any `p` there are `q, r` with
`p = q * g + r` and `r = 0` or `natDegree r < natDegree g`.

The quotient is written on the *left* because `Y·d = φ(d)·Y` moves twists to the right: the
leading coefficient of `monomial k c * g` is `c * φ^k (leadingCoeff g)`, so
`c = leadingCoeff p * (φ^k (leadingCoeff g))⁻¹` cancels the leading term of `p`.  This is where
injectivity of `φ` is used (through `φ^k (leadingCoeff g) ≠ 0`). -/
theorem exists_leftDiv (hφ : Function.Injective (φ : D →+* D)) {g : SkewPolynomial D} (hg : g ≠ 0)
    (p : SkewPolynomial D) :
    ∃ q r : SkewPolynomial D, p = q * g + r ∧ (r = 0 ∨ natDegree r < natDegree g) := by
  have _ := hφ
  let e := equivOreExtension D
  have hg' : IsUnit (e g).leadingCoeff := by
    rw [leadingCoeff_equivOreExtension]
    exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero hg)
  obtain ⟨⟨q, r⟩, hqr, -⟩ :=
    TauCeti.OreExtension.existsUnique_eq_mul_left_add_of_isUnit_leadingCoeff
      (σ := (SkewPolynomial.φ : D →+* D).toIntAlgHom)
      (δ := (0 : TauCeti.SigmaDerivation ((SkewPolynomial.φ : D →+* D).toIntAlgHom)))
      hg' (e p)
  refine ⟨e.symm q, e.symm r, ?_, ?_⟩
  · apply e.injective
    rw [map_add, map_mul, e.apply_symm_apply, e.apply_symm_apply, hqr.1]
  · rcases hqr.2 with hr | hr
    · exact Or.inl (by simpa using congrArg e.symm hr)
    · refine Or.inr ?_
      rw [← natDegree_equivOreExtension (e.symm r),
        ← natDegree_equivOreExtension g, e.apply_symm_apply]
      exact hr

/-- `D[Y; φ]` is a left principal ideal ring for a division ring `D`. The injectivity hypothesis
is retained for compatibility; TauCeti's `IsPrincipalIdealRing` instance needs none. -/
theorem isPrincipalIdealRing_of_injective (hφ : Function.Injective (φ : D →+* D)) :
    IsPrincipalIdealRing (SkewPolynomial D) := by
  have _ := hφ
  infer_instance

end SkewPolynomial

/-! ### Bounded-degree submodules, and the left Ore condition over a field

`𝔨[Y; σ]` satisfies the left Ore condition for `𝔨` a *field* and `σ` an *injective* (not
necessarily surjective) endomorphism; the Ore condition is transferred from TauCeti's Ore-extension
theory.  The bounded-degree submodule `degreeLE n` (the left `𝔨`-submodule of elements of
`Y`-degree `≤ n`) remains available for dimension-counting arguments. -/

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

omit [MulSemiringAction (Multiplicative ℕ) R] in
@[simp] theorem natDegree_zero : natDegree (0 : SkewPolynomial R) = 0 := by simp [natDegree]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_add_le (p q : SkewPolynomial R) :
    natDegree (p + q) ≤ max (natDegree p) (natDegree q) := by
  rw [natDegree_le_iff]
  intro m hm
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt (show natDegree p < m by omega),
    coeff_eq_zero_of_natDegree_lt (show natDegree q < m by omega), add_zero]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_neg (p : SkewPolynomial R) : natDegree (-p) = natDegree p := by
  unfold natDegree; rw [support_neg]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_sub_le (p q : SkewPolynomial R) :
    natDegree (p - q) ≤ max (natDegree p) (natDegree q) := by
  rw [sub_eq_add_neg]
  simpa [natDegree_neg] using natDegree_add_le p (-q)

/-- `C c * p` is `p` scaled coefficientwise by `c` (the `k=0` case of `coeff_monomial_mul`). -/
theorem coeff_C_mul (c : R) (p : SkewPolynomial R) (n : ℕ) :
    coeff (C c * p) n = c * coeff p n := by
  rw [← monomial_zero_left, coeff_monomial_mul]; simp

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_smul (c : R) (p : SkewPolynomial R) (n : ℕ) :
    coeff (c • p) n = c • coeff p n := by
  simp only [coeff, SkewMonoidAlgebra.coeff_smul, smul_apply]

/-- The left `R`-module structure on `SkewPolynomial R` is literally left multiplication by a
constant. -/
theorem smul_eq_C_mul (c : R) (p : SkewPolynomial R) : c • p = C c * p := by
  ext n; rw [coeff_smul, smul_eq_mul, coeff_C_mul]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem natDegree_smul_le (c : R) (p : SkewPolynomial R) :
    natDegree (c • p) ≤ natDegree p := by
  rw [natDegree_le_iff]
  intro m hm
  rw [coeff_smul, coeff_eq_zero_of_natDegree_lt hm, smul_zero]

/-- The left `R`-submodule of skew polynomials of `Y`-degree at most `n`. -/
noncomputable def degreeLE (n : ℕ) : Submodule R (SkewPolynomial R) where
  carrier := {p | natDegree p ≤ n}
  zero_mem' := by simp
  add_mem' hp hq := (natDegree_add_le _ _).trans (max_le hp hq)
  smul_mem' c p hp := (natDegree_smul_le c p).trans hp

omit [MulSemiringAction (Multiplicative ℕ) R] in
@[simp] theorem mem_degreeLE {n : ℕ} {p : SkewPolynomial R} :
    p ∈ degreeLE (R := R) n ↔ natDegree p ≤ n := Iff.rfl

/-- Right multiplication by a fixed skew polynomial `d`, as a left-`R`-linear map: `(c•p)*d =
c•(p*d)` since scalar multiplication is left multiplication by a constant (`smul_eq_C_mul`), which
associates with any right factor. -/
noncomputable def rmul (d : SkewPolynomial R) : SkewPolynomial R →ₗ[R] SkewPolynomial R where
  toFun p := p * d
  map_add' p q := add_mul p q d
  map_smul' c p := by simp only [RingHom.id_apply, smul_eq_C_mul, mul_assoc]

@[simp] theorem rmul_apply (d p : SkewPolynomial R) : rmul d p = p * d := rfl

/-- Coordinatizing map: `toPoly n v = ∑ i, monomial i (v i)`, as a left-`R`-linear map from the
degree-`0, …, n` coefficients to `SkewPolynomial R`. -/
noncomputable def toPoly (n : ℕ) : (Fin (n + 1) → R) →ₗ[R] SkewPolynomial R where
  toFun v := ∑ i : Fin (n + 1), monomial (i : ℕ) (v i)
  map_add' u v := by simp only [Pi.add_apply, monomial_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, ← smul_monomial, Finset.smul_sum]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem toPoly_apply (n : ℕ) (v : Fin (n + 1) → R) :
    toPoly n v = ∑ i : Fin (n + 1), monomial (i : ℕ) (v i) := rfl

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → SkewPolynomial R) (m : ℕ) :
    coeff (∑ i ∈ s, g i) m = ∑ i ∈ s, coeff (g i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, coeff_add, ih, Finset.sum_insert hx]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_toPoly_of_le {n : ℕ} (v : Fin (n + 1) → R) {m : ℕ} (hm : m ≤ n) :
    coeff (toPoly n v) m = v ⟨m, by omega⟩ := by
  classical
  rw [toPoly_apply, coeff_finset_sum, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (n + 1))]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_monomial, ite_eq_right]
    intro h
    apply hi; ext; exact h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem coeff_toPoly_of_lt {n : ℕ} (v : Fin (n + 1) → R) {m : ℕ} (hm : n < m) :
    coeff (toPoly n v) m = 0 := by
  rw [toPoly_apply, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := i.isLt
  rw [coeff_monomial, ite_eq_right (by omega)]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem toPoly_mem_degreeLE (n : ℕ) (v : Fin (n + 1) → R) :
    toPoly n v ∈ degreeLE (R := R) n := by
  rw [mem_degreeLE, natDegree_le_iff]
  exact fun m hm => coeff_toPoly_of_lt v hm

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem toPoly_injective (n : ℕ) : Function.Injective (toPoly (R := R) n) := by
  intro u v huv
  funext i
  have h : coeff (toPoly n u) (i : ℕ) = coeff (toPoly n v) (i : ℕ) := by rw [huv]
  have hi : (i : ℕ) ≤ n := by omega
  rwa [coeff_toPoly_of_le u hi, coeff_toPoly_of_le v hi] at h

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem toPoly_coeff_eq (n : ℕ) {p : SkewPolynomial R} (hp : natDegree p ≤ n) :
    toPoly n (fun i : Fin (n + 1) => coeff p (i : ℕ)) = p := by
  ext m
  by_cases hm : m ≤ n
  · rw [coeff_toPoly_of_le _ hm]
  · rw [coeff_toPoly_of_lt _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The `R`-linear equivalence coordinatizing `degreeLE n` by its coefficients `0, …, n`. -/
noncomputable def degreeLEEquiv (n : ℕ) : (Fin (n + 1) → R) ≃ₗ[R] degreeLE (R := R) n :=
  LinearEquiv.ofBijective ((toPoly n).codRestrict (degreeLE n) (toPoly_mem_degreeLE n))
    ⟨fun _ _ h => toPoly_injective n (congrArg Subtype.val h),
      fun p => ⟨fun i => coeff (p : SkewPolynomial R) (i : ℕ),
        Subtype.ext (toPoly_coeff_eq n p.property)⟩⟩

end SkewPolynomial

namespace SkewPolynomial

variable {K : Type*} [Field K] [MulSemiringAction (Multiplicative ℕ) K]

omit [MulSemiringAction (Multiplicative ℕ) K] in
theorem finrank_degreeLE (n : ℕ) : Module.finrank K (degreeLE (R := K) n) = n + 1 := by
  rw [← (degreeLEEquiv (R := K) n).finrank_eq, Module.finrank_fin_fun]

noncomputable instance instModuleFiniteDegreeLE (n : ℕ) :
    Module.Finite K (degreeLE (R := K) n) := Module.Finite.equiv (degreeLEEquiv n)

/-- **The left Ore condition for `K[Y; φ]`, `K` a field and `φ` an injective endomorphism**,
via TauCeti's left Ore condition for Ore extensions of left Ore domains. -/
theorem exists_ore_of_injective (hφ : Function.Injective (φ : K →+* K))
    (r : SkewPolynomial K) (s : (SkewPolynomial K)⁰) :
    ∃ (r' : SkewPolynomial K) (s' : (SkewPolynomial K)⁰),
      (s' : SkewPolynomial K) * r = r' * (s : SkewPolynomial K) := by
  let e := equivOreExtension K
  have hσ : Function.Injective
      (((SkewPolynomial.φ : K →+* K).toIntAlgHom) : K → K) := by
    intro a b h
    exact hφ (by simpa using h)
  have hs : e (s : SkewPolynomial K) ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero s.property (e.injective (by simp [h0]))
  obtain ⟨u, v, hu, huv⟩ :=
    TauCeti.OreExtension.exists_mul_eq_mul
      (σ := (SkewPolynomial.φ : K →+* K).toIntAlgHom)
      (δ := (0 : TauCeti.SigmaDerivation ((SkewPolynomial.φ : K →+* K).toIntAlgHom)))
      hσ (e r) hs
  refine ⟨e.symm v, ⟨e.symm u, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
  · intro h0
    exact hu (by simpa using congrArg e h0)
  · apply e.injective
    simpa using huv

/-- **`K[Y; φ]` satisfies the left Ore condition** for `K` a field and `φ` an injective
endomorphism. -/
theorem nonempty_oreSet_of_field (hφ : Function.Injective (φ : K →+* K)) :
    Nonempty (OreLocalization.OreSet (SkewPolynomial K)⁰) := by
  have := isDomain_of_injective hφ
  exact OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr (exists_ore_of_injective hφ)

end SkewPolynomial

end DartLean
