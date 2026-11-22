module

public import DartLean.Ring
public import DartLean.Slop.FPF.CentralNormFPF
public import Mathlib.Algebra.Quaternion
public import Mathlib.RingTheory.Polynomial.Opposites
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.PowerSeries.TrivExtFamilySubsets

@[expose] public section

namespace DartLean

/-! # Subsets of `2 × 2` matrix rings over Ore domains (`ℍ[X]`, `ℍ[X][Y]`)

* `QuatMatSub.mul_self_eq_zero_of_isNilpotent` — a nilpotent `2 × 2` matrix over a division ring
  squares to zero.
* `QuatMatSub.isUnit_of_vecMul_injective` — over a division ring, a square matrix whose
  right-multiplication map on row vectors is injective is a unit.
* For a domain `R` with the Ore condition and its division ring of fractions `Q = R[R⁰⁻¹]`:
  - `QuatMatSub.isNilpotent_iff_mul_self_eq_zero` — in `M₂(R)`, nilpotent ⟺ `A² = 0`;
  - `QuatMatSub.mem_zeroDivisors_iff` — `A ∈ Mₙ(R)` is a zero divisor iff it is not invertible in
    `Mₙ(Q)`.
* `QuatMatSub.HasConjugation` — an involutive anti-automorphism whose fixed points are central;
  it gives central norms (hence the Ore condition) and lifts coefficientwise to polynomial rings.
  `ℍ` has one (`star`), hence so do `ℍ[X]` and `ℍ[X][Y]`.
* `QuatMatSub.polyMatrixEquiv` — `Mₙ(S)[Y] ≃+* Mₙ(S[Y])` for a noncommutative `S` (Mathlib's
  `matPolyEquiv` needs commutative coefficients).
-/

namespace QuatMatSub

open Matrix Polynomial MulOpposite OreLocalization

/-! ### Linear algebra over a division ring -/

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- Over a division ring, an injective `v ↦ v ᵥ* A` makes `A` a unit. -/
theorem isUnit_of_vecMul_injective {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n K}
    (h : Function.Injective A.vecMul) : IsUnit A := by
  have hinj : Function.Injective A.vecMulLinear := h
  have hsurj : Function.Surjective A.vecMulLinear := LinearMap.surjective_of_injective hinj
  let e := LinearEquiv.ofBijective A.vecMulLinear ⟨hinj, hsurj⟩
  let B : Matrix n n K := LinearMap.toMatrixRight' (e.symm : (n → K) →ₗ[K] n → K)
  have hB : B.toLinearMapRight' = (e.symm : (n → K) →ₗ[K] n → K) := by
    simp [B]
  have hA : A.toLinearMapRight' = (e : (n → K) →ₗ[K] n → K) :=
    LinearMap.ext fun v => by rw [Matrix.toLinearMapRight'_apply]; rfl
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
  · apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, hA, hB, Matrix.toLinearMapRight'_one]
    ext v; simp
  · apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, hA, hB, Matrix.toLinearMapRight'_one]
    ext v; simp

/-- **A nilpotent `2 × 2` matrix over a division ring squares to zero**
(`matrix_fin_two_sq_eq_zero_of_isNilpotent`). -/
theorem mul_self_eq_zero_of_isNilpotent {A : Matrix (Fin 2) (Fin 2) K} (hA : IsNilpotent A) :
    A * A = 0 := by
  simpa [sq] using matrix_fin_two_sq_eq_zero_of_isNilpotent hA

end DivisionRing

/-! ### Matrices over an Ore domain -/

section Ore

open nonZeroDivisors

variable {R : Type*} [Ring R] [IsDomain R] [OreSet R⁰]

/-- The embedding of `R` into its division ring of fractions. -/
abbrev ι (R : Type*) [Ring R] [IsDomain R] [OreSet R⁰] : R →+* R[R⁰⁻¹] := numeratorRingHom

theorem ι_injective : Function.Injective (ι R) :=
  numeratorHom_inj (S := R⁰) fun _ hs _ hy =>
    (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero hs)

theorem map_injective {n : Type*} : Function.Injective fun A : Matrix n n R => A.map (ι R) :=
  fun _ _ h => Matrix.ext fun i j => ι_injective (congrFun (congrFun h i) j)

/-- **Nilpotent `2 × 2` matrices over an Ore domain square to zero.** -/
theorem isNilpotent_iff_mul_self_eq_zero (A : Matrix (Fin 2) (Fin 2) R) :
    IsNilpotent A ↔ A * A = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨2, by rw [sq, h]⟩⟩
  have h' : IsNilpotent (A.map (ι R)) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [← RingHom.mapMatrix_apply, ← map_pow, hk, map_zero]⟩
  have := mul_self_eq_zero_of_isNilpotent h'
  apply map_injective (R := R)
  simp only
  rw [Matrix.map_mul, this, Matrix.map_zero _ (map_zero _)]

/-- Every fraction has a common left denominator with `R`. -/
theorem exists_mul_mem_range (q : R[R⁰⁻¹]) : ∃ t ∈ R⁰, ∃ r : R, ι R t * q = ι R r := by
  induction q using OreLocalization.ind with
  | _ r s =>
    refine ⟨s, s.property, r, ?_⟩
    change ((s : R) /ₒ (1 : R⁰)) * (r /ₒ s) = r /ₒ 1
    exact OreLocalization.mul_cancel

theorem exists_common_denom {n : Type*} (S : Finset n) (u : n → R[R⁰⁻¹]) :
    ∃ t ∈ R⁰, ∀ i ∈ S, ∃ r : R, ι R t * u i = ι R r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert a S _ ih =>
    obtain ⟨t, ht, hS⟩ := ih
    obtain ⟨t', ht', r', hr'⟩ := exists_mul_mem_range (ι R t * u a)
    refine ⟨t' * t, mul_mem ht' ht, fun i hi => ?_⟩
    rw [map_mul, mul_assoc]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨r', hr'⟩
    · obtain ⟨r, hr⟩ := hS i hi
      exact ⟨t' * r, by rw [hr, map_mul]⟩

/-- **Zero divisors of `Mₙ(R)` for an Ore domain `R`**: exactly the matrices that are not invertible
over the division ring of fractions. -/
theorem mem_zeroDivisors_iff {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    A ∈ zeroDivisors (Matrix n n R) ↔ ¬ IsUnit (A.map (ι R)) := by
  constructor
  · intro hA hU
    apply hA
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun B hB => ?_, fun B hB => ?_⟩
    · apply map_injective (R := R)
      have h2 : A.map (ι R) * B.map (ι R) = 0 := by
        rw [← Matrix.map_mul, hB, Matrix.map_zero _ (map_zero _)]
      have := hU.mul_left_cancel (h2.trans (mul_zero _).symm)
      simpa using this
    · apply map_injective (R := R)
      have h2 : B.map (ι R) * A.map (ι R) = 0 := by
        rw [← Matrix.map_mul, hB, Matrix.map_zero _ (map_zero _)]
      have := hU.mul_right_cancel (h2.trans (zero_mul _).symm)
      simpa using this
  · intro hU hA
    have hni : ¬ Function.Injective (A.map (ι R)).vecMul := fun h =>
      hU (isUnit_of_vecMul_injective h)
    obtain ⟨u, hu0, hu⟩ : ∃ u : n → R[R⁰⁻¹], u ≠ 0 ∧ u ᵥ* A.map (ι R) = 0 := by
      have : ¬ Function.Injective (A.map (ι R)).vecMulLinear := hni
      rw [injective_iff_map_eq_zero] at this
      push Not at this
      obtain ⟨u, hu, hu0⟩ := this
      exact ⟨u, hu0, hu⟩
    obtain ⟨t, ht, hden⟩ := exists_common_denom Finset.univ u
    choose w hw using fun i => hden i (Finset.mem_univ i)
    have hw0 : w ≠ 0 := by
      intro h0
      apply hu0
      funext i
      have h1 := hw i
      rw [h0, Pi.zero_apply, map_zero] at h1
      have ht0 : ι R t ≠ 0 := fun h => nonZeroDivisors.ne_zero ht (ι_injective (h.trans (map_zero _).symm))
      exact (mul_eq_zero.mp h1).resolve_left ht0
    have hwA : w ᵥ* A = 0 := by
      funext j
      apply ι_injective (R := R)
      rw [RingHom.map_vecMul, Pi.zero_apply, map_zero]
      have hcomp : (ι R ∘ w) = ι R t • u := funext fun i => by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        exact (hw i).symm
      rw [hcomp, Matrix.smul_vecMul, hu, smul_zero, Pi.zero_apply]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    have hB : (Matrix.of fun _ : n => w) * A = 0 := by
      ext a b
      have := congrFun hwA b
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
    have := (mem_nonZeroDivisors_iff.mp hA).2 _ hB
    exact hi (by simpa using congrFun (congrFun this i) i)

end Ore

/-! ### Central conjugations -/

/-- An involutive anti-automorphism whose fixed points are central (e.g. quaternion conjugation). -/
structure Conjugation (A : Type*) [Ring A] where
  /-- the anti-automorphism -/
  τ : A →+* Aᵐᵒᵖ
  invol : ∀ a, unop (τ (unop (τ a))) = a
  central : ∀ a, unop (τ a) = a → a ∈ Set.center A

namespace Conjugation

variable {A : Type*} [Ring A]

/-- A ring with a central conjugation and no zero divisors has central norms `a · ā`. -/
theorem hasCentralNorm (c : Conjugation A) [IsDomain A] : CentralNormFPF.HasCentralNorm A := by
  intro a ha
  refine ⟨unop (c.τ a), mul_ne_zero ha fun h0 => ha ?_, c.central _ ?_⟩
  · rw [← c.invol a, h0]; simp
  · rw [map_mul, unop_mul, c.invol]

/-- The coefficientwise lift of `τ` to `A[X]` (`X` is central). -/
noncomputable def polyτ (c : Conjugation A) : A[X] →+* A[X]ᵐᵒᵖ :=
  (opRingEquiv A).symm.toRingHom.comp (mapRingHom c.τ)

theorem coeff_polyτ (c : Conjugation A) (p : A[X]) (n : ℕ) : (unop (c.polyτ p)).coeff n = unop (c.τ (p.coeff n)) := by
  have h := coeff_opRingEquiv (c.polyτ p) n
  have h2 : opRingEquiv A (c.polyτ p) = p.map c.τ := by simp [polyτ]
  rw [h2, coeff_map] at h
  exact op_injective h.symm

/-- **The conjugation lifts to `A[X]`.** -/
noncomputable def poly (c : Conjugation A) : Conjugation A[X] where
  τ := c.polyτ
  invol p := AddMonoidAlgebra.ext <| Finsupp.ext fun n => by rw [coeff_polyτ, coeff_polyτ, c.invol]
  central p hp := by
    have hc : ∀ n, p.coeff n ∈ Set.center A := fun n =>
      c.central _ (by rw [← coeff_polyτ, hp])
    rw [Semigroup.mem_center_iff]
    intro r
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    exact ((Set.mem_center_iff.mp (hc x.1)).comm _).symm

end Conjugation

/-- Quaternion conjugation. -/
noncomputable def quatConj : Conjugation (Quaternion ℝ) where
  τ := (starRingEquiv : Quaternion ℝ ≃+* (Quaternion ℝ)ᵐᵒᵖ).toRingHom
  invol a := by simp
  central a ha := by
    have : star a = a := ha
    rw [Quaternion.star_eq_self] at this
    rw [this, Semigroup.mem_center_iff]
    exact fun r => (Quaternion.coe_commutes _ _).symm

/-- `ℍ[X]` satisfies the Ore condition. -/
noncomputable instance oreSetHX : OreSet (nonZeroDivisors (Quaternion ℝ)[X]) :=
  Classical.choice (CentralNormFPF.oreSet_nonempty quatConj.poly.hasCentralNorm)

/-- `ℍ[X][Y]` satisfies the Ore condition. -/
noncomputable instance oreSetHXY : OreSet (nonZeroDivisors (Quaternion ℝ)[X][X]) :=
  Classical.choice (CentralNormFPF.oreSet_nonempty quatConj.poly.poly.hasCentralNorm)

/-! ### `Mₙ(S)[Y] ≃+* Mₙ(S[Y])` for noncommutative `S` -/

section PolyMatrix

variable {S : Type*} [Ring S] {n : Type*} [Fintype n] [DecidableEq n]

/-- `Mₙ(S)[Y] → Mₙ(S[Y])`, `Y ↦ Y · 1`. -/
noncomputable def polyMatrixHom : (Matrix n n S)[X] →+* Matrix n n S[X] :=
  Polynomial.eval₂RingHom' (Polynomial.C : S →+* S[X]).mapMatrix (Matrix.diagonal fun _ => X)
    fun M => by
      ext i j
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Polynomial.commute_X _ |>.eq]

theorem coeff_polyMatrixHom (p : (Matrix n n S)[X]) (i j : n) (k : ℕ) :
    ((polyMatrixHom p) i j).coeff k = p.coeff k i j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m M =>
    have : polyMatrixHom (monomial m M) = M.map C * (Matrix.diagonal fun _ : n => (X : S[X])) ^ m := by
      simp [polyMatrixHom, Polynomial.eval₂_monomial]
    rw [this, Matrix.diagonal_pow, Matrix.mul_diagonal]
    simp only [Matrix.map_apply, coeff_monomial, Pi.pow_apply]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [Ne.symm hmk]

theorem polyMatrixHom_injective : Function.Injective (polyMatrixHom (S := S) (n := n)) := by
  intro p q h
  ext k i j
  rw [← coeff_polyMatrixHom, ← coeff_polyMatrixHom, h]

theorem polyMatrixHom_surjective : Function.Surjective (polyMatrixHom (S := S) (n := n)) := by
  intro M
  induction M using Matrix.induction_on' with
  | h_zero => exact ⟨0, map_zero _⟩
  | h_add M N hM hN =>
    obtain ⟨p, rfl⟩ := hM
    obtain ⟨q, rfl⟩ := hN
    exact ⟨p + q, map_add _ _ _⟩
  | h_std_basis i j a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq, Matrix.single_add]⟩
    | monomial m s =>
      refine ⟨monomial m (Matrix.single i j s), Matrix.ext fun a b => AddMonoidAlgebra.ext <| Finsupp.ext fun k => ?_⟩
      rw [coeff_polyMatrixHom, coeff_monomial, Matrix.single_apply]
      by_cases hmk : m = k <;> by_cases hab : i = a ∧ j = b <;>
        simp [hmk, hab, coeff_monomial]

/-- **`Mₙ(S)[Y] ≃+* Mₙ(S[Y])`.** -/
noncomputable def polyMatrixEquiv : (Matrix n n S)[X] ≃+* Matrix n n S[X] :=
  RingEquiv.ofBijective polyMatrixHom ⟨polyMatrixHom_injective, polyMatrixHom_surjective⟩

@[simp] theorem polyMatrixEquiv_apply (p : (Matrix n n S)[X]) :
    polyMatrixEquiv p = polyMatrixHom p := rfl

end PolyMatrix

/-! ### Idempotents of `Mₙ(R)` for a noncommutative `R` -/

/-- **Idempotents of `Mₙ(R)`**, any ring `R`: the matrices whose right action `v ↦ v ᵥ* A` on the
row space `Rⁿ` is the projection onto a submodule along a complement. -/
theorem isIdempotentElem_iff_vecMulLinear_projection {R : Type*} [Ring R] {n : Type*} [Fintype n]
    (A : Matrix n n R) :
    IsIdempotentElem A ↔
      ∃ (p q : Submodule R (n → R)) (h : IsCompl p q), A.vecMulLinear = p.projection q h := by
  classical
  rw [← DartLean.isIdempotentElem_iff_exists_projection]
  have hmul : (A * A).vecMulLinear = A.vecMulLinear * A.vecMulLinear :=
    LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul]
  constructor
  · intro h
    change A.vecMulLinear * A.vecMulLinear = A.vecMulLinear
    rw [← hmul, h.eq]
  · intro h
    change A * A = A
    apply Matrix.toLinearMapRight'.injective
    have h' : (A * A).vecMulLinear = A.vecMulLinear := hmul.trans h.eq
    exact LinearMap.ext fun v => by
      simpa [Matrix.toLinearMapRight'_apply] using LinearMap.congr_fun h' v

end QuatMatSub

end DartLean
