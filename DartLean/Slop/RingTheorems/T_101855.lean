module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingTheorems.T_195
public import DartLean.Slop.RingTheorems.T_100030
public import DartLean.Slop.Socle.TopSimpleSocleHelpers
public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# `T_101855` — semicommutative rings with nil radical and simple top are McCoy

Write `J = J(R)`.  Semicommutativity implies 2-primality, so the prime radical is precisely the
nilpotent elements.  Since `J` is nil, it equals the prime radical.  The simple quotient is
therefore reduced and simple, hence a domain.  Reducing a polynomial zero product modulo `J`
shows that either the left polynomial has all its coefficients in `J`, or so does the right one.

For the remaining case, suppose the left polynomial has coefficients in `J` and the right
polynomial has a first coefficient outside `J`, say in degree `d`.  The coefficients below `d`
belong to `J` and generate a finite subset of the prime radical.  Its words of some fixed length
all vanish (Levitzki's local nilpotence theorem, available as
`MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical`).  Let `Kₚ` consist of the elements
annihilated on the right by every word of length `p` in those lower coefficients.  The
semicommutative insertion law makes each `Kₚ` stable under all right multipliers, and each lower
coefficient carries `Kₚ` into `Kₚ₋₁`.

The coefficient equations of the polynomial product now give a descending induction on `p`.
On `Kₚ/Kₚ₋₁`, the first coefficient outside `J` acts injectively: it is full by top simplicity,
and fullness together with insertion lets us cancel it modulo `Kₚ₋₁`.  Thus every coefficient
of the left polynomial lies in `K₀ = 0`, a contradiction.  Consequently all right-polynomial
coefficients lie in `J`.  A nonzero common left annihilator then comes from a nonzero word of
maximal length in this finite subset, as in `LocalQuasiDuoMcCoy.exists_ne_zero_mul_eq_zero`.

The coefficient-filtration argument is formalized here directly; it does not assume finite
uniform dimension.  No exact published source for this combined statement is known; Nielsen's
reversible-ring result is weaker in a different hypothesis direction, so the proof here is this
project's own.
-/

universe u

namespace DartLean

open Polynomial
open scoped Pointwise

private def insertionStage {R : Type u} [Ring R] (S : Finset R) (n : ℕ) :
    Submodule R R where
  carrier := {x | ∀ w ∈ (S : Set R) ^ n, x * w = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy w hw
    rw [add_mul, hx w hw, hy w hw, add_zero]
  smul_mem' := by
    intro a x hx w hw
    rw [smul_eq_mul, mul_assoc, hx w hw, mul_zero]

private theorem insertionStage_stable {R : Type u} [Ring R] (h32 : P_32 R)
    (S : Finset R) {n : ℕ} {x : R} (hx : x ∈ insertionStage S n) (r : R) :
    x * r ∈ insertionStage S n := by
  intro w hw
  exact h32 x w (hx w hw) r

private theorem insertionStage_generator {R : Type u} [Ring R] (S : Finset R)
    {n : ℕ} (hn : 0 < n) {x a : R} (hx : x ∈ insertionStage S n) (ha : a ∈ S) :
    x * a ∈ insertionStage S (n - 1) := by
  intro w hw
  have hmem : a * w ∈ (S : Set R) ^ n := by
    rw [show n = (n - 1) + 1 by omega, pow_succ']
    exact Set.mul_mem_mul ha hw
  simpa [mul_assoc] using hx (a * w) hmem

private theorem insertionStage_cancel_full {R : Type u} [Ring R] (h32 : P_32 R)
    (S : Finset R) {n : ℕ} {x b : R}
    (hxb : x * b ∈ insertionStage S (n - 1))
    {m : ℕ} (s t : Fin m → R) (hst : ∑ i, s i * b * t i = 1) :
    x ∈ insertionStage S (n - 1) := by
  intro w hw
  have hzero : x * b * w = 0 := hxb w hw
  calc
    x * w = x * (∑ i, s i * b * t i) * w := by rw [hst]; simp
    _ = ∑ i, x * s i * b * t i * w := by
      rw [Finset.mul_sum, Finset.sum_mul]
      congr 1
      funext i
      simp [mul_assoc]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h₁ : x * s i * b * w = 0 := by
        have h := h32 x (b * w) (by simpa [mul_assoc] using hzero) (s i)
        simpa [mul_assoc] using h
      have h₂ := h32 (x * s i * b) w (by simpa [mul_assoc] using h₁) (t i)
      simpa [mul_assoc] using h₂

private theorem insertion_coeff_step {R : Type u} [Ring R] (h32 : P_32 R)
    (S : Finset R) {f g : Polynomial R} {d : ℕ}
    (hbelow : ∀ j, j < d → g.coeff j ∈ S)
    (hbfull : ∃ (m : ℕ) (s t : Fin m → R), ∑ i, s i * g.coeff d * t i = 1)
    (hfg : f * g = 0) {n : ℕ} (hn : 0 < n)
    (hf : ∀ i, f.coeff i ∈ insertionStage S n) :
    ∀ i, f.coeff i ∈ insertionStage S (n - 1) := by
  classical
  intro i
  by_contra hi
  have hbad : ∃ k, f.coeff k ∉ insertionStage S (n - 1) := ⟨i, hi⟩
  let k := Nat.find hbad
  have hk : f.coeff k ∉ insertionStage S (n - 1) := Nat.find_spec hbad
  have hbefore : ∀ j, j < k → f.coeff j ∈ insertionStage S (n - 1) := by
    intro j hj
    by_contra hj'
    have := Nat.find_min' hbad hj'
    omega
  have hcoef : (f * g).coeff (k + d) = 0 := by
    rw [hfg, coeff_zero]
  have hsum : ∑ x ∈ Finset.antidiagonal (k + d),
      f.coeff x.1 * g.coeff x.2 = 0 := by
    simpa only [coeff_mul] using hcoef
  have hpair : (k, d) ∈ Finset.antidiagonal (k + d) :=
    Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hpair] at hsum
  have hrest : ∑ x ∈ (Finset.antidiagonal (k + d)).erase (k, d),
      f.coeff x.1 * g.coeff x.2 ∈ insertionStage S (n - 1) := by
    refine (insertionStage S (n - 1)).sum_mem fun x hx => ?_
    obtain ⟨hne, hxmem⟩ := Finset.mem_erase.mp hx
    have hxanti := Finset.mem_antidiagonal.mp hxmem
    rcases lt_trichotomy x.2 d with hlt | heq | hgt
    · have hgen : g.coeff x.2 ∈ S := hbelow x.2 hlt
      have hterm := insertionStage_generator S hn (hf x.1) hgen
      simpa using hterm
    · have hx₁ : x.1 = k := by omega
      have hx₂ : x.2 = d := heq
      exact (hne (Prod.ext hx₁ hx₂)).elim
    · have hfirst : x.1 < k := by omega
      have hmem := hbefore x.1 hfirst
      exact insertionStage_stable h32 S hmem (g.coeff x.2)
  have hterm : f.coeff k * g.coeff d ∈ insertionStage S (n - 1) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact (insertionStage S (n - 1)).neg_mem hrest
  obtain ⟨m, s, t, hst⟩ := hbfull
  have hcancel := insertionStage_cancel_full h32 S hterm s t hst
  exact hk hcancel

private theorem primeRadical_eq_jacobson_of_P_32_of_P_22
    {R : Type u} [Ring R] (h32 : P_32 R) (h22 : P_22 R) :
    (primeRadical R : Set R) = Ring.jacobson R := by
  have h34 : P_34 R := T_195 h32
  have hnil : (primeRadical R : Set R) = nilpotents R := T_100030 h34
  have hJle : (Ring.jacobson R : Set R) ⊆ (primeRadical R : Set R) := by
    intro x hx
    rw [hnil]
    exact h22 x hx
  have hPRleIdeal : (primeRadical R).asIdeal ≤ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent fun x hx => by
      change x ∈ nilpotents R
      rw [← hnil]
      exact (TwoSidedIdeal.mem_asIdeal.mp hx)
  have hPRle : (primeRadical R : Set R) ⊆ Ring.jacobson R := by
    intro x hx
    exact hPRleIdeal (TwoSidedIdeal.mem_asIdeal.mpr hx)
  exact Set.Subset.antisymm hPRle hJle

private theorem insertion_top_simple_left_McCoy {R : Type u} [Ring R] [Nontrivial R]
    (h32 : P_32 R)
    (h22 : P_22 R) (h29 : P_29 R) : P_156.left R := by
  classical
  intro f g hf hg hfg
  let J := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hone : (1 : R) ≠ 0 := by exact one_ne_zero
  have h34 : P_34 R := T_195 h32
  have hnilEq : (primeRadical R : Set R) = nilpotents R := T_100030 h34
  have hrad : (primeRadical R : Set R) = (J : Set R) :=
    primeRadical_eq_jacobson_of_P_32_of_P_22 h32 h22
  have hJideal : (primeRadical R).asIdeal = J := by
    ext x
    change x ∈ (primeRadical R : Set R) ↔ x ∈ J
    exact Set.ext_iff.mp hrad x
  have hPRprime : IsPrimeIdeal (primeRadical R) := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ (primeRadical R : Set R) := by
        rw [htop]
        trivial
      have h1J : (1 : R) ∈ J := (Set.ext_iff.mp hrad 1).mp h1
      obtain ⟨n, hn⟩ := h22 1 h1J
      exact hone (by simpa only [one_pow] using hn)
    · intro a b hab
      by_contra h
      push Not at h
      obtain ⟨ha, hb⟩ := h
      have haJ : a ∉ J := fun hmem => ha ((Set.ext_iff.mp hrad a).mpr hmem)
      obtain ⟨m, s, t, hst⟩ := exists_sum_mul_mul_eq_one_of_P_29 h29 haJ
      have hsum : ∑ i, s i * a * t i * b ∈ J := by
        refine J.sum_mem fun i hi => ?_
        have hterm : a * t i * b ∈ J :=
          (Set.ext_iff.mp hrad _).mp (hab (t i))
        simpa [mul_assoc] using Ideal.mul_mem_left _ (s i) hterm
      have hrewrite : ∑ i, s i * a * t i * b = b := by
        calc
          ∑ i, s i * a * t i * b = (∑ i, s i * a * t i) * b := by
            rw [Finset.sum_mul]
          _ = b := by rw [hst, one_mul]
      have hbPR : b ∈ (primeRadical R : Set R) := by
        rw [← hrewrite]
        exact (Set.ext_iff.mp hrad _).mpr hsum
      exact hb hbPR
  have hPRminimal : Minimal IsPrimeIdeal (primeRadical R) := by
    refine ⟨hPRprime, ?_⟩
    intro Q hQ hQle
    exact primeRadical_le hQ
  have hPRcomplete := h34 (primeRadical R) hPRminimal
  let Q := R ⧸ J
  have hJprime : J.IsPrime := hJideal ▸ hPRcomplete
  have hJtwo : J.IsTwoSided := inferInstance
  have : IsDomain (R ⧸ J) := Ideal.Quotient.isDomain (I := J)
  have hmapmul : Polynomial.map π f * Polynomial.map π g = 0 := by
    simpa using congrArg (Polynomial.map π) hfg
  have hcoeffsJ : ∀ j, g.coeff j ∈ J := by
    by_cases hbarf : Polynomial.map π f = 0
    · have hfJ : ∀ i, f.coeff i ∈ J := by
        intro i
        have hi : (Polynomial.map π f).coeff i = 0 := by rw [hbarf, coeff_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Polynomial.coeff_map] using hi)
      by_contra hnot
      push Not at hnot
      let d := Nat.find hnot
      have hd : g.coeff d ∉ J := Nat.find_spec hnot
      let S : Finset R := (Finset.range d).image fun j => g.coeff j
      have hbelowJ : ∀ j, j < d → g.coeff j ∈ J := by
        intro j hj
        by_contra hjJ
        have hmin := Nat.find_min' hnot hjJ
        omega
      have hbelow : ∀ j, j < d → g.coeff j ∈ S := by
        intro j hj
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr hj, rfl⟩
      have hSrad : ∀ x ∈ S, x ∈ primeRadical R := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hjJ : g.coeff j ∈ J := hbelowJ j (Finset.mem_range.mp hj)
        exact (Set.ext_iff.mp hnilEq _).mpr (h22 _ hjJ)
      obtain ⟨N, hN⟩ :=
        MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical S.finite_toSet hSrad
      have hNpos : 0 < N := by
        by_contra hn
        have hN0 : N = 0 := by omega
        have h1 : (1 : R) ∈ (S : Set R) ^ N := by simp [hN0]
        have := hN 1 h1
        exact hone this
      obtain ⟨m, s, t, hst⟩ :=
        exists_sum_mul_mul_eq_one_of_P_29 h29 hd
      have hbfull : ∃ (m : ℕ) (s t : Fin m → R), ∑ i, s i * g.coeff d * t i = 1 :=
        ⟨m, s, t, hst⟩
      have hstart : ∀ i, f.coeff i ∈ insertionStage S N := by
        intro i w hw
        rw [hN w hw, mul_zero]
      have hdesc : ∀ p ≤ N, ∀ i, f.coeff i ∈ insertionStage S (N - p) := by
        intro p
        induction p with
        | zero =>
            intro hp i
            simpa using hstart i
        | succ p ih =>
            intro hp i
            have hprev : ∀ j, f.coeff j ∈ insertionStage S (N - p) :=
              ih (by omega)
            have hstep := insertion_coeff_step h32 S
              hbelow hbfull hfg (n := N - p) (by omega) hprev
            have hidx : N - (p + 1) = (N - p) - 1 := by omega
            simpa [hidx] using hstep i
      have hK0 : insertionStage S 0 = ⊥ := by
        ext x
        constructor
        · intro hx
          have hmem : (1 : R) ∈ (S : Set R) ^ 0 := by simp
          exact (Submodule.mem_bot R).2 (by simpa using hx 1 hmem)
        · intro hx
          have hx0 : x = 0 := (Submodule.mem_bot R).mp hx
          subst x
          intro w hw
          simp
      have hfzero : f = 0 := by
        ext i
        have hi := hdesc N le_rfl i
        rw [Nat.sub_self] at hi
        rw [hK0] at hi
        exact (Submodule.mem_bot R).mp hi
      exact hf hfzero
    · have hbarf : Polynomial.map π f ≠ 0 := hbarf
      have hbarG : Polynomial.map π g = 0 := by
        rcases mul_eq_zero.mp hmapmul with h | h
        · exact (hbarf h).elim
        · exact h
      intro j
      have hj : (Polynomial.map π g).coeff j = 0 := by rw [hbarG, coeff_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Polynomial.coeff_map] using hj)
  have hSrad : ∀ x ∈ g.coeffs, x ∈ primeRadical R := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact (Set.ext_iff.mp hnilEq _).mpr (h22 _ (hcoeffsJ i))
  obtain ⟨N, hN⟩ :=
    MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical g.coeffs.finite_toSet hSrad
  obtain ⟨w, hw, hwg, -⟩ :=
    LocalQuasiDuoMcCoy.exists_ne_zero_mul_eq_zero (g.coeffs : Set R) hN
  refine ⟨w, hw, ?_⟩
  ext i
  rw [coeff_C_mul, coeff_zero]
  by_cases hi : g.coeff i = 0
  · simp [hi]
  · exact hwg _ (coeff_mem_coeffs hi)

/-- **T_101855**: a semicommutative ring with nil Jacobson radical and simple top is McCoy on
both sides. -/
@[dart_ring_theorem]
theorem T_101855 {R : Type u} [Ring R] :
    P_32 R ∧ P_22 R ∧ P_29 R → P_156.left R ∧ P_156.right R := by
  rintro ⟨h32, h22, h29⟩
  by_cases hnt : Nontrivial R
  · refine ⟨@insertion_top_simple_left_McCoy R _ hnt h32 h22 h29, ?_⟩
    rw [RingProperty.right_iff_left_op]
    have hntOp : Nontrivial Rᵐᵒᵖ := MulOpposite.op_injective.nontrivial
    exact @insertion_top_simple_left_McCoy Rᵐᵒᵖ _ hntOp
      (P_32.symmetric h32) (P_22.symmetric h22) (P_29.symmetric h29)
  · have hsub : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    constructor
    · intro f g hf hg hfg
      have hf0 : f = 0 := by
        ext i
        exact @Subsingleton.elim R hsub (f.coeff i) 0
      exact False.elim (hf hf0)
    · rw [RingProperty.right_iff_left_op]
      intro f g hf hg hfg
      have hf0 : f = 0 := by
        ext i
        have hsubOp : Subsingleton Rᵐᵒᵖ := MulOpposite.unop_injective.subsingleton
        exact @Subsingleton.elim Rᵐᵒᵖ hsubOp (f.coeff i) 0
      exact False.elim (hf hf0)

end DartLean
