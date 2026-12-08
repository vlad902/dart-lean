module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-! # Matrix units in left Bézout orders

Robson's denominator argument puts a conjugate of the standard matrix units
in the image of a left Bézout ring which is a left order in a matrix ring.

See J. C. Robson, *Rings in which finitely generated right ideals are principal*,
Proc. London Math. Soc. (3) 17 (1967), 617–628, Theorems 4.1 and 4.3,
with left and right interchanged.
-/

namespace DartLean
namespace BezoutMatrixFractions

open Matrix MulOpposite

variable {R S : Type*} [Ring R] [Ring S]

/-- Finitely many left fractions have a common left denominator. -/
theorem exists_common_left_denominator (f : R →+* S)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r)
    {ι : Type*} (q : ι → S) (t : Finset ι) :
    ∃ d : R, IsUnit (f d) ∧ ∀ j ∈ t, ∃ r : R, f d * q j = f r := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j t _ ih =>
    obtain ⟨d, hd, hq⟩ := ih
    obtain ⟨c, r, hc, hcr⟩ := hfrac (f d * q j)
    refine ⟨c * d, by rw [map_mul]; exact hc.mul hd, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨r, by rw [map_mul, mul_assoc, hcr]⟩
    · obtain ⟨a, ha⟩ := hq k hk
      exact ⟨c * a, by rw [map_mul, map_mul, mul_assoc, ha]⟩

/-- All standard matrix units have conjugates in a left Bézout left order at once. -/
theorem exists_conjugate_matrix_units {D : Type*} [DivisionRing D] {n : ℕ}
    (hb : IsBezout R) (f : R →+* Matrix (Fin n) (Fin n) D)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r) :
    ∃ u : (Matrix (Fin n) (Fin n) D)ˣ,
      ∀ i j, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single i j 1 * (↑u⁻¹ : Matrix (Fin n) (Fin n) D) := by
  classical
  let : IsBezout R := hb
  let Q := Matrix (Fin n) (Fin n) D
  let E (i j : Fin n) : Q := Matrix.single i j 1
  obtain ⟨s, hs, hden⟩ := exists_common_left_denominator f hfrac
    (fun p : Fin n × Fin n => E p.1 p.2) Finset.univ
  choose x hx using fun p => hden p (Finset.mem_univ p)
  let a := hs.unit
  have ha : (a : Q) = f s := hs.unit_spec
  have hx' (i j : Fin n) : (a : Q) * E i j = f (x (i, j)) := by
    rw [ha]
    exact hx (i, j)
  obtain ⟨g, hg⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span (Set.range x))
    (Submodule.fg_span (Set.finite_range _))).principal
  have hxmem (p : Fin n × Fin n) : x p ∈ Ideal.span ({g} : Set R) := by
    rw [show Ideal.span ({g} : Set R) = R ∙ g from rfl, ← hg]
    exact Ideal.subset_span ⟨p, rfl⟩
  choose b hb' using fun p => Ideal.mem_span_singleton'.mp (hxmem p)
  have hgmem : g ∈ Ideal.span (Set.range x) := hg ▸ Ideal.mem_span_singleton_self g
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hgmem
  have hcx : ∑ p, c p * x p = g := hc
  have hsum : f (∑ i, b (i, i)) * f g = f s := by
    rw [map_sum, Finset.sum_mul, ← ha, ← mul_one (a : Q), ← Matrix.sum_single_one,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx', ← map_mul, hb']
  have hu : IsUnit (f g) := by
    have hh : ((↑a⁻¹ : Q) * f (∑ i, b (i, i))) * f g = 1 := by
      rw [mul_assoc, hsum, ← ha, Units.inv_mul]
    exact ⟨⟨f g, _, mul_eq_one_symm hh, hh⟩, rfl⟩
  refine ⟨hu.unit, fun i j => ?_⟩
  have hmul (p : Fin n × Fin n) :
      f (x p) * E i j = if p.2 = i then f (x (p.1, j)) else 0 := by
    rw [← hx' p.1 p.2, mul_assoc]
    by_cases h : p.2 = i
    · rw [ite_eq_left h, ← h]
      simp only [E, Matrix.single_mul_single_same, mul_one]
      exact hx' _ _
    · rw [ite_eq_right h]
      simp only [E, Matrix.single_mul_single_of_ne (1 : D) _ _ _ h 1, mul_zero]
  let r (p : Fin n × Fin n) : R := if p.2 = i then c p * b (p.1, j) else 0
  refine ⟨∑ p, r p, ?_⟩
  have hprod : f (∑ p, r p) * f g = f g * E i j := by
    conv_lhs => rw [map_sum, Finset.sum_mul]
    conv_rhs => rw [← hcx, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hterm : f (c p * x p) * E i j = f (r p) * f g := by
      rw [map_mul, mul_assoc, hmul]
      by_cases h : p.2 = i
      · simp only [r, h, ite_true, map_mul, mul_assoc]
        rw [← map_mul f (b (p.1, j)) g, hb']
      · simp [r, h]
    exact hterm.symm
  have hu' : (hu.unit : Q) = f g := hu.unit_spec
  calc
    _ = (f (∑ p, r p) * (hu.unit : Q)) * (↑hu.unit⁻¹ : Q) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by
      apply congrArg (fun z : Q => z * (↑hu.unit⁻¹ : Q))
      rw [hu', hprod]

/-- A rank-one matrix idempotent has a full lift when the kernel is nil. -/
theorem exists_full_lift {D : Type*} [DivisionRing D] {n : ℕ}
    (hb : IsBezout R) (f : R →+* Matrix (Fin n) (Fin n) D)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r)
    (hnil : ∀ x ∈ RingHom.ker f, IsNilpotent x) (j : Fin n) :
    ∃ (u : (Matrix (Fin n) (Fin n) D)ˣ) (e : R),
      IsIdempotentElem e ∧
        f e = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
          (↑u⁻¹ : Matrix (Fin n) (Fin n) D) ∧
        (∀ i k, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single i k 1 *
          (↑u⁻¹ : Matrix (Fin n) (Fin n) D)) ∧
        ∃ (c d : Fin n → R), ∑ i, c i * e * d i = 1 := by
  classical
  let Q := Matrix (Fin n) (Fin n) D
  let E (i k : Fin n) : Q := Matrix.single i k 1
  obtain ⟨u, hu⟩ := exists_conjugate_matrix_units hb f hfrac
  let U := (u : Q)
  let V := (↑u⁻¹ : Q)
  have hUV : U * V = 1 := Units.mul_inv u
  have hVU : V * U = 1 := Units.inv_mul u
  have hE (i k l : Fin n) : E i k * E k l = E i l := by
    change Matrix.single i k (1 : D) * Matrix.single k l 1 = Matrix.single i l 1
    rw [Matrix.single_mul_single_same, mul_one]
  have hidem : IsIdempotentElem (U * E j j * V) := by
    change U * E j j * V * (U * E j j * V) = U * E j j * V
    calc
      _ = U * (E j j * ((V * U) * E j j)) * V := by noncomm_ring
      _ = _ := by rw [hVU, one_mul, hE]
  obtain ⟨e, he, hef⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f hnil _
    (hu j j) hidem
  choose c hc using fun i => hu i j
  choose d hd using fun i => hu j i
  have hterm (i : Fin n) : f (c i * e * d i) = U * E i i * V := by
    rw [map_mul, map_mul, hc, hef, hd]
    change (U * E i j * V) * (U * E j j * V) * (U * E j i * V) = _
    calc
      _ = U * (E i j * (V * U) * E j j * (V * U) * E j i) * V := by noncomm_ring
      _ = _ := by rw [hVU, mul_one, mul_one, hE, hE]
  let a := ∑ i, c i * e * d i
  have ha : f a = 1 := by
    change f (∑ i, c i * e * d i) = 1
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum : ∑ i : Fin n, E i i = 1 := Matrix.sum_single_one
    rw [hsum, mul_one, hUV]
  have hna : IsNilpotent (1 - a) := hnil _ (RingHom.mem_ker.mpr (by rw [map_sub, map_one, ha, sub_self]))
  have hunit : IsUnit a := by
    have := hna.isUnit_one_sub
    simpa using this
  refine ⟨u, e, he, hef, hu, (fun i => (↑hunit.unit⁻¹ : R) * c i), d, ?_⟩
  have hsum (i : Fin n) :
      ↑hunit.unit⁻¹ * c i * e * d i = (↑hunit.unit⁻¹ : R) * (c i * e * d i) := by
    rw [← mul_assoc, ← mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ => hsum i), ← Finset.mul_sum]
  exact hunit.val_inv_mul

/-- Surjectivity on a conjugate of one diagonal corner and the matrix units gives surjectivity
on the entire matrix ring. -/
theorem surjective_of_conjugate_corner {D : Type*} [DivisionRing D] {n : ℕ}
    (f : R →+* Matrix (Fin n) (Fin n) D) (u : (Matrix (Fin n) (Fin n) D)ˣ)
    (hMU : ∀ i j, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single i j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))
    (j : Fin n)
    (hcorner : ∀ a : D, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j a *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D)) : Function.Surjective f := by
  classical
  let Q := Matrix (Fin n) (Fin n) D
  let U := (u : Q)
  let V := (↑u⁻¹ : Q)
  have hUV : U * V = 1 := Units.mul_inv u
  have hVU : V * U = 1 := Units.inv_mul u
  intro m
  let m' := V * m * U
  choose a ha using fun i => hMU i j
  choose b hb using fun i => hMU j i
  choose r hr using fun i k => hcorner (m' i k)
  refine ⟨∑ i, ∑ k, a i * r i k * b k, ?_⟩
  have hterm (i k : Fin n) : f (a i * r i k * b k) = U * Matrix.single i k (m' i k) * V := by
    rw [map_mul, map_mul, ha, hr, hb]
    change (U * Matrix.single i j 1 * V) * (U * Matrix.single j j (m' i k) * V) *
      (U * Matrix.single j k 1 * V) = _
    calc
      _ = U * (Matrix.single i j 1 * (V * U) * Matrix.single j j (m' i k) *
        (V * U) * Matrix.single j k 1) * V := by noncomm_ring
      _ = _ := by
        simp only [hVU, mul_one, Matrix.single_mul_single_same, one_mul]
  simp only [map_sum, hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Matrix.matrix_eq_sum_single m']
  change U * (V * m * U) * V = m
  rw [← mul_assoc, ← mul_assoc U, hUV, one_mul, mul_assoc, hUV, mul_one]

end BezoutMatrixFractions
end DartLean
