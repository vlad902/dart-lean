module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.FieldTheory.Galois.Sylow
public import TauCeti.FieldTheory.RealClosure.QuadraticExtension

@[expose] public section

/-!
# Real closed fields: `F(√-1)` is algebraically closed

* `isSumSq_map` — ring homomorphisms preserve sums of squares.
* `PolySumSq.isSumSq_eq_zero_or` — over a semireal field a nonzero sum of squares of polynomials
  has even degree and leading coefficient a sum of squares; `PolySumSq.mul_self_add_ne_zero`.
* `mem_adjoin_of_mul_self_eq` — if `α² ∈ F`, every element of `F⟮α⟯` is `a + bα`.
* `isAlgClosed_of_isRealClosed` — **algebraic FTA**: `F` real closed and `[L : F] = 2`; then `L`
  is algebraically closed (TauCeti's `RealClosure.isAlgClosed_of_isQuadraticExtension`).
-/

noncomputable section

namespace DartLean
namespace ArtinSchreier

open Polynomial Module IntermediateField

/-- Ring homomorphisms preserve sums of squares. -/
theorem isSumSq_map {R S G : Type*} [NonAssocSemiring R] [NonAssocSemiring S] [FunLike G R S]
    [RingHomClass G R S] (f : G) {s : R} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih => simpa using IsSumSq.sq_add (f a) ih

section Semireal

variable {F : Type*} [Field F] [IsSemireal F]

/-- In a semireal field, `a² + s ≠ 0` for `a ≠ 0` and `s` a sum of squares. -/
theorem mul_self_add_isSumSq_ne_zero {a s : F} (ha : a ≠ 0) (hs : IsSumSq s) :
    a * a + s ≠ 0 := by
  intro h
  apply IsSemireal.not_isSumSq_neg_one F
  have : (-1 : F) = s * (a⁻¹ * a⁻¹) := by
    field_simp
    linear_combination -h
  rw [this]
  exact hs.mul (IsSumSq.mul_self _)

namespace PolySumSq

private theorem step {g P : F[X]} (hg : g ≠ 0)
    (hP : P = 0 ∨ (Even P.natDegree ∧ IsSumSq P.leadingCoeff)) :
    g * g + P ≠ 0 ∧ Even (g * g + P).natDegree ∧ IsSumSq (g * g + P).leadingCoeff := by
  have hgg : g * g ≠ 0 := mul_ne_zero hg hg
  have hdg : (g * g).natDegree = g.natDegree + g.natDegree := natDegree_mul hg hg
  have hlg : (g * g).leadingCoeff = g.leadingCoeff * g.leadingCoeff := leadingCoeff_mul g g
  by_cases hP0 : P = 0
  · subst hP0
    simp only [add_zero, hdg, hlg]
    exact ⟨hgg, ⟨_, rfl⟩, IsSumSq.mul_self _⟩
  rcases hP with h | ⟨he, hl⟩
  · exact absurd h hP0
  rcases lt_trichotomy (g * g).degree P.degree with hlt | heq | hgt
  · have h1 := leadingCoeff_add_of_degree_lt hlt
    have h2 := natDegree_add_eq_right_of_degree_lt hlt
    refine ⟨fun h0 => ?_, h2 ▸ he, h1 ▸ hl⟩
    have : (g * g + P).leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
    exact (leadingCoeff_ne_zero.mpr hP0) (h1 ▸ this)
  · have hne : (g * g).leadingCoeff + P.leadingCoeff ≠ 0 := by
      rw [hlg]; exact mul_self_add_isSumSq_ne_zero (leadingCoeff_ne_zero.mpr hg) hl
    have h1 := leadingCoeff_add_of_degree_eq heq hne
    have h2 : (g * g + P).degree = (g * g).degree :=
      degree_add_eq_of_leadingCoeff_add_ne_zero hne |>.trans (max_eq_left heq.ge)
    have hne0 : g * g + P ≠ 0 := by
      intro h0; rw [h0, leadingCoeff_zero] at h1; exact hne h1.symm
    refine ⟨hne0, ?_, ?_⟩
    · rw [natDegree_eq_of_degree_eq h2, hdg]; exact ⟨_, rfl⟩
    · rw [h1, hlg]; exact IsSumSq.sq_add _ hl
  · have h1 := leadingCoeff_add_of_degree_lt' hgt
    have h2 := natDegree_add_eq_left_of_degree_lt hgt
    refine ⟨fun h0 => ?_, ?_, ?_⟩
    · have : (g * g + P).leadingCoeff = 0 := by rw [h0, leadingCoeff_zero]
      exact (leadingCoeff_ne_zero.mpr hgg) (h1 ▸ this)
    · rw [h2, hdg]; exact ⟨_, rfl⟩
    · rw [h1, hlg]; exact IsSumSq.mul_self _

/-- Over a semireal field, a sum of squares of polynomials is zero or has even degree and a sum of
squares as leading coefficient. -/
theorem isSumSq_eq_zero_or {P : F[X]} (hP : IsSumSq P) :
    P = 0 ∨ (Even P.natDegree ∧ IsSumSq P.leadingCoeff) := by
  induction hP with
  | zero => exact Or.inl rfl
  | sq_add g _ ih =>
    by_cases hg : g = 0
    · simpa [hg] using ih
    · exact Or.inr (step hg ih).2

/-- Over a semireal field, `g² + P ≠ 0` for `g ≠ 0` and `P` a sum of squares of polynomials. -/
theorem mul_self_add_ne_zero {g P : F[X]} (hg : g ≠ 0) (hP : IsSumSq P) : g * g + P ≠ 0 :=
  (step hg (isSumSq_eq_zero_or hP)).1

end PolySumSq

end Semireal

/-- If `α² ∈ F`, every element of `F⟮α⟯` has the form `a + bα`. -/
theorem mem_adjoin_of_mul_self_eq {F L : Type*} [Field F] [Field L] [Algebra F L] {α : L} {e : F}
    (he : α * α = algebraMap F L e) {y : L} (hy : y ∈ F⟮α⟯) :
    ∃ a b : F, y = algebraMap F L a + algebraMap F L b * α := by
  have hint : IsIntegral F α :=
    ⟨X ^ 2 - C e, monic_X_pow_sub_C _ two_ne_zero, by simp [sq, he]⟩
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a * c + b * d * e, a * d + b * c, by
      simp only [map_add, map_mul]; linear_combination (algebraMap F L b * algebraMap F L d) * he⟩

section RealClosed

variable {F : Type*} [Field F] [IsRealClosed F]

theorem notMem_range_of_mul_self_eq_neg_one {L : Type*} [Field L] [Algebra F L] {i : L}
    (hi : i * i = -1) : i ∉ Set.range (algebraMap F L) := by
  rintro ⟨c, rfl⟩
  apply IsSemireal.not_isSumSq_neg_one F
  have : c * c = -1 := (algebraMap F L).injective (by simpa using hi)
  rw [← this]; exact IsSumSq.mul_self c

universe u

/-- **Algebraic fundamental theorem of algebra.** If `F` is real closed and `L/F` is a quadratic
extension, then `L` is algebraically closed (TauCeti's
`TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension`). -/
theorem isAlgClosed_of_isRealClosed {L : Type u} [Field L] [Algebra F L] (hL : finrank F L = 2) :
    IsAlgClosed L := by
  have hq : Algebra.IsQuadraticExtension F L := ⟨hL⟩
  exact @TauCeti.RealClosure.isAlgClosed_of_isQuadraticExtension F L _ _ _ _ hq

end RealClosed

end ArtinSchreier
end DartLean
