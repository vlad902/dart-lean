module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Lifting a coprime factorization of the constant term of a power series

If `f ∈ A⟦X⟧` has constant term `b * c` with `b, c` coprime in `A`, then `f = g * h` with
`g(0) = b`, `h(0) = c` (a Hensel-type lifting; no completeness hypothesis is needed because
`A⟦X⟧` is `X`-adically complete by construction).  Writing `r b + s c = 1`, the coefficients are
defined recursively by `gₙ = s eₙ`, `hₙ = r eₙ` with `eₙ = fₙ - ∑_{0<i<n} gᵢ h_{n-i}`.
-/

namespace DartLean.PowerSeriesCoprimeSplit

open PowerSeries

variable {A : Type*} [CommRing A]

/-- The recursive coefficient pairs `(gₙ, hₙ)`. -/
noncomputable def seq (f : A⟦X⟧) (b c r s : A) : ℕ → A × A
  | 0 => (b, c)
  | n + 1 =>
    let e := coeff (n + 1) f - ∑ i : Fin n, (seq f b c r s (i + 1)).1 * (seq f b c r s (n - i)).2
    (s * e, r * e)
decreasing_by all_goals omega

theorem seq_zero (f : A⟦X⟧) (b c r s : A) : seq f b c r s 0 = (b, c) := by
  rw [seq]

theorem seq_succ (f : A⟦X⟧) (b c r s : A) (n : ℕ) :
    seq f b c r s (n + 1) =
      (s * (coeff (n + 1) f - ∑ i ∈ Finset.range n,
          (seq f b c r s (i + 1)).1 * (seq f b c r s (n - i)).2),
        r * (coeff (n + 1) f - ∑ i ∈ Finset.range n,
          (seq f b c r s (i + 1)).1 * (seq f b c r s (n - i)).2)) := by
  rw [seq]
  simp only [Fin.sum_univ_eq_sum_range (fun i ↦ (seq f b c r s (i + 1)).1 *
    (seq f b c r s (n - i)).2) n]

theorem exists_mul_of_isCoprime (f : A⟦X⟧) {b c : A} (hbc : IsCoprime b c)
    (h0 : constantCoeff f = b * c) :
    ∃ g h : A⟦X⟧, f = g * h ∧ constantCoeff g = b ∧ constantCoeff h = c := by
  obtain ⟨r, s, hrs⟩ := hbc
  set G : A⟦X⟧ := mk fun n ↦ (seq f b c r s n).1 with hG
  set H : A⟦X⟧ := mk fun n ↦ (seq f b c r s n).2 with hH
  refine ⟨G, H, ?_, ?_, ?_⟩
  · ext n
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff i G * coeff j H)]
    rcases n with _ | n
    · simp [hG, hH, seq_zero, ← h0]
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [hG, hH, coeff_mk, Nat.sub_zero, Nat.sub_self, seq_zero]
      rw [seq_succ]
      simp only [show ∀ i, n + 1 - (i + 1) = n - i from fun i ↦ by omega]
      set e := coeff (n + 1) f - ∑ i ∈ Finset.range n,
        (seq f b c r s (i + 1)).1 * (seq f b c r s (n - i)).2
      have he : e = coeff (n + 1) f - ∑ i ∈ Finset.range n,
        (seq f b c r s (i + 1)).1 * (seq f b c r s (n - i)).2 := rfl
      have : b * (r * e) + s * e * c = e := by linear_combination e * hrs
      linear_combination (-1 : A) * this - he
  · rw [← coeff_zero_eq_constantCoeff_apply, hG, coeff_mk, seq_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, hH, coeff_mk, seq_zero]


/-- If `f g` multiply to `C a + X`, their constant terms are comaximal (read off the
`X`-coefficient). -/
theorem isCoprime_constantCoeff_of_mul_eq {a : A} {f g : A⟦X⟧} (h : f * g = C a + X) :
    IsCoprime (constantCoeff f) (constantCoeff g) := by
  have h1 := congrArg (coeff 1) h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i f * coeff j g), Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [map_add, coeff_C, one_ne_zero, ↓reduceIte, coeff_one_X, zero_add, Nat.sub_zero,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h1
  exact ⟨coeff 1 g, coeff 1 f, by linear_combination h1⟩

/-- **`C a + X` has no factorization into irreducibles** as soon as every factorization
`a = ∏ cᵢ` of `a` into factors that are each comaximal with their cofactor has a factor that
splits further as a product of two comaximal nonunits.  (An irreducible factor of `C a + X` has a
constant term which is comaximal with the complementary constant term, and which cannot split
comaximally by `exists_mul_of_isCoprime`.) -/
theorem not_exists_irreducible_prod_C_add_X {a : A}
    (h : ∀ L : List A, L.prod = a → (∀ c ∈ L, ∃ w, c * w = a ∧ IsCoprime c w) →
      ∃ c ∈ L, ∃ u v : A, c = u * v ∧ IsCoprime u v ∧ ¬ IsUnit u ∧ ¬ IsUnit v) :
    ¬ ∃ L : List A⟦X⟧, (∀ f ∈ L, Irreducible f) ∧ L.prod = C a + X := by
  classical
  rintro ⟨L, hirr, hprod⟩
  have hprod0 : (L.map constantCoeff).prod = a := by
    rw [← map_list_prod, hprod, map_add, constantCoeff_C, constantCoeff_X, add_zero]
  obtain ⟨c, hc, u, v, hcuv, huv, hu, hv⟩ := h (L.map constantCoeff) hprod0 (by
    intro c hc
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    have hfe : f * (L.erase f).prod = C a + X := by rw [List.prod_erase hf, hprod]
    refine ⟨constantCoeff (L.erase f).prod, ?_, isCoprime_constantCoeff_of_mul_eq hfe⟩
    rw [← map_mul, hfe, map_add, constantCoeff_C, constantCoeff_X, add_zero])
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
  obtain ⟨g, k, hgk, hg, hk⟩ := exists_mul_of_isCoprime f huv hcuv
  rcases (hirr f hf).isUnit_or_isUnit hgk with hu' | hu'
  · exact hu (hg ▸ hu'.map constantCoeff)
  · exact hv (hk ▸ hu'.map constantCoeff)

end DartLean.PowerSeriesCoprimeSplit
