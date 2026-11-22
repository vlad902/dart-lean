module

public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.Rings.R_165.Properties
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import DartLean.Slop.Rings.R_192.P_93

@[expose] public section

namespace DartLean

open Polynomial

/-! # `RING_000165 = ℚ⟨x, y⟩` is left primitive (`PROP_000074`)

The argument of `R_166/Properties.lean` (DaRT's for `ℤ⟨x₀, x₁, …⟩`), with the countably many free
letters `xₙ` replaced by the words `zₙ = y xⁿ`, which form a *suffix code*: a word has at most one
factorisation `w · y xⁿ` (`n` is its number of trailing `x`'s).  Enumerate
`R ∖ {0} = {r₀, r₁, …}` and let `L = ∑ₙ R(1 - rₙ zₙ)`.

* `1 ∉ L`: if `1 = ∑_{n ∈ F} bₙ(1 - rₙ zₙ)` with all `bₙ ≠ 0`, let
  `D = maxₙ (deg bₙ + deg rₙ + n + 1)`.  In degree `D` only the terms `bₙ rₙ zₙ` attaining the
  maximum contribute (the `bₙ` have smaller degree), giving `∑ₙ (top bₙ)(top rₙ) zₙ = 0`; by the
  suffix-code property some `(top bₙ)(top rₙ) = 0`, impossible in a domain.
* Take a maximal left ideal `M ⊇ L`; `R/M` is simple, and faithful: if `a ≠ 0` kills `R/M`, then
  `a = rₙ` for some `n` and `rₙ zₙ ∈ M`, while `1 - rₙ zₙ ∈ L ⊆ M`, so `1 ∈ M`.

(This replaces Samuel's explicit module of Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
(11.23), which needs the injectivity of word-composition of `i ↦ i - 1`, `i ↦ i² + 1`.) -/

namespace R_165

local notation "F" => FreeAlgebra ℚ (Fin 2)

/-- The letter `x`. -/
noncomputable def x : F := FreeAlgebra.ι ℚ 0
/-- The letter `y`. -/
noncomputable def y : F := FreeAlgebra.ι ℚ 1
/-- The suffix-code words `zₙ = y xⁿ`. -/
noncomputable def z (n : ℕ) : F := y * x ^ n

/-- Homogenisation `xᵢ ↦ xᵢ t`. -/
noncomputable def hom : F →ₐ[ℚ] F[X] := FreeAlgebra.lift ℚ fun i => C (FreeAlgebra.ι ℚ i) * X

theorem hom_ι (i : Fin 2) : hom (FreeAlgebra.ι ℚ i) = C (FreeAlgebra.ι ℚ i) * X := by
  simp [hom]

/-- Evaluation at the central element `t = 1`. -/
noncomputable def ev1 : F[X] →+* F := eval₂RingHom' (RingHom.id _) 1 fun a => Commute.one_right a

theorem eval_one_hom (r : F) : ev1 (hom r) = r := by
  induction r using FreeAlgebra.induction with
  | grade0 q =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    simp only [ev1, eval₂RingHom'_apply, eval₂_C, RingHom.id_apply]
  | grade1 i => rw [hom_ι]; simp [ev1]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem hom_ne_zero {r : F} (hr : r ≠ 0) : hom r ≠ 0 := fun h =>
  hr (by rw [← eval_one_hom r, h, map_zero])

theorem natDegree_hom_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (hom (a * b)).natDegree = (hom a).natDegree + (hom b).natDegree := by
  rw [map_mul, natDegree_mul (hom_ne_zero ha) (hom_ne_zero hb)]

theorem leadingCoeff_hom_mul (a b : F) :
    (hom (a * b)).leadingCoeff = (hom a).leadingCoeff * (hom b).leadingCoeff := by
  rw [map_mul, leadingCoeff_mul]

theorem natDegree_hom_ι (i : Fin 2) : (hom (FreeAlgebra.ι ℚ i)).natDegree = 1 := by
  rw [hom_ι, natDegree_C_mul_X]
  exact FreeAlgebra.ι_ne_zero i

theorem leadingCoeff_hom_ι (i : Fin 2) :
    (hom (FreeAlgebra.ι ℚ i)).leadingCoeff = FreeAlgebra.ι ℚ i := by
  rw [hom_ι, leadingCoeff_C_mul_X]

theorem z_ne_zero (n : ℕ) : z n ≠ 0 :=
  mul_ne_zero (FreeAlgebra.ι_ne_zero _) (pow_ne_zero _ (FreeAlgebra.ι_ne_zero _))

theorem natDegree_hom_z (n : ℕ) : (hom (z n)).natDegree = n + 1 := by
  rw [z, y, x, map_mul, map_pow, natDegree_mul (hom_ne_zero (FreeAlgebra.ι_ne_zero _))
    (pow_ne_zero _ (hom_ne_zero (FreeAlgebra.ι_ne_zero _))), natDegree_pow,
    natDegree_hom_ι, natDegree_hom_ι]
  ring

theorem leadingCoeff_hom_z (n : ℕ) : (hom (z n)).leadingCoeff = z n := by
  rw [z, y, x, map_mul, map_pow, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_hom_ι,
    leadingCoeff_hom_ι]

/-! ### The suffix code `y xⁿ` -/

/-- The monoid-algebra model. -/
noncomputable abbrev e : F ≃ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

/-- The word `y xⁿ`. -/
def Z (n : ℕ) : FreeMonoid (Fin 2) := FreeMonoid.of 1 * FreeMonoid.of 0 ^ n

theorem e_z (n : ℕ) : e (z n) = MonoidAlgebra.single (Z n) 1 := by
  simp [e, z, x, y, Z, FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single]

theorem list_aux : ∀ (n m : ℕ) (a b : List (Fin 2)),
    List.replicate n 0 ++ 1 :: a = List.replicate m 0 ++ 1 :: b → n = m
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, _, _, h => by simp [List.replicate_succ] at h
  | n + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | n + 1, m + 1, a, b, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    rw [list_aux n m a b h]

theorem Z_ne (d w : FreeMonoid (Fin 2)) {n m : ℕ} (h : n ≠ m) : d * Z n ≠ w * Z m := fun hc => by
  have := congrArg (fun u => (FreeMonoid.toList u).reverse) hc
  simp only [Z, FreeMonoid.toList_mul, DartLean.R_192.toList_of_pow, FreeMonoid.toList_of, List.reverse_append,
    List.reverse_cons, List.reverse_replicate, List.append_assoc, List.singleton_append] at this
  exact h (list_aux n m _ _ this)

theorem coeff_sum_mul_z (S : Finset ℕ) (h : ℕ → F) {m : ℕ} (hm : m ∈ S) (w : FreeMonoid (Fin 2)) :
    (e (∑ n ∈ S, h n * z n)).coeff (w * Z m) = (e (h m)).coeff w := by
  classical
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
  · rw [show e (h m * z m) = e (h m) * e (z m) from map_mul e _ _, e_z,
      MonoidAlgebra.coeff_mul_single_mul, mul_one]
  · intro n _ hnm
    rw [show e (h n * z n) = e (h n) * e (z n) from map_mul e _ _, e_z]
    exact MonoidAlgebra.coeff_mul_single_of_forall_mul_ne _ _ fun d => Z_ne d w hnm
  · intro hmS
    exact absurd hm hmS

theorem eq_zero_of_sum_mul_z_eq_zero (S : Finset ℕ) (h : ℕ → F)
    (hsum : ∑ n ∈ S, h n * z n = 0) {m : ℕ} (hm : m ∈ S) : h m = 0 := by
  apply e.injective
  rw [map_zero]
  apply MonoidAlgebra.coeff_injective
  ext w
  rw [← coeff_sum_mul_z S h hm w, hsum, map_zero]
  rfl

/-- The left ideal `∑ₙ R(1 - rₙ zₙ)` is proper. -/
theorem one_notMem_span (r : ℕ → F) (hr : ∀ n, r n ≠ 0) :
    (1 : F) ∉ Ideal.span (Set.range fun n => 1 - r n * z n) := by
  classical
  intro h1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  set S := c.support with hS
  have hsum : ∑ n ∈ S, c n * (1 - r n * z n) = 1 := hc
  have hSne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hSe
    rw [hSe, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hcne : ∀ n ∈ S, c n ≠ 0 := fun n hn => Finsupp.mem_support_iff.mp hn
  obtain ⟨m, hmS, hmax⟩ :=
    S.exists_max_image (fun n => (hom (c n)).natDegree + (hom (r n)).natDegree + (n + 1)) hSne
  set D := (hom (c m)).natDegree + (hom (r m)).natDegree + (m + 1) with hD
  have hsplit : ∑ n ∈ S, c n - ∑ n ∈ S, c n * r n * z n = 1 := by
    rw [← Finset.sum_sub_distrib]
    simpa [mul_sub, mul_assoc] using hsum
  have hcoeff := congrArg (fun t => (hom t).coeff D) hsplit
  simp only [map_sub, map_sum, coeff_sub, finsetSum_coeff] at hcoeff
  have hA : ∑ n ∈ S, (hom (c n)).coeff D = 0 := Finset.sum_eq_zero fun n hn =>
    coeff_eq_zero_of_natDegree_lt (by have := hmax n hn; omega)
  set h : ℕ → F := fun n =>
    if (hom (c n)).natDegree + (hom (r n)).natDegree + (n + 1) = D then
      (hom (c n)).leadingCoeff * (hom (r n)).leadingCoeff else 0 with hh
  have hB : ∀ n ∈ S, (hom (c n * r n * z n)).coeff D = h n * z n := by
    intro n hn
    have hcr : c n * r n ≠ 0 := mul_ne_zero (hcne n hn) (hr n)
    have hdegn : (hom (c n * r n * z n)).natDegree =
        (hom (c n)).natDegree + (hom (r n)).natDegree + (n + 1) := by
      rw [natDegree_hom_mul hcr (z_ne_zero n), natDegree_hom_mul (hcne n hn) (hr n),
        natDegree_hom_z]
    by_cases heq : (hom (c n)).natDegree + (hom (r n)).natDegree + (n + 1) = D
    · have hDn : (hom (c n * r n * z n)).natDegree = D := by rw [hdegn, heq]
      rw [← hDn, coeff_natDegree, leadingCoeff_hom_mul, leadingCoeff_hom_mul, leadingCoeff_hom_z]
      simp only [hh, heq, ite_true]
    · have hlt : (hom (c n * r n * z n)).natDegree < D := by
        have := hmax n hn
        rw [hdegn]
        omega
      rw [coeff_eq_zero_of_natDegree_lt hlt]
      simp only [hh, heq, ite_false, zero_mul]
  have h1D : (hom 1).coeff D = 0 := by
    rw [map_one, coeff_one]
    simp only [ite_eq_right_iff]
    omega
  rw [hA, Finset.sum_congr rfl hB, h1D, zero_sub, neg_eq_zero] at hcoeff
  have hm0 := eq_zero_of_sum_mul_z_eq_zero S h hcoeff hmS
  have hm0' : (hom (c m)).leadingCoeff * (hom (r m)).leadingCoeff = 0 := by
    have := hm0; simp only [hh, ← hD, ite_true] at this; exact this
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (hom_ne_zero (hcne m hmS)))
    (leadingCoeff_ne_zero.mpr (hom_ne_zero (hr m))) hm0'

end R_165

open R_165 in
/-- **`RING_000165 = ℚ⟨x, y⟩` is left primitive** (`PROP_000074`, DART side `2`). -/
@[dart_ring_property]
theorem P_74_left_R_165 : P_74.left R_165 := by
  change ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (FreeAlgebra ℚ (Fin 2)) M),
    IsSimpleModule (FreeAlgebra ℚ (Fin 2)) M ∧ FaithfulSMul (FreeAlgebra ℚ (Fin 2)) M
  have : Countable (FreeAlgebra ℚ (Fin 2)) := P_149_R_165
  have : Nonempty {t : FreeAlgebra ℚ (Fin 2) // t ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨r, hr⟩ := exists_surjective_nat {t : FreeAlgebra ℚ (Fin 2) // t ≠ 0}
  set L : Ideal (FreeAlgebra ℚ (Fin 2)) :=
    Ideal.span (Set.range fun n => 1 - (r n : FreeAlgebra ℚ (Fin 2)) * z n) with hL
  have hLtop : L ≠ ⊤ := fun htop =>
    one_notMem_span (fun n => (r n : FreeAlgebra ℚ (Fin 2))) (fun n => (r n).property) (by
      rw [← hL, htop]; exact Submodule.mem_top)
  obtain ⟨M, hM, hLM⟩ := Ideal.exists_le_maximal L hLtop
  refine ⟨FreeAlgebra ℚ (Fin 2) ⧸ M, inferInstance, inferInstance,
    isSimpleModule_iff_isCoatom.mpr hM.out, ⟨fun {a b} hab => ?_⟩⟩
  by_contra hne
  obtain ⟨n, hn⟩ := hr ⟨a - b, sub_ne_zero.mpr hne⟩
  have hrn : (r n : FreeAlgebra ℚ (Fin 2)) = a - b := congrArg Subtype.val hn
  have hk := hab (Submodule.Quotient.mk (z n))
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul,
    ← sub_mul, ← hrn] at hk
  have h1 : 1 - (r n : FreeAlgebra ℚ (Fin 2)) * z n ∈ M := hLM (Ideal.subset_span ⟨n, rfl⟩)
  have : (1 : FreeAlgebra ℚ (Fin 2)) ∈ M := by
    have := add_mem h1 hk
    rwa [sub_add_cancel] at this
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr this)

/-- **`RING_000165 = ℚ⟨x, y⟩` is right primitive** (`PROP_000074`, DART side `3`), from the left
cell along the word-reversal involution (`P_163_R_165`). -/
@[dart_ring_property]
theorem P_74_right_R_165 : P_74.right R_165 := by
  obtain ⟨s⟩ := P_163_R_165
  let := s
  exact P_74.well_defined starRingEquiv P_74_left_R_165

end DartLean
