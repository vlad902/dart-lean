module

public import DartLean.Slop.Rings.R_189.Basis
public import DartLean.Slop.Rings.R_189.Krull
public import DartLean.Slop.Dimension.ClassicalKrullChain
public import DartLean.Slop.Rings.R_189.Properties
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

open Cardinal

namespace DartLean

namespace R_189

/-- There are `𝔠` vertices: nonempty finite subsets of `ℝ`. -/
theorem mk_Vert189 : #Vert189 = 𝔠 := by
  refine le_antisymm ?_ ?_
  · refine (mk_subtype_le _).trans ?_
    rw [mk_finset_of_infinite, mk_real]
  · rw [← mk_real]
    exact mk_le_of_injective (f := fun r : ℝ => (⟨{r}, Finset.singleton_nonempty r⟩ : Vert189))
      fun r s h => by simpa using congrArg Subtype.val h

/-- The vertex idempotents are pairwise distinct: `v v = v ≠ 0` while `v w = 0`. -/
theorem pv_injective : Function.Injective S189.pv := fun v w h => by
  by_contra hvw
  have h1 := S189.v_diff v w hvw
  rw [← h, S189.v_same] at h1
  exact pv_ne_zero v h1

end R_189

/-- **`RING_000189` has cardinality `𝔠`** (`DIM_000003`).  `R_189` is a quotient of the free
`ℚ`-algebra on the `𝔠` vertex and edge generators, and the `𝔠` vertex idempotents are pairwise
distinct. -/
@[dart_ring_fact]
theorem R_189_card_eq : Cardinal.mk R_189 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have hG : #Gen189 ≤ 𝔠 := by
      refine (mk_le_of_injective (f := fun x : Gen189 => match x with
        | .vert v => ((0 : Fin 3), (v, v))
        | .edge e => ((1 : Fin 3), e.val)
        | .star e => ((2 : Fin 3), e.val)) ?_).trans ?_
      · rintro (v | e | e) (v' | e' | e') h <;>
          simp only [Prod.mk.injEq, Fin.reduceEq, false_and, true_and] at h
        · rw [h.1]
        · rw [Subtype.ext h]
        · rw [Subtype.ext h]
      · simp only [mk_prod, lift_id, R_189.mk_Vert189]
        rw [mul_eq_self aleph0_le_continuum]
        exact mul_le_of_le aleph0_le_continuum
          ((lt_aleph0_of_finite (Fin 3)).le.trans aleph0_le_continuum) le_rfl
    refine (mk_le_of_surjective (RingQuot.mkAlgHom_surjective ℚ Rel189)).trans ?_
    refine (FreeAlgebra.cardinalMk_le_max_lift _ _).trans ?_
    simp only [Cardinal.mkRat, lift_id]
    exact max_le (max_le aleph0_le_continuum hG) aleph0_le_continuum
  · rw [← R_189.mk_Vert189]
    exact mk_le_of_injective R_189.pv_injective

section
/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000189`: `∞`.**  `R_189` is prime
and `log : F((0, ∞)) → F(ℝ)` induces a surjective endomorphism with nonzero kernel, so the kernels
of its iterates form an infinite strictly increasing chain of primes. -/
@[dart_ring_fact]
theorem R_189_krullDim_eq : ringClassicalKrullDim R_189 = ⊤ :=
  ringClassicalKrullDim_eq_top_of_surjective_endo R_189.P_9_R_189
    (R_189.logHom : R_189 →+* R_189) R_189.logHom_surjective R_189.logHom_vNeg
    (R_189.pv_ne_zero _)
end

end DartLean
