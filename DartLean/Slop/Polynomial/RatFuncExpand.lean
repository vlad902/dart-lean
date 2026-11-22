module

public import TauCeti.FieldTheory.RatFunc.PowerTower

@[expose] public section

namespace DartLean

/-! # `r(X) ↦ r(X²)` on a rational function field

The Frobenius-like endomorphism `σ : K(X) → K(X)`, `r(X) ↦ r(X²)`, together with the
computation of its range and index.  It is the standard witness for "a field endomorphism
that is not an automorphism, of finite index": `[K(X) : σ(K(X))] = 2`.

Used by `RING_000038`'s parameter witness; `RING_000021`/`RING_000073` use the `K = ℚ`
special case under the name `alphaRat`.
-/

/-- `r(X) ↦ r(X²)` on `K(X)`: the unique extension of `Polynomial.expand K 2` to the field of
fractions. -/
noncomputable def expandTwoRatFunc (K : Type*) [Field K] : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := Polynomial K) (K := RatFunc K) (L := RatFunc K)
    (g := (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.expand K 2).toRingHom)
    (by
      rw [RingHom.coe_comp]
      exact (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp
        (Polynomial.expand_injective (by norm_num)))

@[simp] theorem expandTwoRatFunc_algebraMap {K : Type*} [Field K] (q : Polynomial K) :
    expandTwoRatFunc K (algebraMap (Polynomial K) (RatFunc K) q)
      = algebraMap (Polynomial K) (RatFunc K) (Polynomial.expand K 2 q) :=
  IsFractionRing.lift_algebraMap _ q

theorem expandTwoRatFunc_X {K : Type*} [Field K] :
    expandTwoRatFunc K (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc K) ^ 2 := by
  rw [← RatFunc.algebraMap_X, expandTwoRatFunc_algebraMap, Polynomial.expand_X, map_pow]

theorem expandTwoRatFunc_algebraMap_coeff {K : Type*} [Field K] (x : K) :
    expandTwoRatFunc K (algebraMap K (RatFunc K) x) = algebraMap K (RatFunc K) x := by
  rw [IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), expandTwoRatFunc_algebraMap,
    Polynomial.algebraMap_eq, Polynomial.expand_C]

/-- **The range of `r ↦ r(X²)` is `K(X²)`.**  The inclusion `K(X²) ⊆ range` is `X² = σ(X)`; the
reverse one is the observation that `{r | σ(r) ∈ K(X²)}` is an intermediate field containing `X`,
hence everything (`RatFunc.adjoin_X`). -/
theorem fieldRange_expandTwoRatFunc (K : Type*) [Field K] :
    (expandTwoRatFunc K).fieldRange
      = (IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ 2}).toSubfield := by
  set E := IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ 2} with hE
  have hXsq : (RatFunc.X : RatFunc K) ^ 2 ∈ E :=
    IntermediateField.subset_adjoin _ _ rfl
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    have hcomap : ∀ x : K,
        algebraMap K (RatFunc K) x ∈ Subfield.comap (expandTwoRatFunc K) E.toSubfield := by
      intro x
      rw [Subfield.mem_comap, expandTwoRatFunc_algebraMap_coeff]
      exact E.algebraMap_mem x
    set T : IntermediateField K (RatFunc K) :=
      (Subfield.comap (expandTwoRatFunc K) E.toSubfield).toIntermediateField hcomap with hT
    have hXT : (RatFunc.X : RatFunc K) ∈ T := by
      change expandTwoRatFunc K (RatFunc.X : RatFunc K) ∈ E.toSubfield
      rw [expandTwoRatFunc_X]
      exact hXsq
    have htop : T = ⊤ := by
      refine top_le_iff.mp ?_
      rw [← RatFunc.adjoin_X (K := K)]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hXT)
    have : r ∈ T := htop ▸ IntermediateField.mem_top
    exact this
  · have hcst : ∀ x : K, algebraMap K (RatFunc K) x ∈ (expandTwoRatFunc K).fieldRange :=
      fun x => ⟨algebraMap K (RatFunc K) x, expandTwoRatFunc_algebraMap_coeff x⟩
    set F : IntermediateField K (RatFunc K) :=
      (expandTwoRatFunc K).fieldRange.toIntermediateField hcst with hF
    have hEF : E ≤ F :=
      IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨RatFunc.X, expandTwoRatFunc_X⟩)
    intro y hy
    exact hEF hy

theorem finrank_fieldRange_expandTwoRatFunc (K : Type*) [Field K] :
    Module.finrank ↥(expandTwoRatFunc K).fieldRange (RatFunc K) = 2 := by
  rw [fieldRange_expandTwoRatFunc K]
  exact TauCeti.RatFunc.finrank_adjoin_X_pow K 2

end DartLean
