module

public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.EventuallyToeplitz.Gluing
public import DartLean.Slop.Regular.CleanContinuous
public import DartLean.Slop.Injectivity.EndSelfInjective
public import DartLean.Slop.Regular.EndVonNeumannRegular
public import DartLean.Slop.Regular.MatrixClean

@[expose] public section

namespace DartLean

namespace Ster2014

/-! # Stage 1: `End_K(V)` is clean, for every vector space `V`

Stage **S1**.  This is the input to Šter's Proposition 3.1
(J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38, p. 20,
citing M. Ó Searcóid, *Perturbation of linear operators by idempotents*, Irish Math. Soc. Bull.
**39** (1997) 10–13, Prop. 3; the countable case is W. K. Nicholson & K. Varadarajan, *Countable
linear transformations are clean*, Proc. Amer. Math. Soc. **126** (1998) 61–64).

Route (all ingredients already in the repo):
* `dim V < ∞`: `MatrixClean.isClean_moduleEnd`.
* `dim V` infinite: a basis `ι` with `ι ≃ ι ⊕ ι` gives the splitting `V ≅ V ⊕ V`, so
  `EndSelfInjective.module_injective_op_moduleEnd` makes `End_K(V)ᵐᵒᵖ` self-injective, hence left
  CS (`isCSRing_of_injective`); it is von Neumann regular (`EndVNR.isVonNeumannRegular_moduleEnd`,
  `P_14` symmetric), so clean by `CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing`;
  cleanness is left-right symmetric (`P_52` is a `SymmetricRingProperty`).  This is exactly
  `Rings/R_15/Properties.lean` with `ℚ^{(ℕ)}` replaced by a general `V` (`Rings/R_15/Split.lean` for the
  splitting).
-/

/-- For an infinite type `ι`, `ι ⊕ ι ≃ ι`. -/
theorem nonempty_sum_self_equiv {ι : Type*} [Infinite ι] : Nonempty (ι ⊕ ι ≃ ι) := by
  apply Cardinal.eq.1
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk ι)]

/-- An infinite-dimensional vector space splits as `V ≅ V ⊕ V`, in the four-element form. -/
theorem exists_split_of_not_finiteDimensional (K : Type*) [Field K] (V : Type*) [AddCommGroup V]
    [Module K V] (h : ¬ FiniteDimensional K V) :
    ∃ ι₁ ι₂ π₁ π₂ : Module.End K V,
      π₁ * ι₁ = 1 ∧ π₂ * ι₂ = 1 ∧ π₁ * ι₂ = 0 ∧ π₂ * ι₁ = 0 := by
  let b := Module.Free.chooseBasis K V
  set ι := Module.Free.ChooseBasisIndex K V
  have : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact h (Module.Finite.of_basis b)
  obtain ⟨σ⟩ := nonempty_sum_self_equiv (ι := ι)
  let E : V ≃ₗ[K] V × V :=
    b.repr ≪≫ₗ Finsupp.domLCongr σ.symm ≪≫ₗ Finsupp.sumFinsuppLEquivProdFinsupp K ≪≫ₗ
      (b.repr.symm.prodCongr b.repr.symm)
  refine ⟨E.symm.toLinearMap ∘ₗ LinearMap.inl K V V, E.symm.toLinearMap ∘ₗ LinearMap.inr K V V,
    LinearMap.fst K V V ∘ₗ E.toLinearMap, LinearMap.snd K V V ∘ₗ E.toLinearMap, ?_, ?_, ?_, ?_⟩ <;>
    · ext v; simp [mul_apply_eq_comp]

/-- `IsClean` transfers from `Rᵐᵒᵖ` to `R`. -/
theorem isClean_of_isClean_op {R : Type*} [Ring R] (h : IsClean Rᵐᵒᵖ) : IsClean R := by
  intro a
  obtain ⟨e, u, he, hu, hau⟩ := h (MulOpposite.op a)
  refine ⟨e.unop, u.unop, ?_, hu.unop, ?_⟩
  · change e.unop * e.unop = e.unop
    rw [← MulOpposite.unop_mul, he.eq]
  · rw [← MulOpposite.unop_add, ← hau, MulOpposite.unop_op]

/-- **`End_K(V)` is clean for every vector space `V`** (Ó Searcóid 1997, Prop. 3;
Nicholson–Varadarajan 1998 for countable dimension). -/
theorem isClean_moduleEnd_any (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] :
    IsClean (Module.End K V) := by
  by_cases hfd : FiniteDimensional K V
  · exact MatrixClean.isClean_moduleEnd K V
  · have hinj := EndSelfInjective.module_injective_op_moduleEnd
      (exists_split_of_not_finiteDimensional K V hfd)
    have hreg : IsVonNeumannRegular (Module.End K V)ᵐᵒᵖ := by
      intro x
      obtain ⟨y, hy⟩ := EndVNR.isVonNeumannRegular_moduleEnd (K := K) (V := V) x.unop
      refine ⟨MulOpposite.op y, ?_⟩
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
      rw [← mul_assoc]; exact hy
    exact isClean_of_isClean_op
      (CleanContinuous.isClean_of_isVonNeumannRegular_of_isCSRing hreg
        (isCSRing_of_injective hinj))

/-- **Corners of `End_K(V)` are clean in the corner**: for an idempotent `g`, every `y ∈ g End(V) g`
has a clean decomposition inside the corner (`SterT54.CornerClean`).  Via the non-unital ring map
`End_K(range g) →ₙ+* End_K(V)`, `h ↦ ι ∘ h ∘ g|`, which sends `1` to `g`
(`SterT54.cornerClean_of_hom`), and `isClean_moduleEnd_any` for `range g`. -/
theorem cornerClean_moduleEnd {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {g y : Module.End K V} (hg : IsIdempotentElem g) (hy : g * y * g = y) :
    SterT54.CornerClean g y := by
  set W := LinearMap.range g
  have hgw : ∀ w : W, g w = w := fun ⟨_, x, rfl⟩ => by
    change (g * g) x = g x; rw [hg.eq]
  let φ : Module.End K W →ₙ+* Module.End K V :=
    { toFun := fun h => W.subtype ∘ₗ h ∘ₗ g.rangeRestrict
      map_mul' := fun h₁ h₂ => by
        refine LinearMap.ext fun v => ?_
        change (h₁ (h₂ (g.rangeRestrict v)) : V) =
          (h₁ (g.rangeRestrict (h₂ (g.rangeRestrict v) : V)) : V)
        congr 2
        exact (Subtype.ext (hgw _)).symm
      map_zero' := by simp
      map_add' := fun h₁ h₂ => by simp [LinearMap.add_comp, LinearMap.comp_add] }
  have h1 : φ 1 = g := by ext v; rfl
  have hy' : φ (g.rangeRestrict ∘ₗ y ∘ₗ W.subtype) = y := by
    refine LinearMap.ext fun v => ?_
    conv_rhs => rw [← hy]
    rfl
  have := SterT54.cornerClean_of_hom φ
    (isClean_moduleEnd_any K W (g.rangeRestrict ∘ₗ y ∘ₗ W.subtype))
  rwa [h1, hy'] at this

end Ster2014

end DartLean
