module

public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import DartLean.Slop.Dimension.ArtinianLocalGlobalDim
public import Mathlib.RingTheory.Morita.Matrix

@[expose] public section

/-! # Weak global dimension of matrix rings (lower bound)

`MatrixGlobalDim.lean` transports *projective* dimension along the Morita equivalence
`ModuleCat.matrixEquivalence`; for the weak global dimension of a non-Noetherian `R` one needs
flatness instead, and flatness here is Lazard's equational criterion (`DartLean.IsFlat`), not a
categorical notion.  The inverse functor `M ↦ Eᵢᵢ M` preserves it by a direct computation
(`isFlat_toModuleCat_obj`): a trivialization `xₗ = ∑ⱼ aₗⱼ yⱼ` over `Mₙ(R)` becomes
`xₗ = Eᵢᵢ xₗ = ∑_{j,q} (aₗⱼ)ᵢq · (Eᵢq yⱼ)` over `R`.  Being half of an equivalence it is exact, so
it does not raise flat dimension, and every `R`-module is `Eᵢᵢ` of its column module:

* `weakGlobalDim_le_of_weakGlobalDim_matrix_le` — `w.gl.dim Mₙ(R) ≤ m ⟹ w.gl.dim R ≤ m`;
* `weakGlobalDim_matrix_eq_top` — `w.gl.dim R = ∞ ⟹ w.gl.dim Mₙ(R) = ∞`.
-/

universe u

open CategoryTheory Limits Matrix

namespace DartLean

namespace MatrixWeakGlobalDim

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem single_mul_eq_sum (i : ι) (A : Matrix ι ι R) :
    single i i (1 : R) * A = ∑ q, A i q • single i q (1 : R) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, Matrix.mul_apply, smul_eq_mul]
  by_cases hr : i = r
  · subst hr; simp [Finset.sum_ite_eq, eq_comm]
  · simp [hr]

/-- **`M ↦ Eᵢᵢ M` preserves flatness** (equational criterion), for a module `M` over `Mₙ(R)`
with a compatible `R`-action. -/
theorem isFlat_toModuleCatObj (i : ι) (M : Type*) [AddCommGroup M] [Module (Matrix ι ι R) M]
    [Module R M] [IsScalarTower R (Matrix ι ι R) M] (hM : IsFlat (Matrix ι ι R) M) :
    IsFlat R (MatrixModCat.toModuleCatObj R M i) := by
  classical
  have hsc : ∀ (r : R) (m : M), r • m = (r • (1 : Matrix ι ι R)) • m := fun r m => by
    rw [smul_assoc, one_smul]
  intro l f x hx
  have hx' : ∑ t, (f t • (1 : Matrix ι ι R)) • (x t : M) = 0 := by
    have hx0 : ∑ t, f t • (x t : M) = 0 := by
      have := congrArg Subtype.val hx
      simpa [Submodule.coe_sum] using this
    rw [← hx0]
    exact Finset.sum_congr rfl fun t _ => (hsc _ _).symm
  obtain ⟨k, a, y, hxa, ha⟩ := hM hx'
  have hmemE : ∀ (j : Fin k) (q : ι),
      single i q (1 : R) • y j ∈ MatrixModCat.toModuleCatObj R M i := fun j q =>
    (MatrixModCat.mem_toModuleCatObj i).mpr ⟨single i q (1 : R) • y j, by
      rw [← mul_smul, single_mul_single_same, mul_one]⟩
  let z : Fin k × ι → MatrixModCat.toModuleCatObj R M i := fun jq =>
    ⟨single i jq.2 (1 : R) • y jq.1, hmemE jq.1 jq.2⟩
  refine isTrivialRelation_of_fintype (κ := Fin k × ι) (fun t jq => a t jq.1 i jq.2) z
    (fun t => ?_) (fun jq => ?_)
  · apply Subtype.ext
    obtain ⟨w, hw⟩ := (MatrixModCat.mem_toModuleCatObj i).mp (x t).property
    have hxt : (x t : M) = ∑ j, a t j • y j := hxa t
    have hE : (x t : M) = single i i (1 : R) • (x t : M) := by
      rw [← hw, ← mul_smul, single_mul_single_same, mul_one]
    rw [Submodule.coe_sum, Fintype.sum_prod_type, hE, hxt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_smul, single_mul_eq_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Submodule.coe_smul, hsc, ← mul_smul, smul_one_mul]
  · have := congrFun (congrFun (ha jq.1) i) jq.2
    simpa [Matrix.sum_apply, Matrix.smul_apply] using this

/-- `isFlat_toModuleCatObj` for the functor `MatrixModCat.toModuleCat`. -/
theorem isFlat_toModuleCat_obj (i : ι) (M : ModuleCat.{u} (Matrix ι ι R))
    (hM : IsFlat (Matrix ι ι R) M) : IsFlat R ((MatrixModCat.toModuleCat R i).obj M) := by
  let _ : Module R M := Module.compHom M (Matrix.scalar (α := R) ι)
  have : IsScalarTower R (Matrix ι ι R) M := MatrixModCat.isScalarTower_toModuleCat R M
  have h : IsFlat R (MatrixModCat.toModuleCatObj R M i) := isFlat_toModuleCatObj i M hM
  intro l f x hx
  exact h hx

variable (R) in
/-- `Eᵢᵢ(-)` does not raise flat dimension. -/
theorem hasFlatDimensionLT_toModuleCat_obj [Nonempty ι] (i : ι) :
    ∀ (n : ℕ) (M : ModuleCat.{u} (Matrix ι ι R)), HasFlatDimensionLT n M →
      HasFlatDimensionLT n ((MatrixModCat.toModuleCat R i).obj M)
  | 0, M, h => by
    let e := ModuleCat.matrixEquivalence.{u, 0, u} R i
    have := e.inverse.additive_of_preserves_binary_products
    exact e.inverse.map_isZero h
  | n + 1, M, ⟨F, f, hF, hf, hk⟩ => by
    let e := ModuleCat.matrixEquivalence.{u, 0, u} R i
    have := e.inverse.additive_of_preserves_binary_products
    refine ⟨(MatrixModCat.toModuleCat R i).obj F, (MatrixModCat.toModuleCat R i).map f,
      isFlat_toModuleCat_obj i F hF, e.inverse.map_epi f, ?_⟩
    exact hasFlatDimensionLT_of_iso n (PreservesKernel.iso e.inverse f)
      (hasFlatDimensionLT_toModuleCat_obj i n _ hk)

/-- **`w.gl.dim Mₙ(R) ≤ m ⟹ w.gl.dim R ≤ m`.** -/
theorem weakGlobalDim_le_of_weakGlobalDim_matrix_le [Nonempty ι] {m : ℕ}
    (h : weakGlobalDim (Matrix ι ι R) ≤ m) : weakGlobalDim R ≤ m := by
  rw [weakGlobalDim_le_natCast_iff] at h ⊢
  intro N
  let i : ι := Classical.arbitrary ι
  let e := ModuleCat.matrixEquivalence.{u, 0, u} R i
  have h1 := hasFlatDimensionLT_toModuleCat_obj R i (m + 1) _ (h (e.functor.obj N))
  exact hasFlatDimensionLT_of_iso (m + 1) (e.unitIso.app N).symm h1

/-- **`w.gl.dim R = ∞ ⟹ w.gl.dim Mₙ(R) = ∞`.** -/
theorem weakGlobalDim_matrix_eq_top [Nonempty ι] (h : weakGlobalDim R = ⊤) :
    weakGlobalDim (Matrix ι ι R) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  have := weakGlobalDim_le_of_weakGlobalDim_matrix_le hm
  rw [h] at this
  exact absurd this (not_le.mpr (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m)))

end MatrixWeakGlobalDim

end DartLean
