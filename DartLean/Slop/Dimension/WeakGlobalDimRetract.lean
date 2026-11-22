module

public import DartLean.Slop.Dimension.WeakGlobalDimLocalization
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

/-!
# Weak global dimension of a ring retract

Let `C : T →+* R` be a ring homomorphism with a ring-homomorphism retraction `ε : R →+* T`
(`ε ∘ C = id`), and suppose `R` is flat as a left `T`-module via `C` (`t • r = C t * r`).  Then
**`weakGlobalDim T ≤ weakGlobalDim R`** (`weakGlobalDim_le_of_retract`).

Proof: a left `T`-module `N` becomes an `R`-module `ε^* N` through `ε`, and restricting `ε^* N`
back along `C` gives `N` again.  Restriction of scalars along `C` is exact and keeps flatness
(`isFlat_restrictScalars`: an `R`-trivialization `xᵢ = ∑ⱼ aᵢⱼ yⱼ`, `∑ᵢ C(tᵢ) aᵢⱼ = 0`, is refined
by a `T`-trivialization of each column relation `∑ᵢ tᵢ • aᵢⱼ = 0` in the flat `T`-module `R`),
so it does not raise flat dimension (`hasFlatDimensionLT_restrictScalars`), and
`fd_T N = fd_T (C^* ε^* N) ≤ fd_R (ε^* N) ≤ weakGlobalDim R`.

`isFlat_of_coords` is a convenient flatness criterion for modules with a "coordinate system"
(finitely supported `T`-linear coordinates `πᵢ` and vectors `eᵢ` with `m = ∑ πᵢ(m) eᵢ`), e.g. a
skew polynomial ring over its coefficient ring on either side.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace DartLean

namespace WeakGlobalDimRetract

section Coords

variable {R : Type u} [Ring R]

/-- **A module with finitely supported linear coordinates is flat** (it is projective, by the
dual basis lemma; here directly via the equational criterion). -/
theorem isFlat_of_coords {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    (π : ι → M →ₗ[R] R) (e : ι → M) (supp : M → Finset ι)
    (hsupp : ∀ m i, i ∉ supp m → π i m = 0)
    (hrepr : ∀ m, m = ∑ i ∈ supp m, π i m • e i) : IsFlat R M := by
  classical
  intro l f x hx
  let S : Finset ι := Finset.univ.biUnion fun i ↦ supp (x i)
  refine isTrivialRelation_of_fintype (κ := S) (fun i j ↦ π j (x i)) (fun j ↦ e j)
    (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Finset.sum_coe_sort S (fun j ↦ π j (x i) • e j),
      ← Finset.sum_subset (Finset.subset_biUnion_of_mem (fun i ↦ supp (x i)) (Finset.mem_univ i))
        (fun j _ hj ↦ by rw [hsupp _ _ hj, zero_smul])]
    exact hrepr (x i)
  · have := congrArg (π j) hx
    simpa [map_sum] using this

end Coords

section Retract

variable {T R : Type u} [Ring T] [Ring R] (C : T →+* R)

/-- **Restriction of scalars along `C` keeps flatness when `R` is a flat left `T`-module.** -/
theorem isFlat_restrictScalars
    (hR : IsFlat T ((ModuleCat.restrictScalars C).obj (ModuleCat.of R R)))
    (M : ModuleCat.{u} R) (hM : IsFlat R M) : IsFlat T ((ModuleCat.restrictScalars C).obj M) := by
  classical
  intro l f x hx
  have hx' : ∑ i, C (f i) • (x i : M) = 0 := hx
  obtain ⟨k, a, y, hxa, ha⟩ := hM hx'
  have hrel : ∀ j, ∑ i, f i •
      (show (ModuleCat.restrictScalars C).obj (ModuleCat.of R R) from a i j) = 0 := fun j ↦ ha j
  choose k' b z hzb hb using fun j ↦ hR (hrel j)
  refine isTrivialRelation_of_fintype (κ := Σ j : Fin k, Fin (k' j))
    (fun i jm ↦ b jm.1 i jm.2) (fun jm ↦ (show M from (show R from z jm.1 jm.2) • y jm.1))
    (fun i ↦ ?_) (fun jm ↦ hb jm.1 jm.2)
  change (x i : M) = ∑ jm : (Σ j : Fin k, Fin (k' j)), C (b jm.1 i jm.2) • ((show R from z jm.1 jm.2) • y jm.1)
  rw [hxa i, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := hzb j i
  change a i j = ∑ m, C (b j i m) * (show R from z j m) at h
  rw [h, Finset.sum_smul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_smul _ _ _

/-- **Restriction of scalars along `C` does not raise flat dimension** when `R` is a flat left
`T`-module. -/
theorem hasFlatDimensionLT_restrictScalars
    (hR : IsFlat T ((ModuleCat.restrictScalars C).obj (ModuleCat.of R R))) :
    ∀ (n : ℕ) (M : ModuleCat.{u} R), HasFlatDimensionLT n M →
      HasFlatDimensionLT n ((ModuleCat.restrictScalars C).obj M)
  | 0, M, h => (ModuleCat.restrictScalars C).map_isZero h
  | n + 1, M, ⟨F, f, hF, hf, hk⟩ => by
    refine ⟨(ModuleCat.restrictScalars C).obj F, (ModuleCat.restrictScalars C).map f,
      isFlat_restrictScalars C hR F hF, ?_, ?_⟩
    · rw [ModuleCat.epi_iff_surjective] at hf ⊢
      exact hf
    · exact hasFlatDimensionLT_of_iso n (PreservesKernel.iso (ModuleCat.restrictScalars C) f)
        (hasFlatDimensionLT_restrictScalars hR n _ hk)

omit [Ring R] in
/-- Comparison of flat dimensions from a comparison of the bounds `HasFlatDimensionLT`. -/
theorem flatDimension_le_of_forall {R : Type u} [Ring R] {A : ModuleCat.{u} T}
    {B : ModuleCat.{u} R} (h : ∀ n, HasFlatDimensionLT n B → HasFlatDimensionLT n A) :
    flatDimension A ≤ flatDimension B :=
  sInf_le_sInf fun _ hd i hi ↦ h i (hd i hi)

/-- **Weak global dimension of a ring retract.**  If `ε ∘ C = id` for ring homomorphisms
`C : T →+* R`, `ε : R →+* T`, and `R` is flat as a left `T`-module via `C`, then
`weakGlobalDim T ≤ weakGlobalDim R`. -/
theorem weakGlobalDim_le_of_retract (ε : R →+* T) (hεC : ∀ t, ε (C t) = t)
    (hR : IsFlat T ((ModuleCat.restrictScalars C).obj (ModuleCat.of R R))) :
    weakGlobalDim T ≤ weakGlobalDim R := by
  refine iSup_le fun N ↦ ?_
  let N' : ModuleCat.{u} R := (ModuleCat.restrictScalars ε).obj N
  let e : (ModuleCat.restrictScalars C).obj N' ≅ N :=
    (ModuleCat.restrictScalarsComp'App C ε (ε.comp C) rfl N).symm ≪≫
      ModuleCat.restrictScalarsId'App (ε.comp C) (RingHom.ext hεC) N
  exact (flatDimension_le_of_forall fun n h ↦ hasFlatDimensionLT_of_iso n e
    (hasFlatDimensionLT_restrictScalars C hR n N' h)).trans
    (le_iSup (fun M : ModuleCat.{u} R ↦ flatDimension M) N')

end Retract

end WeakGlobalDimRetract

end DartLean
