module

public import DartLean.Slop.CommutativeAlgebra.GorensteinCompletionIdeal
public import DartLean.Slop.Completion.RegularCompletionIdeal
public import MathlibPRs.PR46236.RingTheory.CompleteIntersection.Basic

@[expose] public section

/-! # Completing a local complete intersection at an arbitrary proper ideal

`isCompleteIntersectionLocalRing_adicCompletion`: if `R` is a (Noetherian) local complete
intersection and `I ≠ ⊤`, then `R̂_I` is again one.  The numeric definition
`ε₁ + dim = μ(𝔪)` (mathlib PR #46236) is checked invariant by invariant along the flat local map
`R → R̂_I`, which has `𝔪 R̂_I = 𝔪_{R̂_I}` and the same residue field:

* `ε₁`: `epsilon1_eq_of_flat` — the Koszul `H₁` base-changes along a flat map (this generalizes
  PR #46236's `AdicCompletion.epsilon1_eq` from the `𝔪`-adic completion);
* `μ(𝔪)`: `R ⧸ 𝔪² ≅ R̂_I ⧸ 𝔪² R̂_I` (`quotientMap_bijective`);
* `dim`: flat maps have going down and the closed fibre is a field, so
  `TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq` applies. -/

namespace DartLean

universe u

open IsLocalRing RingTheory.Sequence CategoryTheory

section Local

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B]

/-- `ε₁` is invariant along a flat local map `A → B` with `𝔪_A B = 𝔪_B` and `μ(𝔪_B) = μ(𝔪_A)`
(the proof of PR #46236's `AdicCompletion.epsilon1_eq`, for a general such `B`). -/
theorem epsilon1_eq_of_flat (f : A →+* B) (flat : f.Flat)
    (eqmap : maximalIdeal B = (maximalIdeal A).map f)
    (sprkeq : (maximalIdeal B).spanFinrank = (maximalIdeal A).spanFinrank) :
    epsilon1 B = epsilon1 A := by
  let := f.toAlgebra
  let l := (Submodule.FG.finite_generators (maximalIdeal A).fg_of_isNoetherianRing).toFinset.toList
  let l' := l.map (algebraMap A B)
  have eq1 : Ideal.ofList l = maximalIdeal A := by
    simpa [l, Ideal.ofList] using (maximalIdeal A).span_generators
  have eq2 : Ideal.ofList l' = maximalIdeal B := by
    simp only [← Ideal.map_ofList, eq1, l', eqmap]
    rfl
  have len1 : l.length = (maximalIdeal A).spanFinrank := by
    simp only [Finset.length_toList, l, ← Set.ncard_eq_toFinset_card,
      Submodule.FG.generators_ncard (maximalIdeal A).fg_of_isNoetherianRing]
  have len2 : l'.length = (maximalIdeal B).spanFinrank := by
    simp [l', sprkeq, len1]
  let e1 := koszulComplex.ofListBaseChangeIso (algebraMap A B) l l' rfl
  obtain ⟨e2⟩ := nonempty_koszulAlgebra_iso_of_eq eq2 len2
  let F := (ModuleCat.extendScalars (algebraMap A B))
  let e : koszulAlgebra B ≅ (F.mapHomologicalComplex _).obj (koszulAlgebra A) :=
    e2.trans e1.symm
  let h1R := (koszulAlgebra A).homology 1
  let h1R' := (koszulAlgebra B).homology 1
  have : F.PreservesHomology := preservesHomology_of_flat A B (algebraMap A B) flat
  let eh : h1R' ≅ F.obj h1R :=
    (HomologicalComplex.homologyMapIso e 1).trans (((koszulAlgebra A).sc 1).mapHomologyIso F)
  let eh' : h1R' ≃ₗ[B] TensorProduct A B h1R := eh.toLinearEquiv
  simp only [epsilon1]
  let I := Module.Free.ChooseBasisIndex (ResidueField A) h1R
  let : Fintype I := Module.Free.ChooseBasisIndex.fintype _ _
  let Bs : h1R ≃ₗ[ResidueField A] I →₀ ResidueField A :=
    (Module.Free.chooseBasis (ResidueField A) h1R).repr
  rw [Bs.finrank_eq, Module.finrank_finsupp_self]
  let eres : ResidueField B ≃ₗ[B] TensorProduct A B (ResidueField A) :=
    (Submodule.quotEquivOfEq _ _ eqmap).trans (Ideal.quotMapEquivTensorQuot B)
  let eh'' : h1R' ≃ₗ[ResidueField B] I →₀ ResidueField B :=
    (eh'.trans ((((Bs.restrictScalars A).baseChange A B).trans
    (TensorProduct.finsuppRight A B B (ResidueField A) I)).trans
    (Finsupp.mapRange.linearEquiv eres.symm))).extendScalarsOfSurjective residue_surjective
  rw [eh''.finrank_eq, Module.finrank_finsupp_self]

end Local

/-- **Completing a local complete intersection at a proper ideal gives a local complete
intersection.** -/
theorem isCompleteIntersectionLocalRing_adicCompletion {R : Type u} [CommRing R]
    [IsCompleteIntersectionLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    IsCompleteIntersectionLocalRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing I
  have hIm : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have : IsLocalRing S := isLocalRing_adicCompletion_of_ne_top I hI hfg
  have : Module.Flat R S := AdicCompletion.flat_of_isNoetherian I
  have hmaxS : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le I _ hIm hfg)
  have : IsLocalHom (algebraMap R S) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hx'
    have hxm : x ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr hx'
    exact (maximalIdeal.isMaximal S).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hmaxS ▸ Ideal.mem_map_of_mem _ hxm) hx)
  -- residue map surjective
  have hres : ∀ s : S, ∃ r : R, s - algebraMap R S r ∈ maximalIdeal S := by
    intro s
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I s)
    refine ⟨r, ?_⟩
    rw [← hmaxS]
    refine Ideal.map_mono hIm ?_
    rw [← AdicCompletion.ker_evalOneₐ_eq_map I hfg, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hr.symm.trans (RingHom.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk I) r).symm
  -- `μ(𝔪)`
  have hsp : (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
    have hb := quotientMap_bijective R S hmaxS hres ((maximalIdeal R) ^ 2) 2 le_rfl
    have hsq : ((maximalIdeal R) ^ 2).map (algebraMap R S) = (maximalIdeal S) ^ 2 := by
      rw [Ideal.map_pow, hmaxS]
    let e : R ⧸ (maximalIdeal R) ^ 2 ≃+* S ⧸ (maximalIdeal S) ^ 2 :=
      (RingEquiv.ofBijective _ hb).trans (Ideal.quotEquivOfEq hsq)
    have hnt : (maximalIdeal R) ^ 2 ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self two_ne_zero)
    have : Nontrivial (R ⧸ (maximalIdeal R) ^ 2) := Ideal.Quotient.nontrivial_iff.mpr hnt
    have : IsLocalRing (R ⧸ (maximalIdeal R) ^ 2) :=
      IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalRing (S ⧸ (maximalIdeal S) ^ 2) := e.isLocalRing
    have h1 := spanFinrank_eq_of_surjective_of_ker_le (Ideal.Quotient.mk ((maximalIdeal R) ^ 2))
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker])
    have h2 := spanFinrank_eq_of_surjective_of_ker_le (Ideal.Quotient.mk ((maximalIdeal S) ^ 2))
      Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker])
    rw [← h1, ← h2, ← map_ringEquiv_maximalIdeal e, Ideal.spanFinrank_map_eq_of_ringEquiv e]
  -- `ε₁`
  have heps : epsilon1 S = epsilon1 R := epsilon1_eq_of_flat R S (algebraMap R S) (RingHom.flat_algebraMap_iff.mpr inferInstance) hmaxS.symm hsp
  -- `dim`
  have hdim : ringKrullDim S = ringKrullDim R :=
    TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmaxS
  rw [isCompleteIntersectionLocalRing_def, heps, hdim, hsp]
  exact (isCompleteIntersectionLocalRing_def R).mp ‹_›

end DartLean
