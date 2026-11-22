module

public import TauCeti.RingTheory.RegularLocalRing.Flat
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization
public import MathlibPRs.PR38331.RingTheory.AdicCompletion.Noetherian

@[expose] public section

/-! # Completing a regular local ring at an arbitrary proper ideal

`isRegularLocalRing_adicCompletion_of_ne_top`: if `R` is a regular local ring and `I ≠ ⊤`, the
`I`-adic completion `R̂` is again a regular local ring.  (The `I = 𝔪` case is
TauCeti's `IsRegularLocalRing (AdicCompletion (maximalIdeal R) R)` instance.)

Proof: `R̂` is Noetherian (mathlib PR #38331) and flat over `R` (`AdicCompletion.flat_of_isNoetherian`);
it is local because `R̂ ⧸ I R̂ ≅ R ⧸ I` is local and `I R̂` lies in the Jacobson radical
(`R̂` is `I`-adically complete); `𝔪 R̂` is maximal (`AdicCompletion.isMaximal_map_of_le`), so
`R → R̂` is a local homomorphism whose closed fibre `R̂ ⧸ 𝔪 R̂` is a field.  The flat local
criterion (`isRegularLocalRing_of_flat_of_quotient`, Stacks 10.112.8) finishes. -/

namespace DartLean

universe u

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- The `I`-adic completion of a local ring at a proper finitely generated ideal is local. -/
theorem isLocalRing_adicCompletion_of_ne_top [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤)
    (hfg : I.FG) : IsLocalRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  let J : Ideal S := I.map (algebraMap R S)
  have : IsAdicComplete J S := AdicCompletion.isAdicComplete_self I hfg
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let e : S ⧸ J ≃+* R ⧸ I :=
    (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map I hfg).symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I))
  have : Nontrivial (S ⧸ J) := e.toEquiv.nontrivial
  have : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson J)
  have : Nontrivial S := (Ideal.Quotient.mk J).domain_nontrivial
  exact (Ideal.Quotient.mk J).domain_isLocalRing

/-- **Completing a regular local ring at any proper ideal gives a regular local ring.** -/
theorem isRegularLocalRing_adicCompletion_of_ne_top [IsRegularLocalRing R] (I : Ideal R)
    (hI : I ≠ ⊤) : IsRegularLocalRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing I
  have hIm : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have : IsLocalRing S := isLocalRing_adicCompletion_of_ne_top I hI hfg
  have hmax : ((maximalIdeal R).map (algebraMap R S)).IsMaximal :=
    AdicCompletion.isMaximal_map_of_le I _ hIm hfg
  have : IsLocalHom (algebraMap R S) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hx'
    have hxm : x ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal x).mpr hx'
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxm) hx)
  let _ : Field (S ⧸ (maximalIdeal R).map (algebraMap R S)) := Ideal.Quotient.field _
  have : IsRegularLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) := inferInstance
  exact TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal (R := R) (S := S)

/-- **Regularity from the closed fibres at maximal ideals.**  If `C` is regular, `N` is Noetherian
and flat over `C`, and for every *maximal* `𝔫 ⊆ N` the closed fibre of `C_𝔠 → N_𝔫`
(`𝔠 = 𝔫 ∩ C`) is regular, then `N` is regular: the flat local criterion makes each `N_𝔫` regular,
and regularity at maximal ideals suffices (Serre, mathlib PR #29802). -/
theorem isRegularRing_of_flat_of_regular_closed_fibres (C N : Type u) [CommRing C] [CommRing N]
    [IsRegularRing C] [IsNoetherianRing N] [Algebra C N] [Module.Flat C N]
    (hfib : ∀ (𝔫 : Ideal N) (_ : 𝔫.IsMaximal),
      IsRegularLocalRing (Localization.AtPrime 𝔫 ⧸
        ((𝔫.comap (algebraMap C N)).map (algebraMap C (Localization.AtPrime 𝔫))))) :
    IsRegularRing N := by
  refine isRegularRing_of_localization_maximal_isRegularLocalRing N fun 𝔫 h𝔫 => ?_
  have := h𝔫
  set 𝔠 : Ideal C := 𝔫.comap (algebraMap C N) with h𝔠
  have h𝔠p : 𝔠.IsPrime := Ideal.comap_isPrime _ _
  have hlo : 𝔫.LiesOver 𝔠 := ⟨rfl⟩
  let : Algebra (Localization.AtPrime 𝔠) (Localization.AtPrime 𝔫) :=
    Localization.AtPrime.algebraOfLiesOver 𝔠 𝔫
  have halg : algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime 𝔫) =
      Localization.localRingHom 𝔠 𝔫 (algebraMap C N) Ideal.LiesOver.over :=
    Localization.AtPrime.algebraMap_eq 𝔠 𝔫
  have hlocal : IsLocalHom (algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime 𝔫)) := by
    rw [halg]
    exact Localization.isLocalHom_localRingHom 𝔠 𝔫 (algebraMap C N) Ideal.LiesOver.over
  have hreg𝔠 : IsRegularLocalRing (Localization.AtPrime 𝔠) :=
    IsRegularRing.isRegularLocalRing_localization 𝔠
  have hmap : (maximalIdeal (Localization.AtPrime 𝔠)).map
      (algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime 𝔫)) =
      𝔠.map (algebraMap C (Localization.AtPrime 𝔫)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  have hfibre : IsRegularLocalRing (Localization.AtPrime 𝔫 ⧸
      (maximalIdeal (Localization.AtPrime 𝔠)).map
        (algebraMap (Localization.AtPrime 𝔠) (Localization.AtPrime 𝔫))) := by
    rw [hmap]
    exact hfib 𝔫 h𝔫
  exact TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal
    (R := Localization.AtPrime 𝔠) (S := Localization.AtPrime 𝔫)

/-- **Completing a regular ring at any ideal gives a regular ring.**  Every maximal ideal `M` of
`R̂ = R̂_I` contains `I R̂` (which lies in the Jacobson radical), so it is `𝔪 R̂` for the maximal
ideal `𝔪 = M ∩ R ⊇ I` (`R̂ ⧸ I R̂ ≅ R ⧸ I`), and the closed fibre of `R_𝔪 → R̂_M` is the residue
field of `R̂_M`. -/
theorem isRegularRing_adicCompletion [IsRegularRing R] (I : Ideal R) :
    IsRegularRing (AdicCompletion I R) := by
  let S := AdicCompletion I R
  have hfg : I.FG := Ideal.fg_of_isNoetherianRing I
  let J : Ideal S := I.map (algebraMap R S)
  have : IsAdicComplete J S := AdicCompletion.isAdicComplete_self I hfg
  refine isRegularRing_of_flat_of_regular_closed_fibres R S fun M hM => ?_
  set 𝔠 : Ideal R := M.comap (algebraMap R S) with h𝔠
  let f : S →+* R ⧸ I := (AdicCompletion.evalOneₐ I).toRingHom
  have hf : Function.Surjective f := AdicCompletion.evalOneₐ_surjective I
  have hker : RingHom.ker f = J := AdicCompletion.ker_evalOneₐ_eq_map I hfg
  have hJM : J ≤ M := (IsAdicComplete.le_jacobson J).trans
    (Ideal.jacobson_bot (R := S) ▸ Ring.jacobson_le_of_isMaximal (R := S) M) |>.trans le_rfl
  have hM' : (M.map f).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hf (hker ▸ hJM)
  have h𝔠eq : 𝔠 = (M.map f).comap (Ideal.Quotient.mk I) := by
    rw [h𝔠, ← AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk, ← Ideal.comap_comap]
    congr 1
    rw [Ideal.comap_map_of_surjective' f hf, hker, sup_eq_left.mpr hJM]
  have h𝔠max : 𝔠.IsMaximal := by
    rw [h𝔠eq]
    exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hI𝔠 : I ≤ 𝔠 := fun x hx => hJM (Ideal.mem_map_of_mem _ hx)
  have h𝔠S : 𝔠.map (algebraMap R S) = M :=
    (AdicCompletion.isMaximal_map_of_le I 𝔠 hI𝔠 hfg).eq_of_le hM.ne_top Ideal.map_comap_le
  have hmax : 𝔠.map (algebraMap R (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
    rw [IsScalarTower.algebraMap_eq R S (Localization.AtPrime M), ← Ideal.map_map, h𝔠S,
      Localization.AtPrime.map_eq_maximalIdeal]
  rw [hmax]
  let _ : Field (Localization.AtPrime M ⧸ maximalIdeal (Localization.AtPrime M)) :=
    Ideal.Quotient.field _
  infer_instance

end DartLean
