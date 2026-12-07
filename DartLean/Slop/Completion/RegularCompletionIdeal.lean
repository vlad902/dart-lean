module

public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR29802.RingTheory.RegularLocalRing.Localization
public import MathlibPRs.PR38331.RingTheory.AdicCompletion.Noetherian

@[expose] public section

/-! # Completing a regular local ring at an arbitrary proper ideal

`isRegularLocalRing_adicCompletion_of_ne_top`: if `R` is a regular local ring and `I ≠ ⊤`, the
`I`-adic completion `R̂` is again a regular local ring (Stacks 07NY).  Both ingredients are
TauCeti's: `TauCeti.AdicCompletion.isLocalRing_of_le` makes `R̂` local, and
`TauCeti.AdicCompletion.isRegularLocalRing_iff` identifies regularity of `R̂` with that of `R`.
The Noetherian instance for the completion comes from `TauCeti.RingTheory.AdicCompletion.Noetherian`
(which subsumes the vendored `PR38331` instance kept in the imports below; the two agree). -/

namespace DartLean

universe u

open IsLocalRing

variable {R : Type u} [CommRing R]

/-- The `I`-adic completion of a local ring at a proper finitely generated ideal is local. -/
theorem isLocalRing_adicCompletion_of_ne_top [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤)
    (hfg : I.FG) : IsLocalRing (AdicCompletion I R) :=
  TauCeti.AdicCompletion.isLocalRing_of_le (IsLocalRing.le_maximalIdeal hI) hfg

/-- **Completing a regular local ring at any proper ideal gives a regular local ring.** -/
theorem isRegularLocalRing_adicCompletion_of_ne_top [IsRegularLocalRing R] (I : Ideal R)
    (hI : I ≠ ⊤) : IsRegularLocalRing (AdicCompletion I R) :=
  (TauCeti.AdicCompletion.isRegularLocalRing_iff (IsLocalRing.le_maximalIdeal hI)).mpr ‹_›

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

/-- **Noetherianity of the adic completion.** The vendored `PR38331` instance is kept; TauCeti's
`Ideal.isNoetherianRing_adicCompletion` proves the same statement, so either resolves it. -/
example [IsNoetherianRing R] (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) :=
  Ideal.isNoetherianRing_adicCompletion I

end DartLean
