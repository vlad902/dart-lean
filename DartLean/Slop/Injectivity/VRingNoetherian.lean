module

public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.RingProperties.P_75.Def
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

/-! # Noetherian criteria for V rings -/

namespace DartLean
namespace VRingNoetherian

universe u

variable {R : Type u} [Ring R]

/-- A finite module over a left V ring is Noetherian if its finite submodules satisfy DCC. -/
theorem noetherian_of_wellFounded_fg (hV : P_75.left R)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hw : WellFoundedLT {X : Submodule R M // X.FG}) : IsNoetherian R M := by
  classical
  have hN (X : {X : Submodule R M // X.FG}) : IsNoetherian R X.val := by
    induction X using hw.induction with
    | ind X ih =>
      by_cases hX : X.val = ⊥
      · rw [hX]
        infer_instance
      obtain ⟨S, hS, hmin⟩ := hw.has_min {Y | Y.val ≠ ⊥ ∧ Y.val ≤ X.val}
        ⟨X, hX, le_rfl⟩
      have ha : IsAtom S.val := by
        refine isAtom_iff_le_of_ge.mpr ⟨hS.1, ?_⟩
        intro Y hY hYS
        obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
        let Z := Submodule.span R {y}
        have hZY : Z ≤ Y := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
        have hZS : Z ≤ S.val := hZY.trans hYS
        have hZ : Z ≠ ⊥ := by simpa [Z, Submodule.span_singleton_eq_bot] using hy0
        have hZfg : Z.FG := Submodule.fg_span_singleton y
        have hn := hmin ⟨Z, hZfg⟩ ⟨hZ, hZS.trans hS.2⟩
        have heq : Z = S.val := by
          by_contra hne
          exact hn (lt_of_le_of_ne hZS (fun h => hne (congrArg Subtype.val h)))
        exact heq ▸ hZY
      let S' := S.val.comap X.val.subtype
      let e : S' ≃ₗ[R] S.val :=
        (LinearEquiv.ofBijective (X.val.subtype.submoduleMap S')
          ⟨LinearMap.submoduleMap_injective X.val.injective_subtype S',
            LinearMap.submoduleMap_surjective _ _⟩).trans
          (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_self (by simpa using hS.2)))
      have hs : IsSimpleModule R S.val := isSimpleModule_iff_isAtom.mpr ha
      have hs' : IsSimpleModule R S' := hs.congr e
      have hinj : Module.Injective R S' := (P75.baer_of_simple hV).injective
      obtain ⟨C, hC⟩ := exists_isCompl_of_injective hinj
      have hfinite : Module.Finite R X.val := Module.Finite.iff_fg.mpr X.property
      have hCfinite : Module.Finite R C :=
        Module.Finite.of_surjective _ (C.projectionOnto_surjective hC.symm)
      have hCfg : (C.map X.val.subtype).FG := (Module.Finite.iff_fg.mp hCfinite).map _
      have hlt : C.map X.val.subtype < X.val := by
        refine lt_of_le_of_ne ?_ ?_
        · rintro x ⟨y, -, rfl⟩
          exact y.property
        intro heq
        have htop : C = ⊤ := by
          apply Submodule.map_injective_of_injective (Submodule.injective_subtype X.val)
          simpa using heq
        have hbot : S' = ⊥ := by simpa [htop] using hC.inf_eq_bot
        have ha' : IsAtom S' := isSimpleModule_iff_isAtom.mp hs'
        exact ha'.1 hbot
      have hNC : IsNoetherian R (C.map X.val.subtype) := ih ⟨_, hCfg⟩ hlt
      have : IsNoetherian R C :=
        isNoetherian_of_injective (X.val.subtype.submoduleMap C)
          (LinearMap.submoduleMap_injective X.val.injective_subtype C)
      exact isNoetherian_of_linearEquiv (S'.prodEquivOfIsCompl C hC)
  have := hN ⟨⊤, Module.Finite.fg_top⟩
  exact isNoetherian_of_linearEquiv Submodule.topEquiv

/-- Finite generation of essential left ideals implies left Noetherianity. -/
theorem noetherianRing_of_fg_essential
    (fgEssential : ∀ J : Ideal R, IsEssential J → J.FG) : IsNoetherianRing R := by
  classical
  change IsNoetherian R R
  refine ⟨fun I => ?_⟩
  obtain ⟨J, hIJ, hess⟩ := exists_disjoint_sup_essential I
  let K := I ⊔ J
  have hk : Module.Finite R K := Module.Finite.iff_fg.mpr (fgEssential K hess)
  have hC : IsCompl (I.comap K.subtype) (J.comap K.subtype) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, ← Submodule.comap_inf, hIJ.eq_bot, Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr K.injective_subtype]
    · refine codisjoint_iff.mpr (eq_top_iff.mpr ?_)
      rintro ⟨x, hx⟩ -
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨⟨y, (le_sup_left : I ≤ K) hy⟩, hy, ⟨z, (le_sup_right : J ≤ K) hz⟩, hz, rfl⟩
  have hf : Module.Finite R (I.comap K.subtype) :=
    Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective hC)
  have hm := (Module.Finite.iff_fg.mp hf).map K.subtype
  simpa [Submodule.map_comap_eq_self (show I ≤ LinearMap.range K.subtype by simp [K])] using hm


end VRingNoetherian
end DartLean
