module

public import DartLean.Slop.Completion.LinearCompactSemiperfect
public import DartLean.Slop.Completion.LinearCompactPerfect

@[expose] public section

universe u v

namespace DartLean

/-!
# Linearly compact semi-Noetherian modules are Noetherian

R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach (1991), 41.10(2)(ii):
a linearly compact module `M` is Noetherian iff every nonzero submodule `U` has `Rad U ≠ U`,
i.e. iff every nonzero submodule has a maximal submodule (`HasMaxSubmodules`).

* `IsLinearlyCompact.isSemisimpleModule_quotient_jacobson'` — `M ⧸ Rad M` is semisimple for a
  linearly compact module `M` (module version of `isSemisimpleModule_quotient_jacobson`).
* `IsLinearlyCompact.finite_of_hasMaxSubmodules` — the core: pick a finitely generated `F` with
  `F + Rad M = M` (`M ⧸ Rad M` is linearly compact semisimple, hence of finite length) and a
  minimal supplement `V` of `F`.  If `V ≠ 0` it has a maximal submodule `W`, and then `F + W` is a
  maximal submodule of `M` (modular law), so it contains `Rad M`, whence `F + W = M`, against the
  minimality of `V`.  So `V = 0` and `M = F`.
* `IsLinearlyCompact.isNoetherian_of_hasMaxSubmodules` — apply the core to every submodule.
-/

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Every nonzero submodule `N` has a maximal submodule, spelled out in `P_176`'s form: some
`W < N` with nothing strictly between `W` and `N`.  For `M = R` this is `P_176.left R`. -/
def HasMaxSubmodules (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ N : Submodule R M, N ≠ ⊥ →
    ∃ W : Submodule R M, W ≤ N ∧ W ≠ N ∧ ∀ W' : Submodule R M, W ≤ W' → W' ≤ N → W' = W ∨ W' = N

/-- `HasMaxSubmodules` passes to submodules. -/
theorem HasMaxSubmodules.submodule (h : HasMaxSubmodules R M) (U : Submodule R M) :
    HasMaxSubmodules R U := by
  intro N hN
  have hinj := U.injective_subtype
  have hN' : N.map U.subtype ≠ ⊥ := fun h0 =>
    hN (Submodule.map_injective_of_injective hinj (by rw [h0, Submodule.map_bot]))
  obtain ⟨W, hWN, hWne, hWmax⟩ := h _ hN'
  have hWU : W ≤ U := hWN.trans (Submodule.map_subtype_le _ _)
  have hmapW : (W.comap U.subtype).map U.subtype = W := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hWU]
  refine ⟨W.comap U.subtype, ?_, ?_, ?_⟩
  · rw [← Submodule.comap_map_eq_of_injective hinj N]; exact Submodule.comap_mono hWN
  · intro hEq; apply hWne; rw [← hmapW, hEq]
  · intro W' h1 h2
    rcases hWmax (W'.map U.subtype) (by rw [← hmapW]; exact Submodule.map_mono h1)
      (Submodule.map_mono h2) with he | he
    · left
      apply Submodule.map_injective_of_injective hinj
      rw [he, hmapW]
    · right
      exact Submodule.map_injective_of_injective hinj he

/-- **`M ⧸ Rad M` is semisimple** for a linearly compact module `M`. -/
theorem IsLinearlyCompact.isSemisimpleModule_quotient_jacobson' (h : IsLinearlyCompact R M) :
    IsSemisimpleModule R (M ⧸ Module.jacobson R M) := by
  set Q := M ⧸ Module.jacobson R M
  have hQ : IsLinearlyCompact R Q := h.of_surjective _ (Submodule.mkQ_surjective _)
  rw [isSemisimpleModule_iff]
  constructor
  intro p
  obtain ⟨L, hLtop, hLmin⟩ := hQ.exists_minimal_supplement p
  have hsmall : p ⊓ L ≤ Module.jacobson R Q :=
    TauCeti.IsSuperfluous.le_jacobson <| TauCeti.isSuperfluous_iff.mpr fun X hX =>
      IsLinearlyCompact.inf_minimal_supplement_small hLtop hLmin hX
  rw [Module.jacobson_quotient_jacobson] at hsmall
  exact ⟨L, disjoint_iff.mpr (le_bot_iff.mp hsmall), codisjoint_iff.mpr hLtop⟩

/-- A linearly compact module has a finitely generated `F` with `F ⊔ Rad M = ⊤`. -/
theorem IsLinearlyCompact.exists_fg_sup_jacobson (h : IsLinearlyCompact R M) :
    ∃ F : Submodule R M, F.FG ∧ F ⊔ Module.jacobson R M = ⊤ := by
  set J := Module.jacobson R M
  have hQ : IsLinearlyCompact R (M ⧸ J) := h.of_surjective _ (Submodule.mkQ_surjective _)
  have := h.isSemisimpleModule_quotient_jacobson'
  have : IsArtinian R (M ⧸ J) := hQ.isArtinian_of_isSemisimpleModule
  have : Module.Finite R (M ⧸ J) :=
    ((IsSemisimpleModule.finite_tfae (R := R) (M := M ⧸ J)).out 1 3).mpr this
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M ⧸ J)
  choose t ht using fun i => J.mkQ_surjective (s i)
  refine ⟨Submodule.span R (Set.range t), Submodule.fg_span (Set.finite_range t), ?_⟩
  have hmap : (Submodule.span R (Set.range t)).map J.mkQ = ⊤ := by
    rw [Submodule.map_span, ← hs, ← Set.range_comp]
    congr 2
    funext i
    exact ht i
  rw [sup_comm, ← Submodule.comap_map_mkQ, hmap, Submodule.comap_top]

/-- **Wisbauer 41.10(2)(ii), core**: a linearly compact module in which every nonzero submodule
has a maximal submodule is finitely generated. -/
theorem IsLinearlyCompact.finite_of_hasMaxSubmodules (h : IsLinearlyCompact R M)
    (hmax : HasMaxSubmodules R M) : Module.Finite R M := by
  obtain ⟨F, hFfg, hFJ⟩ := h.exists_fg_sup_jacobson
  obtain ⟨V, hFV, hVmin⟩ := h.exists_minimal_supplement F
  by_cases hV : V = ⊥
  · rw [hV, sup_bot_eq] at hFV
    exact ⟨hFV ▸ hFfg⟩
  exfalso
  obtain ⟨W, hWV, hWne, hWmax⟩ := hmax V hV
  -- `F ⊔ W ≠ ⊤` by minimality of `V`
  have hne : F ⊔ W ≠ ⊤ := fun htop => hWne (hVmin W hWV htop)
  -- `F ⊔ W` is a coatom
  have hco : IsCoatom (F ⊔ W) := by
    refine ⟨hne, fun X hX => ?_⟩
    have hFX : F ≤ X := le_sup_left.trans hX.le
    -- modular law: `X = F ⊔ (X ⊓ V)`
    have hmod : X = F ⊔ X ⊓ V := by
      have := sup_inf_assoc_of_le (α := Submodule R M) V hFX
      rw [hFV, top_inf_eq] at this
      rw [inf_comm]; exact this
    have hW : W ≤ X ⊓ V := le_inf (le_sup_right.trans hX.le) hWV
    rcases hWmax (X ⊓ V) hW inf_le_right with he | he
    · exact absurd (by rw [hmod, he]) hX.ne'
    · rw [hmod, he, hFV]
  have hJ : Module.jacobson R M ≤ F ⊔ W := sInf_le hco
  exact hne (top_le_iff.mp (hFJ ▸ sup_le le_sup_left hJ))

/-- **Wisbauer 41.10(2)(ii)**: a linearly compact module in which every nonzero submodule has a
maximal submodule is Noetherian. -/
theorem IsLinearlyCompact.isNoetherian_of_hasMaxSubmodules (h : IsLinearlyCompact R M)
    (hmax : HasMaxSubmodules R M) : IsNoetherian R M := by
  rw [isNoetherian_def]
  intro U
  have := (h.of_le U).finite_of_hasMaxSubmodules (hmax.submodule U)
  exact Module.Finite.iff_fg.mp this

end DartLean
