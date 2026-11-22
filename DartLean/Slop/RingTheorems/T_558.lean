module

public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000558`: "ring is max ring on the right ===> ring is semi-Noetherian on the right".

Both properties carry DART side code 3 ("on the right") and both are plain (non-symmetric)
`RingProperty`s formalized on the left per this repo's convention, so the rule is stated as
`P_148.left R → P_176.left R`.

The proof is the special case "module = a nonzero left ideal": `P_148` says every nonzero left
`R`-module `M : Type u` has a maximal (= coatom) submodule; a nonzero left ideal `N` is such a
module (`Submodule.nontrivial_iff_ne_bot`), living in the same universe as `R`, so it has a coatom
`N' : Submodule R N`. Pushing `N'` forward along the injective `N.subtype` gives an ideal
`M ≤ N` which is maximal among the ideals below `N`, which is exactly `P_176`'s spelled-out
maximality condition (`Submodule.map_comap_subtype` and `Submodule.comap_map_eq_of_injective`
translate the interval `[⊥, N]` of `Ideal R` to all of `Submodule R N`).

Note the universe caveat already recorded in `P_148`'s docstring: its "every module" is quantified
over `Type u` only. That restriction is harmless here — the module used, `↥N`, is in `Type u`. -/
@[dart_ring_theorem]
theorem T_558 : P_148.left R → P_176.left R := by
  dsimp [P_148, P_176]
  intro h N hN
  have hnt : Nontrivial (N : Type u) := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨N', hcoatom⟩ := h N hnt
  refine ⟨N'.map N.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · intro hEq
    refine hcoatom.1 (Submodule.map_injective_of_injective N.injective_subtype ?_)
    rw [hEq, Submodule.map_subtype_top]
  · intro M' h1 h2
    set N'' := Submodule.comap N.subtype M' with hN''
    have hmap : N''.map N.subtype = M' := by
      rw [hN'', Submodule.map_comap_subtype, inf_eq_right.mpr h2]
    have hle : N' ≤ N'' := by
      rw [hN'', ← Submodule.comap_map_eq_of_injective N.injective_subtype N']
      exact Submodule.comap_mono h1
    rcases eq_or_lt_of_le hle with he | hlt
    · exact Or.inl (by rw [← hmap, he])
    · exact Or.inr (by rw [← hmap, hcoatom.2 _ hlt, Submodule.map_subtype_top])

end DartLean
