module

public import DartLean.Slop.RingProperties.P_102.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

namespace DartLean

/-! # A semi-Noetherian cogenerator ring is a max ring -/

/-- A nonzero module maps onto a nonzero left ideal, which in turn has a simple quotient. -/
@[dart_ring_theorem]
theorem T_101459 {R : Type*} [Ring R] :
    P_102.left R ∧ P_176.left R → P_148.left R := by
  rintro ⟨hcog, hsemi⟩ M _ _ hM
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨f, hf⟩ := hcog M x hx
  have hne : LinearMap.range f ≠ ⊥ := by
    intro h
    exact hf ((Submodule.mem_bot R).mp (h ▸ LinearMap.mem_range_self f x))
  obtain ⟨K, hK, hneK, hmax⟩ := hsemi (LinearMap.range f) hne
  let L := Submodule.comap (LinearMap.range f).subtype K
  have hcoat : IsCoatom L := by
    let e := Submodule.mapIic (LinearMap.range f)
    have he : e L = ⟨K, hK⟩ := by
      apply Subtype.ext
      change Submodule.map (LinearMap.range f).subtype L = K
      dsimp [L]
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hK]
    rw [← e.isCoatom_iff, he]
    refine ⟨fun h => hneK (congrArg Subtype.val h), ?_⟩
    intro L hL
    exact Subtype.ext ((hmax L.val hL.le L.property).resolve_left
      fun heq => hL.ne (Subtype.ext heq.symm))
  let g := L.mkQ ∘ₗ f.rangeRestrict
  have := isSimpleModule_iff_isCoatom.mpr hcoat
  exact ⟨LinearMap.ker g, LinearMap.isCoatom_ker_of_surjective
    ((Submodule.mkQ_surjective _).comp f.surjective_rangeRestrict)⟩

end DartLean
