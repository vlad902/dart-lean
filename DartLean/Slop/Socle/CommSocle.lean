module

public import DartLean.Slop.Socle.Socle

@[expose] public section

/-! # The socle of a commutative ring

The socle is the sum of the annihilators `(0 : 𝔪)` of the maximal ideals. -/

namespace DartLean

universe u

/-- The socle of a commutative ring is the sum of the annihilators of its maximal ideals. -/
theorem socle_eq_iSup_rightAnnihilatorIdeal (R : Type u) [CommRing R] :
    Ring.socle R = ⨆ 𝔪 ∈ {I : Ideal R | I.IsMaximal}, rightAnnihilatorIdeal 𝔪 := by
  refine le_antisymm (TauCeti.socle_le fun m hm => ?_) (iSup₂_le fun 𝔪 h𝔪 => ?_)
  · have : IsSimpleModule R m := hm
    have := IsSimpleModule.nontrivial R m
    obtain ⟨x, hx⟩ := exists_ne (0 : m)
    refine le_trans (fun y hy => ?_) (le_iSup₂ (f := fun 𝔪 (_ : 𝔪 ∈ {I : Ideal R | I.IsMaximal}) =>
      rightAnnihilatorIdeal 𝔪) _ (IsSimpleModule.ker_toSpanSingleton_isMaximal R hx))
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hx ⟨y, hy⟩
    refine mem_rightAnnihilatorIdeal.mpr fun a ha => ?_
    have h : a • (⟨y, hy⟩ : m) = 0 := by
      rw [← hr, LinearMap.toSpanSingleton_apply, smul_comm,
        show a • x = 0 from LinearMap.mem_ker.mp ha, smul_zero]
    exact congrArg Subtype.val h
  · have : 𝔪.IsMaximal := h𝔪
    have hT := isTorsionBySet_rightAnnihilatorIdeal 𝔪
    let _ := hT.module
    let _ := Ideal.Quotient.field 𝔪
    have : IsSemisimpleModule R (rightAnnihilatorIdeal 𝔪) :=
      hT.isSemisimpleModule_iff.mp inferInstance
    exact le_socle_of_isSemisimpleModule _

end DartLean
