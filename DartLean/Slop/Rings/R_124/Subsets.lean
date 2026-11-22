module

public import DartLean.Slop.Rings.R_124.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

instance : TwoUniqueSums CohnMonoid :=
  TwoUniqueSums.of_injective_addHom
    (AddMonoidHom.toAddHom CohnMonoid.subtype) (fun _ _ h => Subtype.ext h) inferInstance

/-- The only unit of Cohn's `F₂[Γ]` is `1`: `Γ` has no nonzero invertible elements, and the only
unit of `F₂` is `1`. -/
@[dart_ring_fact]
theorem R_124_units_eq : units R_124 = {1} := by
  ext p
  refine (AddMonoidAlgebra.isUnit_iff_of_twoUniqueSums (D := ZMod 2) (G := CohnMonoid)
    (p := (p : AddMonoidAlgebra (ZMod 2) CohnMonoid))).trans ?_
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, w, ⟨g', rfl⟩, hw, h⟩
    have hw1 : w = 1 := by
      rw [isUnit_iff_ne_zero] at hw
      have key : ∀ w : ZMod 2, w ≠ 0 → w = 1 := by decide
      exact key w hw
    have hg : (g' : CohnMonoid) = 0 := by
      have h1 := congrArg Subtype.val g'.val_neg
      have hv := (g' : CohnMonoid).property
      have hn := ((↑(-g') : CohnMonoid)).property
      rw [mem_CohnMonoid] at hv hn
      simp only [AddMemClass.coe_add, ZeroMemClass.coe_zero] at h1
      apply Subtype.ext
      ext <;> simp only [ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero]
      · have := congrArg Prod.fst h1; simp at this; rcases hv with hv | hv <;> rcases hn with hn | hn <;> linarith [hv.1, hn.1]
      · have := congrArg Prod.snd h1; simp at this; rcases hv with hv | hv <;> rcases hn with hn | hn <;> linarith [hv.2, hn.2]
    rw [h, hg, hw1]
    rfl
  · rintro rfl
    exact ⟨0, 1, isAddUnit_zero, isUnit_one, rfl⟩

end DartLean
