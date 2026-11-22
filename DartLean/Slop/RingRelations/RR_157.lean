module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_181.Def
public import DartLean.Slop.Rings.R_183.Def
public import DartLean.Slop.RingRelations.BlockDiagonalEmbedding

@[expose] public section

namespace DartLean

open BlockDoubling

namespace RR_157

/-- The inclusions `T_{2^n}(ℚ) ⊆ M_{2^n}(ℚ)` assemble to `lim T_{2^n}(ℚ) →+* lim M_{2^n}(ℚ)`. -/
noncomputable def incl : R_181 →+* R_183 :=
  DirectLimit.Ring.lift Tri (fun i j h ↦ triHom i j h) _
    (fun n => (R_183.ι n).comp (UT n).val.toRingHom) fun n m h x => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Subalgebra.coe_val, BlockDiagEmb.triHom_val]
      exact DirectLimit.Ring.of_f (G := Mat) (f := fun i j h ↦ matHom i j h) h x.val

theorem incl_injective : Function.Injective incl := by
  intro z w h
  obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (f := fun i j h ↦ triHom i j h) z w
  change R_183.ι n x.val = R_183.ι n y.val at h
  rw [Subtype.val_injective (R_183.ι_injective n h)]

end RR_157

/-- `RINGRELATION_000157`: `RING_000181` (`lim T_{2^n}(ℚ)`) `SUBRING_OF` `RING_000183`
(`lim M_{2^n}(ℚ)`). Both are direct limits along the same doubling maps `A ↦ [[A,0],[0,A]]`; the
stagewise inclusions `T_{2^n}(ℚ) ⊆ M_{2^n}(ℚ)` induce an injective map (`RR_157.incl`). -/
@[dart_ring_rel]
theorem RR_157 : SubringOf R_181 R_183 :=
  ⟨RR_157.incl, RR_157.incl_injective⟩

end DartLean
