module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.Rings.R_90.Def

@[expose] public section

namespace DartLean

/-- `RING_000090` (`ℚ[x, y]/(x², xy)`) `FG_ALGEBRA_OVER` `RING_000002` (`ℚ`): a quotient of the
finitely generated `ℚ`-algebra `ℚ[x, y]`. Not a DaRT row; a witness for `METAPROP_000015`
refutations once the closure handles `FG_ALGEBRA_OVER`. -/
@[dart_ring_rel]
theorem RR_100022 : FgAlgebraOver R_90 R_2 := by
  unfold R_90 R_2
  exact ⟨inferInstance, .of_surjective (Ideal.Quotient.mkₐ ℚ I_90) (Ideal.Quotient.mkₐ_surjective ℚ I_90)⟩

end DartLean
