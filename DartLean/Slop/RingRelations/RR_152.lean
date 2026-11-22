module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_128.Def
public import DartLean.Slop.Rings.R_128.P_149
public import DartLean.Slop.Rings.R_167.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000152`: `RING_000128` (Akizuki's counterexample, Reid's `C_M`) `IMAGE_OF`
`RING_000167` (`ℤ[x_0, x_1, …]`). Evaluating at `C`'s generators `2(z_0-1)`, `(z_i-1)^2` only
reaches `C`, but the variables may be sent anywhere: `C_M` is countable (`P_149_R_128`), so
evaluating `x_n` at an enumeration of `C_M` hits every element. -/
@[dart_ring_rel]
theorem RR_152 : ∀ prm : R_128.Param, ImageOf (R_128 prm) R_167 := by
  intro prm
  have : Countable (R_128 prm) := P_149_R_128 prm
  obtain ⟨g, hg⟩ := exists_surjective_nat (R_128 prm)
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom (R_128 prm)) g, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := hg a
  exact ⟨MvPolynomial.X n, MvPolynomial.eval₂Hom_X' _ _ _⟩

end DartLean
