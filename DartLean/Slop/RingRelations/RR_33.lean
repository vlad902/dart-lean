module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Rings.R_76.Def

@[expose] public section

namespace DartLean

namespace RR_33

/-- `ℤ[i] → ℚ(i)`, landing in `V₁` (hence in `GaussRat`): `ℤ[i] ⊆ V₁` (`gaussInt_mem_gaussLoc`). -/
def toGaussRat : GaussianInt →+* GaussRat :=
  RingHom.codRestrict GaussianInt.toComplex GaussRat
    (fun c => V₁_le_GaussRat (gaussInt_mem_gaussLoc prime_piGauss c))

theorem toGaussRat_injective : Function.Injective toGaussRat :=
  fun _ _ h => GaussianInt.toComplex_injective (congrArg Subtype.val h)

theorem toGaussRat_mem_V₁ (c : GaussianInt) : ((toGaussRat c : GaussRat) : ℂ) ∈ V₁ :=
  gaussInt_mem_gaussLoc prime_piGauss c

/-- The constant-series embedding `ℤ[i] → R_153Series`, landing in `R_153Sub` since the constant
term (`toGaussRat c`) lies in `V₁`. -/
def toR_153Sub : GaussianInt →+* ↥R_153Sub :=
  RingHom.codRestrict (SkewPowerSeries.CHom.comp toGaussRat) R_153Sub
    (fun c => by simp [toGaussRat_mem_V₁])

theorem toR_153Sub_injective : Function.Injective toR_153Sub := by
  intro a b hab
  apply toGaussRat_injective
  have h := congrArg Subtype.val hab
  have h0 := congrArg (fun f : R_153Series => SkewPowerSeries.coeff f 0) h
  simpa [toR_153Sub] using h0

end RR_33

/-- `RINGRELATION_000033`: `RING_000076` (ℤ[i]) `SUBRING_OF` `RING_000153` (Puninski's 2-dimensional
uniserial domain). Constant series with coefficient in `ℤ[i] ⊆ V₁`. -/
@[dart_ring_rel]
theorem RR_33 : SubringOf R_76 R_153 := ⟨RR_33.toR_153Sub, RR_33.toR_153Sub_injective⟩

end DartLean
