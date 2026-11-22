module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100710` — complete local ∧ analytically unramified ⟹ reduced

**Proof.**  Elementary; the fact is folklore.  A complete local ring `R` (`P_143`) is in particular `𝔪`-adically Hausdorff,
so the canonical map `R → R̂` is injective (`AdicCompletion.of_injective`).  Analytically
unramified (`P_120`) means `R̂` is reduced; a nilpotent `x ∈ R` maps to a nilpotent, hence zero,
element of `R̂`, so `x = 0`.

**Statement vs. entry.**  Same as the entry.  Only the Hausdorff half of completeness is used
(`isReduced_of_isHausdorff`), so any `𝔪`-adically separated local ring with reduced completion
is reduced, e.g. every Noetherian local one (Krull intersection) — but DaRT has no "separated"
property, and the Noetherian version is already `T_100239`. -/

/-- A local ring that is `𝔪`-adically Hausdorff and has reduced `𝔪`-adic completion is
reduced. -/
theorem isReduced_of_isHausdorff {A : Type u} [CommRing A] [IsLocalRing A]
    [IsHausdorff (maximalIdeal A) A] (hred : IsReduced (AdicCompletion (maximalIdeal A) A)) :
    IsReduced A := by
  refine ⟨fun x hx => ?_⟩
  have h0 : AdicCompletion.of (maximalIdeal A) A x = 0 :=
    IsReduced.eq_zero _ (hx.map (algebraMap A (AdicCompletion (maximalIdeal A) A)))
  exact AdicCompletion.of_injective (maximalIdeal A) A (by rw [h0, map_zero])

variable {R : Type u} [Ring R]

/-- **T_100710** (matching `T_100710/LOG.yaml`, side codes `0:143 ∧ 0:120 ⟹ 0:10`):
*complete local ∧ analytically unramified ⟹ reduced.* -/
@[dart_ring_theorem]
theorem T_100710 : P_143 R ∧ P_120 R → P_10 R := by
  rintro ⟨⟨hc, hloc, hcomp⟩, ⟨hc', hloc', hred⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsHausdorff (maximalIdeal R) R := hcomp.toIsHausdorff
  exact isReduced_of_isHausdorff hred

end DartLean
