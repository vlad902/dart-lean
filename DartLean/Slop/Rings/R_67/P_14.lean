module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_67.Def
public import DartLean.Slop.EventuallyToeplitz.SterSBlock
public import DartLean.Slop.EventuallyToeplitz.SterSRegular

@[expose] public section

namespace DartLean

/-! # `RING_000067` is von Neumann regular (`PROP_000014`)

DaRT records `PROP_000014` for `RING_000067` as `has = true` with the reason

> Each element can be thought of as coming from `M_n(R_70) × k` for some `n` depending on the
> element (and that ring is clearly VNR)

which is exactly the proof.  `R = T + κ(F)`, so every `x` is `κ(λ) + N` with `N` supported in a
finite block `[0, n)²` of `M_ω(R₇₀)`.

* If `λ = 0` then `x = N` is a finite block, and `Mₙ(R₇₀)` is von Neumann regular, so `x` has a
  quasi-inverse which is again a finite block, hence lies in `T ⊆ R`
  (`SterS.exists_quasiInverse_finEntries`).
* If `λ ≠ 0` then `κ(λ)` is invertible, `x = κ(λ)(1 + M)` with `M = κ(λ)⁻¹N` again a finite
  block, and the corner patch `y = (1 - P + z)κ(λ)⁻¹` — `P` the projection onto the block,
  `z` a quasi-inverse of `P + M` inside `Mₙ(R₇₀)` — is a quasi-inverse of `x` of the shape
  `κ(λ⁻¹) + (finite entries) ∈ R` (`SterS.exists_quasiInverse_diag_add_finEntries`).

Both cases need `R₇₀ = S(F, F)` von Neumann regular over the parameter's field `F`, which is
`SterS.isVonNeumannRegular_sub_self` (Goodearl, *von Neumann Regular Rings*, Example 4.26; the
`R_70` development is parameterized over an arbitrary field). -/

/-- **`PROP_000014` (von Neumann regular) for `RING_000067`.** -/
@[dart_ring_property]
theorem P_14_R_67 (prm : R_67.Param.{u}) : P_14 (R_67 prm) := by
  have hreg : IsVonNeumannRegular (R_70F prm) := SterS.isVonNeumannRegular_sub_self
  have hdiag0 : SterS.diag (0 : R_70F prm) = (0 : SterS.E (R_70F prm)) := by
    rw [← SterS.diagHom_apply]
    exact map_zero _
  intro x
  obtain ⟨lam, N, hN, hx⟩ := x.property
  rw [R_67.kappa_eq] at hx
  by_cases hlam : lam = 0
  · -- `x = N` has finitely many nonzero entries
    have hxN : x.val = N := by rw [hx, hlam, map_zero, hdiag0, zero_add]
    obtain ⟨y, hyfin, hy⟩ := SterS.exists_quasiInverse_finEntries hreg (x := N) hN
    refine ⟨⟨y, ⟨0, y, hyfin, ?_⟩⟩, Subtype.ext ?_⟩
    · rw [R_67.kappa_eq, map_zero, hdiag0, zero_add]
    · change x.val = x.val * y * x.val
      rw [hxN]
      exact hy.symm
  · -- `κ(λ)` is a unit of `R₇₀`
    have hab : R_67.cF prm lam * R_67.cF prm lam⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
    have hba : R_67.cF prm lam⁻¹ * R_67.cF prm lam = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hlam, map_one]
    obtain ⟨M, hMfin, hM⟩ :=
      SterS.exists_quasiInverse_diag_add_finEntries hreg hN hab hba
    refine ⟨⟨SterS.diag (R_67.cF prm lam⁻¹) + M, ⟨lam⁻¹, M, hMfin, by rw [R_67.kappa_eq]⟩⟩,
      Subtype.ext ?_⟩
    change x.val = x.val * (SterS.diag (R_67.cF prm lam⁻¹) + M) * x.val
    rw [hx]
    exact hM.symm

end DartLean
