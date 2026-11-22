module

public import DartLean.Slop.Rings.R_137.Properties
public import DartLean.Slop.Rings.R_129.Def

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000129` is a member of the `RING_000137` family

`RING_000137` takes `Kᵖ ⊆ k ⊆ K` with `[K : k] = ∞`; `RING_000129` takes `k` with
`[k : kᵖ] = ∞`.  Choosing `K := k` and `k := kᵖ` in `RING_000137` (so `Kᵖ ⊆ k` holds with
equality) gives `RING_000129` word for word, and `R_137 (paramOfR129 p) = R_129 p` holds by
`rfl`.  Hence every fact about all of `R_137` transfers to `R_129`. -/

/-- The `R_137.Param` underlying a `R_129.Param`: `K := k`, base field `kᵖ`. -/
noncomputable def R_137.paramOfR129 (p : R_129.Param.{u}) : R_137.Param.{u} where
  p := p.p
  k := ↥(R_129Pth p)
  K := R_129K p
  char := ⟨fun n => by
    rw [← (algebraMap (↥(R_129Pth p)) (R_129K p)).injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff (R_129K p) p.p]⟩
  infinite_degree := p.infinite_index
  pow_mem x := ⟨⟨x ^ p.p, RingHom.mem_fieldRange.mpr ⟨x, frobenius_def (p := p.p) x⟩⟩, rfl⟩

theorem R_137_paramOfR129_eq (p : R_129.Param.{u}) : R_137 (R_137.paramOfR129 p) = R_129 p := rfl

@[dart_ring_property]
theorem P_1_R_129 (p : R_129.Param.{u}) : P_1 (R_129 p) := P_1_R_137 (R_137.paramOfR129 p)

@[dart_ring_property]
theorem not_P_138_R_129 (p : R_129.Param.{u}) : ¬ P_138 (R_129 p) :=
  not_P_138_R_137 (R_137.paramOfR129 p)

@[dart_ring_property]
theorem P_160_R_129 (p : R_129.Param.{u}) : P_160 (R_129 p) := P_160_R_137 (R_137.paramOfR129 p)

end DartLean
