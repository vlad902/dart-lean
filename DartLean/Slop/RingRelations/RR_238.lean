module

public import DartLean.Slop.RingRelations.RR_86
public import DartLean.Slop.Rings.R_222.Def

@[expose] public section

namespace DartLean

open EndFinsupp

namespace RR_238

/-- Bass's ring `ℚ·1 + S` lies in `R_222 = ℚ·1 + I`: an element `c·1 + s` is upper triangular
(`RR_86.le`), and `s` has finitely many nonzero columns, all supported below some `n`, so every
row `i ≥ n` of `c·1 + s` is `c` times the `i`-th coordinate. -/
theorem le : R_44Subalg ≤ R_222Sub := by
  intro f hf
  refine ⟨RR_86.le hf, ?_⟩
  obtain ⟨c, s, hs, rfl⟩ := hf
  obtain ⟨hs1, n, hn⟩ := hs
  refine ⟨c, n, fun i hi v => ?_⟩
  have hsv : s v ∈ Vlt n := range_le_Vlt hs1 hn ⟨v, rfl⟩
  have h0 : s v i = 0 := (Finsupp.mem_supported' ℚ _).mp hsv i (by simpa using hi)
  rw [LinearMap.add_apply, Finsupp.add_apply, h0, add_zero, LinearMap.smul_apply,
    one_apply_eq_self, Finsupp.smul_apply, smul_eq_mul]

end RR_238

/-- `RINGRELATION_000238`: `RING_000044` (Bass's ring `ℚ·1 + S`) `SUBRING_OF` `RING_000222`
(`ℚ·1 + I`). Both are subalgebras of `R_15` and `R_44Subalg ≤ R_222Sub` (`RR_238.le`); the map is
the inclusion. -/
@[dart_ring_rel]
theorem RR_238 : SubringOf R_44 R_222 :=
  ⟨(Subalgebra.inclusion RR_238.le).toRingHom, Subalgebra.inclusion_injective RR_238.le⟩

end DartLean
