module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_44.Def
public import DartLean.Slop.Rings.R_176.Def

@[expose] public section

namespace DartLean

open EndFinsupp

namespace RR_86

/-- Bass's ring `ℚ·1 + S` consists of upper triangular matrices. -/
theorem le : R_44Subalg ≤ R_176Sub := by
  rintro _ ⟨c, s, ⟨hs, -⟩, rfl⟩ i j hji
  have h1 : s (Finsupp.single j 1) i = 0 :=
    (Finsupp.mem_supported' ℚ _).mp (hs j) i (by simpa using hji.le)
  rw [entry_def, LinearMap.add_apply, Finsupp.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hji.ne, smul_zero, zero_add]
  exact h1

end RR_86

/-- `RINGRELATION_000086`: `RING_000044` (Bass's right-not-left perfect ring) `SUBRING_OF`
`RING_000176` (`T_ω(ℚ)`). Both are subalgebras of `R_15`, and `R_44Subalg ≤ R_176Sub`
(`RR_86.le`: scalars plus strictly upper triangular matrices); the map is the inclusion. -/
@[dart_ring_rel]
theorem RR_86 : SubringOf R_44 R_176 :=
  ⟨(Subalgebra.inclusion RR_86.le).toRingHom, Subalgebra.inclusion_injective RR_86.le⟩

end DartLean
