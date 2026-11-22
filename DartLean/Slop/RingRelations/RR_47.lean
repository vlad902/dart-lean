module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.LocalizationInjective
public import DartLean.Slop.Rings.R_55.Def
public import DartLean.Slop.Rings.R_69.Def

@[expose] public section

namespace DartLean

namespace RR_47

theorem S_55_le_comap : S_55 ≤ m_69.primeCompl.comap (RingHom.id ℤ) := by
  intro n hn
  simp only [Submonoid.mem_comap, RingHom.id_apply]
  exact fun h => (mem_S_55.mp hn).1 (Ideal.mem_span_singleton.mp h)

/-- The inclusion `ℤ_S ↪ ℤ_(2)`, since `S_55 ⊆ m_69.primeCompl` (both are localizations of `ℤ` at
submonoids avoiding `0`, so `IsLocalization.map` of the identity is defined and, by
`isLocalization_map_injective`, injective). -/
noncomputable def emb : R_55 →+* R_69 := IsLocalization.map R_69 (RingHom.id ℤ) S_55_le_comap

theorem emb_injective : Function.Injective emb :=
  isLocalization_map_injective S_55_le_comap Function.injective_id R_55_algebraMap_injective
    R_69_algebraMap_injective

end RR_47

/-- `RINGRELATION_000047`: `RING_000055` (ℤ_S) `SUBRING_OF` `RING_000069` (ℤ_(2)). -/
@[dart_ring_rel]
theorem RR_47 : SubringOf R_55 R_69 := ⟨RR_47.emb, RR_47.emb_injective⟩

end DartLean
