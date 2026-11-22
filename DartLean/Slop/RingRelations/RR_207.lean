module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000207`: `RING_000061` (`ℚ[X,Y]_{(X,Y)}`) `LOCALIZATION_OF` `RING_000207`
(`ℚ[x,y]`). `R_61 := Localization.AtPrime m_61`, an abbreviation for `Localization m_61.primeCompl`,
where `m_61` is an ideal of `Q2_61 = MvPolynomial (Fin 2) ℚ`, definitionally `R_207`. -/
@[dart_ring_rel]
theorem RR_207 : LocalizationOf R_61 R_207 :=
  ⟨m_61.primeCompl, ⟨RingEquiv.refl R_61⟩⟩

end DartLean
