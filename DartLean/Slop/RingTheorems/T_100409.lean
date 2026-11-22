module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100409` — an arithmetical reduced semilocal ring is semihereditary

**Citation:** none (`citation: []`); no published source was identified.

**Proof** (`CoherentRules.semihereditary_of_distrib_of_finite_maximal`): every `R_𝔪` is a
reduced chain ring, hence a valuation domain.  So each minimal prime is `ker (R → R_𝔪)` for a
maximal `𝔪` above it: there are finitely many (`R` is semilocal) and they are pairwise comaximal.
`R` is reduced, so the Chinese remainder theorem gives `R ≅ ∏ R/𝔭`; each `R/𝔭` is an
arithmetical domain, i.e. a Prüfer domain (`projective_of_fg_of_localization_valuationRing`), and
finite products of semihereditary rings are semihereditary (`MP_5_P_71`).

**Statement vs entry:** identical. -/

variable {R : Type u} [Ring R]

/-- **T_100409**: arithmetical ∧ reduced ∧ semilocal ⟹ semihereditary (both sides). -/
@[dart_ring_theorem]
theorem T_100409 : P_159 R ∧ P_10 R ∧ P_24 R → P_71.left R ∧ P_71.right R := by
  rintro ⟨⟨hcomm, hd⟩, hred, hsl⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsReduced R := hred
  have h : P_71.left R := by
    rcases subsingleton_or_nontrivial R with hR | hR
    · intro I _
      have : Subsingleton I := inferInstance
      exact Module.Projective.of_free
    · exact CoherentRules.semihereditary_of_distrib_of_finite_maximal hd
        (CoherentRules.finite_maximal_of_isArtinianRing_quotient hsl)
  exact ⟨h, P_71.well_defined (RingEquiv.toOpposite R) h⟩

end DartLean
