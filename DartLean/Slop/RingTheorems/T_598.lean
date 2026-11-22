module

public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingTheorems.T_125
public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Excellence.ExcellenceRulesBasic

@[expose] public section

universe u

namespace DartLean

/-- DART `LOG_000598`: *"ring is commutative AND ring is semilocal AND ring is strongly
`π`-regular `===>` ring is J-1."*

No citation (`citation: []`).  Strongly `π`-regular implies `π`-regular (`T_125`), and a
commutative `π`-regular ring is zero-dimensional, so every prime is maximal; semilocal makes the
maximal ideals finite (`not_P_24_of_infinite_maximal`), so `Spec R` is a finite T₁ space, hence
discrete, and every subset — the regular locus included — is open
(`isOpen_regularLocus_of_krullDimLE_zero_of_finite_maximal`). -/
@[dart_ring_theorem]
theorem T_598 {R : Type u} [Ring R] : P_1 R ∧ P_24 R ∧ P_45 R → P_141 R := by
  rintro ⟨hc, hsl, hspi⟩
  have hc' : IsMulCommutative R := hc
  let _ : CommRing R := IsMulCommutative.instCommRing
  have := ExcellenceRulesBasic.krullDimLE_zero_of_piRegular (R := R) (T_125 hspi)
  have hfin : {I : Ideal R | I.IsMaximal}.Finite :=
    Set.not_infinite.mp fun hinf => SemilocalRefute.not_P_24_of_infinite_maximal hinf hsl
  exact ⟨hc', ExcellenceRulesBasic.isOpen_regularLocus_of_krullDimLE_zero_of_finite_maximal R hfin⟩

end DartLean
