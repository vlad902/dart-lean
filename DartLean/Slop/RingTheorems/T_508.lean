module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Modules.CoherentRules

@[expose] public section

universe u

namespace DartLean

section Comm

variable {R : Type u} [CommRing R]

/-- `T_508` over `[CommRing R]`, with Mathlib's `ringKrullDim`.

**Proof.** `IsHLocal`'s finiteness clause follows from
`DartLean.CoherentRules.finite_maximal_of_isArtinianRing_quotient` (restricting the finite set of *all*
maximal ideals to those containing a given `I`); its uniqueness clause is immediate once every
nonzero prime `P` is already maximal, which dimension `1` gives for a domain
(`Ideal.IsPrime.isMaximal_of_ne_bot`): `P` itself witnesses existence, and any other maximal ideal
`m ⊇ P` collapses to `P` by `P`'s own maximality (`Ideal.IsMaximal.eq_of_le`). -/
theorem T_508_comm : (P_1 R ∧ P_24 R ∧ P_8 R ∧ ringKrullDim R = 1) → P_166 R := by
  rintro ⟨-, hsl, hdom, hd⟩
  have hdom' : IsDomain R := hdom
  have hsl' : IsArtinianRing (R ⧸ Ring.jacobson R) := hsl
  have hfin := DartLean.CoherentRules.finite_maximal_of_isArtinianRing_quotient hsl'
  refine ⟨inferInstance, hdom', fun I _ _ => hfin.subset fun m hm => hm.1, ?_⟩
  intro P hP hP0
  have := hP
  have hKD : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hd.le
  have hPmax : P.IsMaximal := hP.isMaximal_of_ne_bot hP0
  exact ⟨P, ⟨hPmax, le_rfl⟩, fun m ⟨hm, hPm⟩ => (hPmax.eq_of_le hm.ne_top hPm).symm⟩

end Comm

section Ring

variable {R : Type u} [Ring R]

/-- DART `LOG_000508`: *"ring is commutative AND ring is semilocal AND ring is domain AND has
Krull dimension (classical) 1 `===>` ring is $h$-local domain."*

Stated over `[Ring R]` with `ringClassicalKrullDim`, DART's classical Krull dimension. The ring is
commutative by `P_1`; there `ringClassicalKrullDim` is Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), which reduces this to `T_508_comm`. -/
@[dart_ring_theorem]
theorem T_508 : (P_1 R ∧ P_24 R ∧ P_8 R ∧ ringClassicalKrullDim R = 1) → P_166 R := by
  rintro ⟨hcomm, hsl, hdom, hd⟩
  let : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  exact T_508_comm ⟨hcomm, hsl, hdom, (ringClassicalKrullDim_eq_ringKrullDim R).symm.trans hd⟩

end Ring

end DartLean
