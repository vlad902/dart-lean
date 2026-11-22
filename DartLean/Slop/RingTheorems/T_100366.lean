module

public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Valuation.FGCSemilocal
public import DartLean.Slop.RingTheorems.T_100359

@[expose] public section

universe u

namespace DartLean

/-! # `T_100366` — an h-local domain that is not semilocal is semiprimitive

**Citation.**  None (`citation: []`); no explicit statement is known.

**Proof.**  A nonzero `x ∈ J(R)` lies in every maximal ideal; the first h-local clause puts the
nonzero ideal `J(R)` in only finitely many maximal ideals, so `R` has finitely many maximal ideals
and is semilocal (`P_24_of_finite_maximal`).

**Generalization over the entry.**  Only the first h-local clause is used (the domain hypothesis
and "every nonzero prime lies in a unique maximal ideal" are not).  The corollary
`T_100366_semiNoetherian` (no row; derivable with `T_100359`) adds semi-Noetherian on both sides. -/

variable {R : Type u} [Ring R]

/-- **T_100366** (DaRT side codes `0 ∧ ¬0 ⟹ 0`): *h-local domain ∧ not semilocal ⟹ semiprimitive*. -/
@[dart_ring_theorem]
theorem T_100366 :
    P_166 R ∧ ¬ P_24 R → P_6 R :=
  fun ⟨hc0, hc1⟩ => by
  revert hc0 hc1
  rintro ⟨hcomm, -, hhl⟩ h24
  let : CommRing R := IsMulCommutative.instCommRing
  by_contra hJ
  apply h24
  refine P_24_of_finite_maximal ((hhl.finite_maximal _ hJ).subset fun m hm => ⟨hm, ?_⟩)
  rw [Ring.jacobson_eq_sInf_isMaximal]
  exact sInf_le hm

/-- Corollary of **T_100366** and **T_100359** (no row): such a ring is semi-Noetherian on both sides. -/
theorem T_100366_semiNoetherian (h166 : P_166 R) (h24 : ¬ P_24 R) :
    P_176.left R ∧ P_176.right R :=
  T_100359 (T_100366 ⟨h166, h24⟩)

end DartLean
