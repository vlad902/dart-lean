module

public import DartLean.Slop.Valuation.NormalGoldmanGlobal
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.Valuation.FGCSemilocal
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101196` — almost maximal domain ∧ Goldman domain ⟹ semilocal

**Proof** (`NormalGoldman.finite_setOf_isMaximal`).  Let `v ≠ 0` be a Goldman element: every nonzero
`q` divides a power of `v`.  Every nonzero maximal ideal `M` contains some `q ≠ 0`, hence `v` (`M` is
prime).  `R ⧸ vR` is linearly compact (almost maximal), so has finitely many maximal ideals.  Hence
`R` has finitely many maximal ideals.  Integral closure is not used.

**Citation.**  None: DaRT's publication list and the held literature (Zelinsky 1953, Brandal 1973 /
LNM 723, Matlis, Gilmer) were searched; the argument is this project's own.
-/

/-- **T_101196** (`0:169 ∧ 0:145 ⟹ 0:24`): *an almost maximal Goldman domain is semilocal*. -/
@[dart_ring_theorem]
theorem T_101196 {R : Type u} [Ring R] : P_169 R ∧ P_145 R → P_24 R := by
  rintro ⟨h169, h145⟩
  obtain ⟨_, _, h174c⟩ := h169
  obtain ⟨_, h174'⟩ := h174c
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hq : ∀ I : Ideal R, I ≠ ⊥ → IsLinearlyCompact (R ⧸ I) (R ⧸ I) := fun I hI =>
    (p170_left_iff_isLinearlyCompact (R ⧸ I)).mp (h174' I hI).2
  obtain ⟨_, _, v, hv, hloc⟩ := h145
  exact P_24_of_finite_maximal
    (NormalGoldman.finite_setOf_isMaximal hq hv (NormalGoldman.dvd_pow_of_isLocalization_away hloc))

end DartLean
