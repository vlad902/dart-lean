module

public import DartLean.Slop.QuasiFrobenius.LocalPerfectINHelpers
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101260` — local ∧ perfect (L) ∧ IN (R) ∧ reversible ⟹ dual (R)

**Proof.**  No published source is known (Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, J. Algebra 226 (2000), and Nicholson–Yousif, *Quasi-Frobenius Rings*
(2003), have only two-sided IN results).  Let `R` be local and left perfect, right IN and reversible, and
suppose `R` is not right dual.  `LocalPerfectIN.exists_witness` gives `w` with `J w = 0` and
`w c ≠ 0` for some `c ∈ J` (see `T_101258` for the argument).  Then `c w = 0 ≠ w c`, so `R` is
not reversible. -/

variable {R : Type u} [Ring R]

/-- **T_101260**: a local, left perfect, right IN, reversible ring is right dual. -/
@[dart_ring_theorem]
theorem T_101260 : P_23 R ∧ P_82.left R ∧ P_106.right R ∧ P_35 R → P_91.right R := by
  rintro ⟨h23, h82, h106, h35⟩
  have : IsLocalRing R := h23
  by_contra hnd
  obtain ⟨w, hJw, c, hc, hwc⟩ := LocalPerfectIN.exists_witness h82 h106 hnd
  exact hwc (h35 c w (hJw c hc))

/-- The mirror of `T_101260`: a local, right perfect, left IN, reversible ring is left dual. -/
theorem T_101260_left : P_23 R ∧ P_82.right R ∧ P_106.left R ∧ P_35 R → P_91.left R :=
  fun ⟨h23, h82, h106, h35⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101260 ⟨(SymmetricRingProperty.symmetric_iff' R P_23).mp h23,
      (RingProperty.right_iff_left_op R).mp h82, (RingProperty.left_iff_right_op R).mp h106,
      (SymmetricRingProperty.symmetric_iff' R P_35).mp h35⟩)

end DartLean
