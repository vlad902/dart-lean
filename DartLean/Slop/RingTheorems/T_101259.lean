module

public import DartLean.Slop.QuasiFrobenius.LocalPerfectINHelpers
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_101259` — local ∧ perfect (L) ∧ IN (R) ∧ principally injective (L) ⟹ dual (R)

**Proof.**  No published source is known (Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, J. Algebra 226 (2000), and Nicholson–Yousif, *Quasi-Frobenius Rings*
(2003), have only two-sided IN results).  Let `R` be local and left perfect, right IN, left P-injective, and
suppose `R` is not right dual.  `LocalPerfectIN.exists_witness` gives `w` with `J w = 0` and
`w c ≠ 0` for some `c ∈ J` (see `T_101258` for the argument), and left T-nilpotence gives
`k = w y ≠ 0` with `k J = 0`.  Then `l(k) ⊆ J = l(w)`, so left P-injectivity
(`r(l(k)) = k R`, `P_95_iff`) gives `w = k t`, and `w c = k (t c) = 0`.  Contradiction.

Only maps out of the simple left ideal `R k` are extended, so left mininjectivity would do. -/

variable {R : Type u} [Ring R]

/-- **T_101259**: a local, left perfect, right IN, left principally injective ring is right
dual. -/
@[dart_ring_theorem]
theorem T_101259 : P_23 R ∧ P_82.left R ∧ P_106.right R ∧ P_95.left R → P_91.right R := by
  rintro ⟨h23, h82, h106, h95⟩
  have : IsLocalRing R := h23
  by_contra hnd
  obtain ⟨w, hJw, c, hc, hwc⟩ := LocalPerfectIN.exists_witness h82 h106 hnd
  have hw0 : w ≠ 0 := fun h => hwc (by rw [h, zero_mul])
  obtain ⟨y, hk0, hkJ⟩ := LocalPerfectIN.exists_deep h82 hw0
  obtain ⟨t, ht⟩ := (P_95_iff R).mp h95 (w * y) w fun x hx =>
    hJw x (LocalPerfectIN.mem_of_mul_eq_zero hk0 hx)
  exact hwc (by rw [ht, mul_assoc, hkJ _ ((Ring.jacobson R).mul_mem_left t hc)])

/-- The mirror of `T_101259`: a local, right perfect, left IN, right principally injective ring
is left dual. -/
theorem T_101259_left : P_23 R ∧ P_82.right R ∧ P_106.left R ∧ P_95.right R → P_91.left R :=
  fun ⟨h23, h82, h106, h95⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101259 ⟨(SymmetricRingProperty.symmetric_iff' R P_23).mp h23,
      (RingProperty.right_iff_left_op R).mp h82, (RingProperty.left_iff_right_op R).mp h106,
      (RingProperty.right_iff_left_op R).mp h95⟩)

end DartLean
