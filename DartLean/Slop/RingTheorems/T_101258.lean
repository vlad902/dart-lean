module

public import DartLean.Slop.QuasiFrobenius.LocalPerfectINHelpers
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101258` — local ∧ perfect (L) ∧ IN (R) ∧ simple socle (L) ⟹ dual (R)

**Proof.**  No published source is known (Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, J. Algebra 226 (2000), and Nicholson–Yousif, *Quasi-Frobenius Rings*
(2003), have only two-sided IN results).  Let `R` be local and left perfect (`J` left T-nilpotent), right IN,
and suppose `R` is not right dual.  `LocalPerfectIN.exists_witness` gives `w` with `J w = 0` and
`w c ≠ 0` for some `c ∈ J`: a left perfect right IN ring that is not right dual has an element
`v ≠ 0` with `R v ∩ l(J) = 0`; one with no such `v r` (`r ∈ J`) exists by left T-nilpotence, and
the right IN condition on `v r R`, `(v r + a v) R` gives `v J ⊆ a v J ⊆ aⁿ v J = 0` for `a ∈ J`
with `a v ≠ 0`, so `J v = 0`.  Left T-nilpotence again gives `k = w y ≠ 0` with `k J = 0`.
Both `R w` and `R k` are killed by `J`, so lie in `Soc(_R R)`; this socle is simple, so
`R w = Soc(_R R) = R k` and `w ∈ R k`, whence `w J = 0`.  Contradiction. -/

variable {R : Type u} [Ring R]

/-- **T_101258**: a local, left perfect, right IN ring with simple left socle is right dual. -/
@[dart_ring_theorem]
theorem T_101258 : P_23 R ∧ P_82.left R ∧ P_106.right R ∧ P_98.left R → P_91.right R := by
  rintro ⟨h23, h82, h106, h98⟩
  have : IsLocalRing R := h23
  by_contra hnd
  obtain ⟨w, hJw, c, hc, hwc⟩ := LocalPerfectIN.exists_witness h82 h106 hnd
  have hw0 : w ≠ 0 := fun h => hwc (by rw [h, zero_mul])
  obtain ⟨y, hk0, hkJ⟩ := LocalPerfectIN.exists_deep h82 hw0
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h82.1
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  have hatom : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp h98
  have hsoc : ∀ x : R, x ≠ 0 → (∀ j ∈ Ring.jacobson R, j * x = 0) →
      Ideal.span {x} = Ring.socle R := fun x hx0 hx =>
    (hatom.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).2
      (rightAnnihilatorIdeal_jacobson_le_socle R (mem_rightAnnihilatorIdeal.mpr hx)))).resolve_left
      (by simpa [Ideal.span_singleton_eq_bot] using hx0)
  have hk := hsoc (w * y) hk0 fun j hj => by rw [← mul_assoc, hJw j hj, zero_mul]
  have hw := hsoc w hw0 hJw
  have hmem : w ∈ Ideal.span {w * y} := by
    rw [hk, ← hw]
    exact Ideal.mem_span_singleton_self w
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hmem
  exact hwc (by rw [← ha, mul_assoc, hkJ c hc, mul_zero])

/-- The mirror of `T_101258`: a local, right perfect, left IN ring with simple right socle is left
dual. -/
theorem T_101258_left : P_23 R ∧ P_82.right R ∧ P_106.left R ∧ P_98.right R → P_91.left R :=
  fun ⟨h23, h82, h106, h98⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101258 ⟨(SymmetricRingProperty.symmetric_iff' R P_23).mp h23,
      (RingProperty.right_iff_left_op R).mp h82, (RingProperty.left_iff_right_op R).mp h106,
      (RingProperty.right_iff_left_op R).mp h98⟩)

end DartLean
