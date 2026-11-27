module

public import DartLean.Slop.QuasiFrobenius.LocalPerfectINHelpers
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingTheorems.T_104
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_124
public import DartLean.Slop.RingTheorems.T_158
public import DartLean.Slop.RingTheorems.T_239
public import DartLean.Slop.RingTheorems.T_551
public import DartLean.Slop.RingTheorems.T_552
public import DartLean.Slop.RingTheorems.T_100002
public import DartLean.Slop.RingTheorems.T_100106
public import DartLean.Slop.RingTheorems.T_100770
public import DartLean.Slop.RingTheorems.T_100771
public import DartLean.Slop.RingTheorems.T_100823

@[expose] public section

universe u

namespace DartLean

/-! # `T_101258` — perfect (L) ∧ IN (R) ∧ simple socle (L) ⟹ dual (R)

`T_101258/LOG.yaml`: "ring is perfect on the left AND ring is Ikeda-Nakayama on the right AND ring
is simple socle on the left ===> ring is dual on the right".

**Proof.**  No published source is known (Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, J. Algebra 226 (2000), and Nicholson–Yousif, *Quasi-Frobenius Rings*
(2003), have only two-sided IN results).  The zero ring is right dual; otherwise `R` is local:
left perfect ⟹ semiperfect (`T_106`, `T_100002`) and, via right IN, Kasch on the left
(`T_104`, `T_124`, `T_158`, `T_100823`, `T_551`, `T_552`, `T_100106`); left Kasch with simple left
socle gives top simple and no nontrivial idempotents (`T_100771`, `T_100770`); semiperfect with no
nontrivial idempotents is local (`T_239`).  So let `R` be local and left perfect (`J` left
T-nilpotent), right IN, and suppose `R` is not right dual.  `LocalPerfectIN.exists_witness` gives `w` with `J w = 0` and
`w c ≠ 0` for some `c ∈ J`: a left perfect right IN ring that is not right dual has an element
`v ≠ 0` with `R v ∩ l(J) = 0`; one with no such `v r` (`r ∈ J`) exists by left T-nilpotence, and
the right IN condition on `v r R`, `(v r + a v) R` gives `v J ⊆ a v J ⊆ aⁿ v J = 0` for `a ∈ J`
with `a v ≠ 0`, so `J v = 0`.  Left T-nilpotence again gives `k = w y ≠ 0` with `k J = 0`.
Both `R w` and `R k` are killed by `J`, so lie in `Soc(_R R)`; this socle is simple, so
`R w = Soc(_R R) = R k` and `w ∈ R k`, whence `w J = 0`.  Contradiction. -/

variable {R : Type u} [Ring R]

/-- A nontrivial left perfect, right IN ring with simple left socle is local. -/
theorem T_101258_local [Nontrivial R] (h82 : P_82.left R) (h106 : P_106.right R)
    (h98 : P_98.left R) : P_23 R := by
  have h25 : P_25 R := T_106 (Or.inl h82)
  have h83 : P_83.right R := (T_124 (T_104 (Or.inl h82))).2
  have h92 : P_92.right R := T_100823_right ⟨T_158 (R := Rᵐᵒᵖ) h106, h83⟩
  have h81 : P_81.left R := (T_100106_mirror.mpr ⟨h25, h92, T_552 (T_551 h82)⟩).2.1
  have h29 : P_29 R := T_100771 ⟨h81, h98⟩
  exact T_239 ⟨(T_100002.mpr h25).1, (T_100770 ⟨h29, h98⟩).1⟩

/-- **T_101258**: a left perfect, right IN ring with simple left socle is right dual. -/
@[dart_ring_theorem]
theorem T_101258 : P_82.left R ∧ P_106.right R ∧ P_98.left R → P_91.right R := by
  rintro ⟨h82, h106, h98⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro B
    ext x
    obtain rfl : x = 0 := Subsingleton.elim _ _
    simp [B.zero_mem]
  have : IsLocalRing R := T_101258_local h82 h106 h98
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

/-- The mirror of `T_101258`: a right perfect, left IN ring with simple right socle is left
dual. -/
theorem T_101258_left : P_82.right R ∧ P_106.left R ∧ P_98.right R → P_91.left R :=
  fun ⟨h82, h106, h98⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101258 ⟨(RingProperty.right_iff_left_op R).mp h82, (RingProperty.left_iff_right_op R).mp h106,
      (RingProperty.right_iff_left_op R).mp h98⟩)

end DartLean
