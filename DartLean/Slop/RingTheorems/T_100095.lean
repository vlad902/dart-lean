module

public import DartLean.Slop.Completion.LinearCompactSubdirect
public import DartLean.Slop.QuasiFrobenius.CogeneratorIndecomposable
public import DartLean.Slop.RingTheorems.T_252
public import DartLean.Slop.RingTheorems.T_585
public import DartLean.Slop.Completion.LinearCompactDual
public import DartLean.Slop.RingTheorems.T_100145

@[expose] public section

universe u

namespace DartLean

/-! # `T_100095` — commutative subdirectly irreducible: self-injective ⟺ linearly compact

**Citation** (`T_100095/CITE.yaml`): T. Y. Lam, *Exercises in Modules and Rings*, Springer (2007),
comment to Ex. 19.16D, p. 388 (the book prints "locally compact"; linearly compact is meant), and
W. Xue, *Rings with Morita Duality*, Lecture Notes in Math. 1523, Springer (1992), Proposition 6.7
(after P. N. Ánh, *Morita duality for commutative rings*, Comm. Algebra 18 (1990)).

* `⟹` (`P_170_left_of_P_80_left_of_P_178`): a self-injective subdirectly irreducible commutative
  ring has no nontrivial idempotents, so it is local (`isLocalRing_of_injective_of_trivial_idempotents`)
  with nonzero socle, hence Kasch (`T_252_mirror`), hence a cogenerator (Kato,
  `p102_left_of_injective_of_p81`), hence dual (`T_100145`), and then linearly compact by Onodera
  (`T_100082`).  This is Lam's argument (Ex. 19.16D + Müller's theorem (19.68)) with Müller's
  theorem replaced by `T_100082`.
* `⟸` (`LinearCompactSubdirect.injective_of_P_170_of_P_178`): Ánh's theorem, Xue Props 6.1–6.7,
  formalized elementwise; Xue's dual-vector-space step in Prop 6.5 is replaced by two direct
  minimality arguments (see `LinearCompactSubdirect.exists_eq_ann`).

**Statement vs. entry.**  Same as the entry (an iff, sides `0`/`3`); since the ring is commutative
the side of `P_80`/`P_170` is immaterial and both sides follow.  No extra hypothesis
(`Nontrivial` is implied by subdirect irreducibility). -/

variable {R : Type u} [Ring R]

/-- `⟹`, commutative form: self-injective `⟹` linearly compact. -/
theorem P_170_left_of_P_80_left_of_P_178 {R : Type u} [CommRing R] (h80 : P_80.left R)
    (hsi : P_178 R) : P_170.left R := by
  have hcomm : IsMulCommutative R := ⟨⟨mul_comm⟩⟩
  obtain ⟨h, hh, -⟩ := LinearCompactSubdirect.exists_monolith hsi
  have : Nontrivial R := ⟨⟨h, 0, hh⟩⟩
  have hloc : IsLocalRing R := isLocalRing_of_injective_of_trivial_idempotents h80
    fun e he => LinearCompactSubdirect.eq_zero_or_eq_one_of_isIdempotentElem hsi he
  have h100 : P_100.left R := by
    change Ring.socle R ≠ ⊥
    intro hc
    have := isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible hcomm hsi
    rw [hc] at this
    exact (IsSimpleModule.nontrivial R (⊥ : Submodule R R)).exists_pair_ne.elim
      fun a ⟨b, hab⟩ => hab (Subsingleton.elim a b)
  have h81 : P_81.left R := T_252_mirror ⟨hloc, h100⟩
  have h102 : P_102.{u}.left R := p102_left_of_injective_of_p81 h80 h81
  exact LinearCompactDual.P_170_left_of_P_91_left_of_P_80_right (DartLean.T_100145 h102)
    (RingProperty.right_of_isMulCommutative hcomm h80)

/-- **`T_100095`**: for a commutative subdirectly irreducible ring, (right) self-injective
`⟺` (right) linearly compact. -/
@[dart_ring_theorem]
theorem T_100095 : P_1 R ∧ P_178 R ∧ P_80.right R ↔ P_1 R ∧ P_178 R ∧ P_170.right R := by
  refine ⟨fun ⟨h1, hsi, h80⟩ => ⟨h1, hsi, ?_⟩, fun ⟨h1, hsi, h170⟩ => ⟨h1, hsi, ?_⟩⟩
  · have hcomm : IsMulCommutative R := h1
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact RingProperty.right_of_isMulCommutative hcomm (P_170_left_of_P_80_left_of_P_178
      ((RingProperty.left_iff_right_of_isMulCommutative hcomm).2 h80) hsi)
  · have hcomm : IsMulCommutative R := h1
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact RingProperty.right_of_isMulCommutative hcomm
      (LinearCompactSubdirect.injective_of_P_170_of_P_178
        ((RingProperty.left_iff_right_of_isMulCommutative hcomm).2 h170) hsi)

end DartLean
