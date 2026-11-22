module

public import DartLean.Slop.RingTheorems.T_100260.DistributiveSelfInjective
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_131
public import DartLean.Slop.RingTheorems.T_136
public import DartLean.Slop.RingTheorems.T_166

@[expose] public section

universe u

namespace DartLean

/-! # `T_100260` — a left distributive left self-injective ring is right distributive,
semiregular, Abelian and right Bezout

**Citation** (`T_100260/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 8.21(2): a left distributive left self-injective ring is a right
distributive semiregular normal right Bezout ring (and `A/J(A)` is strongly regular — not a DaRT
atom, omitted).

**Statement vs. entry.**  Same row; the entry was marked `symmetric: true`, but the mirror
(`T_100260_mirror`) holds as well, so `LOG.yaml` has `symmetric: false`.  The only new content is
the core `P_104.left ∧ P_80.left ⟹ P_104.right`
(`DistributiveSelfInjective.P_104_right_of_P_104_left_of_P_80_left`), proved by a short
annihilator argument (Ikeda–Nakayama + `r(l(a)) = aR`) instead of Tuganbaev's Proposition 8.11;
the rest is `T_89`/`T_136` (semiregular), `T_166` (Abelian) and `T_100120` with `T_131`
(right Bezout from right distributive + exchange). -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_100260 : P_104.left R ∧ P_80.left R →
    P_104.right R ∧ P_50 R ∧ P_40 R ∧ P_67.right R := by
  rintro ⟨hd, hinj⟩
  have hdr := DistributiveSelfInjective.P_104_right_of_P_104_left_of_P_80_left hd hinj
  have h50 : P_50 R := T_136 (Or.inl (T_89 hinj))
  exact ⟨hdr, h50, T_166 (Or.inl hd), (T_100120 ⟨T_131 h50, hdr⟩).1⟩

/-- The left–right mirror of `T_100260`. -/
theorem T_100260_mirror : P_104.right R ∧ P_80.right R →
    P_104.left R ∧ P_50 R ∧ P_40 R ∧ P_67.left R := by
  rintro ⟨hd, hinj⟩
  obtain ⟨h1, h2, h3, h4⟩ := T_100260 (R := Rᵐᵒᵖ) ⟨hd, hinj⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr h1, (P_50.symmetric_iff R).mpr h2,
    (P_40.symmetric_iff R).mpr h3, (RingProperty.left_iff_right_op R).mpr h4⟩

end DartLean
