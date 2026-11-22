module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.Modules.LocalProjectiveFree
public import DartLean.Slop.Regular.Vaserstein

@[expose] public section

universe u

namespace DartLean

/-! # `T_100446` — a local semihereditary ring is a semifir

**Citation** (`T_100446/CITE.yaml`): C. Faith, *Coherent rings and annihilator conditions in
matrix and polynomial rings*, in *Handbook of Algebra*, Vol. 3 (M. Hazewinkel, ed.), Elsevier
(2003) 399–428, Remark 2.0C: a local right semihereditary ring is a semifir (f.g. projectives over
a local ring are free, Kaplansky).

**Statement vs. entry.**  Same as the entry (local ∧ right semihereditary ⟹ semifir); the mirror
(local ∧ left semihereditary ⟹ semifir) is `P_15_of_local_of_semihereditary_left`, so the row is
`symmetric: false`.

Proof (left-handed): a f.g. left ideal `I` is f.g. projective, hence free over the local ring `R`
(`exists_linearEquiv_pi_of_projective`, by Nakayama on a minimal generating family).  A local ring
has stable range one (`isStableRange1_of_isLocalRing`), hence is stably finite (Vaserstein), and a
nontrivial stably finite ring has the rank condition, hence IBN. -/

variable {R : Type u} [Ring R]

/-- A (noncommutative) local ring has invariant basis number. -/
theorem invariantBasisNumber_of_isLocalRing [IsLocalRing R] : InvariantBasisNumber R := by
  have : IsStablyFiniteRing R :=
    Vaserstein.isStablyFiniteRing_of_isStableRange1 isStableRange1_of_isLocalRing
  infer_instance

/-- **Left-handed core of `T_100446`**: a local left semihereditary ring is a semifir. -/
theorem P_15_of_local_of_semihereditary_left (h23 : P_23 R) (h71 : P_71.left R) : P_15 R := by
  have : IsLocalRing R := h23
  refine ⟨fun I hI => ?_, invariantBasisNumber_of_isLocalRing⟩
  have : Module.Finite R I := Module.Finite.iff_fg.mpr hI
  have : Module.Projective R I := h71 I hI
  obtain ⟨n, ⟨e⟩⟩ := exists_linearEquiv_pi_of_projective (R := R) (P := I)
  exact Module.Free.of_equiv e.symm

/-- **T_100446** (DaRT side codes `0 ∧ 3 ⟹ 0`): *local ∧ right semihereditary ⟹ semifir*. -/
@[dart_ring_theorem]
theorem T_100446 : P_23 R ∧ P_71.right R → P_15 R := by
  rintro ⟨h23, h71⟩
  exact (SymmetricRingProperty.symmetric_iff R P_15).mpr
    (P_15_of_local_of_semihereditary_left (P_23.symmetric h23) h71)

end DartLean
