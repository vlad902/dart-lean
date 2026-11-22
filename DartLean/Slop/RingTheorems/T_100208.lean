module

public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingTheorems.T_89
public import DartLean.Slop.RingTheorems.T_30
public import DartLean.Slop.Regular.GoodearlSimple

@[expose] public section

universe u

namespace DartLean

/-! # `T_100208` — a directly finite, directly irreducible, regular self-injective ring is simple

**Citation** (`T_100208/CITE.yaml`): K. R. Goodearl, *Von Neumann Regular Rings*, Pitman (1979),
Theorem 9.25, p. 105: in a directly finite regular right self-injective ring every nonzero two-sided
ideal contains a nonzero central idempotent, which in a directly irreducible ring is `1`.  The
prime case is C. Faith, *Rings and Things and a Fine Array of Twentieth Century Associative
Algebra*, AMS (1999), Theorem 4.7A (Utumi), p. 96.

**Generalization.**  The entry assumes *prime* (`PROP_000009`); the proof only uses *directly
irreducible* (`PROP_000038`), which is weaker (`LOG_000030`: prime ⟹ directly irreducible), so
`T_100208` assumes `P_38` instead.  The entry's form is `T_100208_entry`.  The rule is proved on
both sides (`LOG.yaml` has `symmetric: false`); the core is
`isSimpleRing_of_isCSRing_of_directlyIrreducible` (`DartLean/Slop/Regular/GoodearlSimple.lean`, Goodearl
9.25).  `Nontrivial R` is assumed (DaRT's standing assumption; the zero ring is not simple). -/

variable {R : Type u} [Ring R]

/-- Left-handed core. -/
theorem P_3_of_P_14_of_P_80_left [Nontrivial R] (hreg : P_14 R) (hinj : P_80.left R)
    (hirr : P_38 R) (hdf : P_41 R) : P_3 R :=
  isSimpleRing_of_isCSRing_of_directlyIrreducible hreg (T_89 hinj).1
    (Module.Baer.of_injective hinj) hirr hdf

/-- **T_100208**, generalized (DaRT side codes `0 ∧ 3 ∧ 0 ∧ 0 ⟹ 0`, plus the mirror):
*regular ∧ self-injective (left or right) ∧ directly irreducible ∧ directly finite ⟹ simple*. -/
@[dart_ring_theorem]
theorem T_100208 [Nontrivial R] :
    P_14 R ∧ (P_80.left R ∨ P_80.right R) ∧ P_38 R ∧ P_41 R → P_3 R := by
  rintro ⟨hreg, hinj | hinj, hirr, hdf⟩
  · exact P_3_of_P_14_of_P_80_left hreg hinj hirr hdf
  · exact (SymmetricRingProperty.symmetric_iff R P_3).mpr
      (P_3_of_P_14_of_P_80_left (P_14.symmetric hreg) hinj (P_38.symmetric hirr)
        (P_41.symmetric hdf))

/-- **T_100208** as stated (Faith 4.7A): regular ∧ right self-injective ∧ prime ∧ directly finite ⟹
simple. -/
theorem T_100208_entry [Nontrivial R] :
    P_14 R ∧ P_80.right R ∧ P_9 R ∧ P_41 R → P_3 R := fun ⟨hreg, hinj, hp, hdf⟩ =>
  T_100208 ⟨hreg, Or.inr hinj, T_30 hp, hdf⟩

end DartLean
