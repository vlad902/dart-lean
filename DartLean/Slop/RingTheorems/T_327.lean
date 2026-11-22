module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_124.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Core step of `LOG_000327`: in a commutative domain, DART's "ACC principal"
(`WellFoundedGT` on the principal ideals, i.e. `P_88`) gives Mathlib's `WfDvdMonoid`.

This is exactly `WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt`; the only work is
converting `WellFoundedGT {I : Ideal R // I.IsPrincipal}` into the `Set.WellFoundedOn` phrasing
(they are definitionally the same well-foundedness statement). -/
private theorem T_327_wfDvdMonoid {R : Type*} [CommRing R] [IsDomain R]
    (h : WellFoundedGT {I : Ideal R // I.IsPrincipal}) : WfDvdMonoid R :=
  WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt h

/-- Core step of `LOG_000327`: a `WfDvdMonoid` domain is atomic in DART's `P_124` sense, i.e.
every nonzero nonunit is *exactly* (not merely up to associates) a product of a list of
irreducibles.

`WfDvdMonoid.exists_factors` supplies a multiset `f` of irreducibles with `Associated f.prod a`.
Since `a` is not a unit, `f` is nonempty, so we may absorb the unit witnessing the association
into one of its members (`irreducible_mul_units`) and get an exact product. -/
private theorem T_327_atomic {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    (a : R) (ha0 : a ≠ 0) (haU : ¬IsUnit a) :
    ∃ l : List R, (∀ b ∈ l, Irreducible b) ∧ l.prod = a := by
  obtain ⟨f, hirr, u, hu⟩ := WfDvdMonoid.exists_factors a ha0
  -- `f` cannot be empty: otherwise `a = u` would be a unit.
  have hf : f ≠ 0 := by
    rintro rfl
    simp only [Multiset.prod_zero, one_mul] at hu
    exact haU (hu ▸ u.isUnit)
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hf
  obtain ⟨f', rfl⟩ := Multiset.exists_cons_of_mem hp
  refine ⟨(p * u) :: f'.toList, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (irreducible_mul_units u).mpr (hirr p (Multiset.mem_cons_self _ _))
    · exact hirr b (Multiset.mem_cons_of_mem (Multiset.mem_toList.mp hb))
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, Multiset.prod_cons]
    ring

/-- DART `LOG_000327`: "ring is ACC principal on the left or right AND ring is commutative AND
ring is domain ⟹ ring is atomic domain".

(DART's byte-identical duplicate `LOG_000289` was **deactivated** upstream; `LOG_000327` — which
additionally cites `CITE_000047` — is the surviving copy, so the proof lives here.)

DART encodes the ACC-principal hypothesis with side code `4`, i.e. the *disjunction* of the left
and right readings of `PROP_000088`. `P_88` is a plain (non-symmetric) `RingProperty`, so that
disjunction is spelled `P_88.left R ∨ P_88.right R`. Under the commutativity hypothesis the two
readings coincide anyway (`RingProperty.left_iff_right_of_isMulCommutative`), so the disjunction
carries no extra strength
here.

Mathematically this is the classical fact that an ACCP domain is atomic; Mathlib packages ACCP
for commutative domains as `WfDvdMonoid` (`WfDvdMonoid.of_setOfPred_isPrincipal_wellFoundedOn_gt`)
and atomicity as `WfDvdMonoid.exists_factors`. -/
@[dart_ring_theorem]
theorem T_327 : (P_88.left R ∨ P_88.right R) ∧ P_1 R ∧ P_8 R → P_124 R := by
  dsimp [P_1, P_8, P_88, P_124, RingProperty.left, RingProperty.right]
  rintro ⟨hacc, hcomm, hdom⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, ?_⟩
  -- Collapse the left/right disjunction using commutativity.
  have hacc' : WellFoundedGT {I : Ideal R // I.IsPrincipal} := by
    rcases hacc with h | h
    · exact h
    · exact (RingProperty.left_iff_right_of_isMulCommutative (P := P_88) hcomm).mpr h
  have _ := T_327_wfDvdMonoid hacc'
  exact T_327_atomic

end DartLean
