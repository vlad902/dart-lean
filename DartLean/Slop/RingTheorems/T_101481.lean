module

public import DartLean.Slop.RingTheorems.T_101479.SocleBlocks
public import DartLean.Slop.RingTheorems.T_100883
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_30
public import DartLean.Slop.Injectivity.SimpleInjectiveRules

@[expose] public section

namespace DartLean

/-! # Simple Artinian rings from two-sided simple-injectivity

Every minimal one-sided ideal of a semiprime two-sided simple-injective ring lies
in a simple Artinian central direct factor. Direct irreducibility makes that
factor the entire ring. In particular the result holds for prime rings.
The converse follows from semisimplicity.

The proof uses the full dual pairing of a minimal idempotent's two spans.
No published source for this characterization is known.
-/

open SimpleInjectiveBlocks

variable {R : Type*} [Ring R]

private theorem simpleArtinian_of_left_socle (hsemi : P_11 R) (hirr : P_38 R)
    (hL : P_107.left R) (hR : P_107.right R) (hsoc : P_100.left R) : P_4 R := by
  change Ring.socle R ≠ ⊥ at hsoc
  rw [socle_eq_sSup_atoms, Ne, sSup_eq_bot] at hsoc
  push Not at hsoc
  obtain ⟨I, hI, -⟩ := hsoc
  obtain ⟨B, -⟩ := exists_block hL hR hsemi hI
  have hB : B.id = 1 := (hirr B.id B.idem B.central).resolve_left B.id_ne_zero
  rcases B with ⟨e, he, hc, h⟩
  change e = 1 at hB
  subst e
  exact P_4.well_defined Corner.oneEquiv h

private theorem of_simpleArtinian_left (h : P_4 R) :
    P_11 R ∧ P_38 R ∧ P_107.left R ∧ P_107.right R ∧ P_100.left R := by
  have h' := BaerRegularDF.of_P_4 h
  obtain ⟨hs, ha⟩ := h
  have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
  exact ⟨(fun a ha => by obtain ⟨b, hb⟩ := h'.2.1 a; exact hb.trans (ha b)), h'.1,
    SimpleInjectiveRules.P_107_left_of_isSemisimpleRing,
    SimpleInjectiveRules.P_107_left_of_isSemisimpleRing (R := Rᵐᵒᵖ), h'.2.2.2.2⟩

/-- The left-socle form of the characterization. -/
theorem T_101481_left :
    P_11 R ∧ P_38 R ∧ P_107.left R ∧ P_107.right R ∧ P_100.left R ↔ P_4 R :=
  ⟨fun ⟨hs, hi, hL, hR, hS⟩ => simpleArtinian_of_left_socle hs hi hL hR hS,
    of_simpleArtinian_left⟩

/-- A directly irreducible semiprime ring with two-sided simple-injectivity
and nonzero right socle is simple Artinian, and conversely. -/
@[dart_ring_theorem]
theorem T_101481 :
    P_11 R ∧ P_38 R ∧ P_107.left R ∧ P_107.right R ∧ P_100.right R ↔ P_4 R := by
  refine ⟨fun ⟨hs, hi, hL, hR, hS⟩ => (P_4.symmetric_iff R).mpr
    (T_101481_left.mp ⟨P_11.symmetric hs, P_38.symmetric hi, hR,
      (RingProperty.left_iff_right_op R).mp hL, hS⟩), ?_⟩
  intro h
  obtain ⟨hs, hi, hL, hR, hS⟩ := T_101481_left.mpr (P_4.symmetric h)
  exact ⟨(P_11.symmetric_iff R).mpr hs, (P_38.symmetric_iff R).mpr hi, (RingProperty.left_iff_right_op R).mpr hR, hL, hS⟩

/-- The prime specialization records the contrapositive that negates primeness. -/
@[dart_ring_theorem]
theorem T_101481_2 :
    P_9 R ∧ P_107.left R ∧ P_107.right R ∧ P_100.right R → P_4 R :=
  fun ⟨hp, hL, hR, hS⟩ => T_101481.mp ⟨T_29 hp, T_30 hp, hL, hR, hS⟩

/-- The prime specialization with nonzero left socle. -/
theorem T_101481_2_left :
    P_9 R ∧ P_107.left R ∧ P_107.right R ∧ P_100.left R → P_4 R :=
  fun ⟨hp, hL, hR, hS⟩ => T_101481_left.mp ⟨T_29 hp, T_30 hp, hL, hR, hS⟩

end DartLean
