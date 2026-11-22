module

public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Regular.BaerRegularDedekindFiniteHelpers
public import Mathlib.RingTheory.SimpleRing.Field

@[expose] public section

universe u

namespace DartLean

/-! # `T_100883` — directly irreducible ∧ regular ∧ Baer ∧ Dedekind finite ∧ nonzero socle ⟺ simple Artinian

The informal rule was the implication `⟹`; the converse is elementary, so the theorem is an iff.
Both socle sides work (`T_100883_left`, `T_100883`).

**Proof** (`⟹`).  The project's own proof; a search of the held literature (Goodearl, *von Neumann
Regular Rings*, and the papers mentioning Baer, Dedekind-finite and socle together) found no
source.  Work with left ideals and left annihilators (`P_7` is stated that way); everything is
in `DartLean/Slop/Regular/BaerRegularDedekindFiniteHelpers.lean`.
1. *No infinite biorthogonal system* (`BaerRegularDF.not_biorthogonal`): there are no
   `p n, q n` with `p n q m = δ_{nm} e`, `e ≠ 0`.  Otherwise put `N = l(r(P) ∪ Q) = R m`, correct
   `p' n = p n - p n m`, and let `C = l(r(P) ∪ {m})`.  In `C` the system is total (`a ∈ C`,
   `a q = 0` for all `q` ⟹ `a = 0`) and dense (an idempotent-generated left ideal of `C`
   containing every `p'` is `C`).  The closed left ideals
   `X = C ∩ l(q_odd)`, `Y = C ∩ l(q_even)`, `Z = C ∩ l(q_{2n} + q_{2n+1})`,
   `Z' = C ∩ l(q_{2n+1} + q_{2n+2})`, `X' = X ∩ l(q_0)` satisfy `X ⊕ Z = Y ⊕ Z = Y ⊕ Z' = X' ⊕ Z' = C`
   (Hilbert hotel), so `X ≅ Y ≅ X' ⊊ X`.  Splicing this isomorphism with the identity on
   `R(1 - x)` gives an injective, non-surjective right multiplication `r ↦ r a`; regularity makes
   `a` right invertible and Dedekind finiteness then makes it a unit: contradiction.
2. *Greedy extension* (`exists_central_semisimple`): for a minimal left ideal `R e` (`e`
   idempotent, by regularity), extend a finite system with `f = Σ q_i p_i` while
   `e R (1 - f) R e ≠ 0` (using that `R e` is minimal to rescale).  By 1 this stops; then
   semiprimeness gives `(1 - f) R e = 0 = e R (1 - f)`, so `f` is a central idempotent with
   `R e ⊆ R f` and `R f = Σ R p_i` a finite sum of simple modules.
3. Directly irreducible forces `f = 1` (`f e = e ≠ 0`), so `R` is semisimple, hence Artinian, and a
   semisimple ring without nontrivial central idempotents is simple.

Primeness (DaRT's `P_9`) is never needed: directly irreducible suffices, and the socle side is
immaterial.

(`⟸`).  A simple Artinian ring is semisimple: regular, every left ideal is a summand (Baer),
Artinian rings are Dedekind finite, the centre is a field (directly irreducible), and the socle
is the whole ring on both sides. -/

namespace BaerRegularDF

variable {R : Type u} [Ring R]

theorem isLeftBaerIdem_of_P_7 (h7 : P_7 R) : IsLeftBaerIdem R := fun S =>
  (P7.isCompl_iff_eq_span _).mp (h7 S)

/-- The `⟹` direction, left socle. -/
theorem P_4_of (h38 : P_38 R) (h14 : P_14 R) (h7 : P_7 R) (h41 : P_41 R)
    (h100 : P_100.left R) : P_4 R := by
  have : IsDedekindFiniteMonoid R := h41
  have hreg : IsVonNeumannRegular R := h14
  have h100' : Ring.socle R ≠ ⊥ := h100
  rw [socle_eq_sSup_atoms, Ne, sSup_eq_bot] at h100'
  push Not at h100'
  obtain ⟨L, hL, -⟩ := h100'
  obtain ⟨e, he, rfl⟩ := exists_idem_of_isAtom hreg hL
  have he0 : e ≠ 0 := fun h => hL.1 (by rw [h, Ideal.span_singleton_eq_bot])
  obtain ⟨f, hf, hss, hcen, hfe⟩ :=
    exists_central_semisimple hreg (isLeftBaerIdem_of_P_7 h7) he hL
  have hf1 : f = 1 := by
    rcases h38 f hf hcen with h0 | h1
    · exfalso
      apply he0
      have := hfe 1
      rw [h0, zero_mul, zero_mul, one_mul] at this
      exact this.symm
    · exact h1
  rw [hf1, Ideal.span_singleton_one] at hss
  have : Nontrivial R := nontrivial_of_ne e 0 he0
  have : IsSemisimpleRing R := IsSemisimpleModule.congr Submodule.topEquiv.symm
  exact ⟨isSimpleRing_of_isSemisimpleRing h38, inferInstance⟩

/-- The `⟸` direction, left socle. -/
theorem of_P_4 (h4 : P_4 R) : P_38 R ∧ P_14 R ∧ P_7 R ∧ P_41 R ∧ P_100.left R := by
  obtain ⟨hs, ha⟩ := h4
  have : IsSemisimpleRing R := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr ha
  refine ⟨?_, isVonNeumannRegular_of_isSemisimpleRing R, fun X => exists_isCompl _,
    (inferInstance : IsDedekindFiniteMonoid R), ?_⟩
  · intro e he hcen
    let : Field (Subring.center R) := (IsSimpleRing.isField_center R).toField
    have hc : e ∈ Subring.center R := Subring.mem_center_iff.mpr fun g => (hcen g).symm
    have hmul : (⟨e, hc⟩ : Subring.center R) * (1 - ⟨e, hc⟩) = 0 := by
      apply Subtype.ext
      change e * (1 - e) = 0
      rw [mul_sub, mul_one, he.eq, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · left; exact congrArg Subtype.val h
    · right
      have := congrArg Subtype.val (sub_eq_zero.mp h)
      exact this.symm
  · change Ring.socle R ≠ ⊥
    rw [(socle_eq_top_iff_isSemisimpleRing R).mpr this]
    exact top_ne_bot

end BaerRegularDF

variable {R : Type u} [Ring R]

/-- **`T_100883`, left-socle form** (`0:38 ∧ 0:14 ∧ 0:7 ∧ 0:41 ∧ 2:100 ⟺ 0:4`). -/
theorem T_100883_left : P_38 R ∧ P_14 R ∧ P_7 R ∧ P_41 R ∧ P_100.left R ↔ P_4 R :=
  ⟨fun ⟨h38, h14, h7, h41, h100⟩ => BaerRegularDF.P_4_of h38 h14 h7 h41 h100,
    BaerRegularDF.of_P_4⟩

/-- **`T_100883`** (DaRT row `0:38 ∧ 0:14 ∧ 0:7 ∧ 0:41 ∧ 3:100 ⟺ 0:4`): a directly irreducible,
von Neumann regular, Baer, Dedekind-finite ring with nonzero right socle is simple Artinian, and
conversely. -/
@[dart_ring_theorem]
theorem T_100883 : P_38 R ∧ P_14 R ∧ P_7 R ∧ P_41 R ∧ P_100.right R ↔ P_4 R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_38, SymmetricRingProperty.symmetric_iff' R P_14,
    SymmetricRingProperty.symmetric_iff' R P_7, SymmetricRingProperty.symmetric_iff' R P_41,
    SymmetricRingProperty.symmetric_iff' R P_4]
  exact T_100883_left (R := Rᵐᵒᵖ)

end DartLean
