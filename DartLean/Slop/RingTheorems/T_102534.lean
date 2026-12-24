module

public import DartLean.Slop.RingTheorems.T_100624
public import DartLean.Slop.Socle.MarkovMaxPI
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Radicals.JacobsonIdempotent

@[expose] public section

universe u

namespace DartLean

/-! # `T_102534` — countable top simple left max rings are orthogonally finite

**Statement.** *"ring is countable AND ring is top simple AND ring is max ring on the left
===> ring is orthogonally finite"* (`T_102534/LOG.yaml`).  No published source is known; the
argument combines `T_100624` with radical lifting of orthogonal
idempotents.

**Proof.**  Let `S = R / J(R)`.  It is countable (a quotient of the countable ring `R`), simple
(`P_29`) and left max (max rings pass to surjective quotients).  By `T_100624_left`, `S` has
finite left uniform dimension (`P_85.left`), so `S` admits no `ℕ`-indexed family of nonzero
orthogonal idempotents (their generated left ideals form an infinite independent family).  An
infinite orthogonal family of nonzero idempotents in `R` maps to one in `S`: idempotents cannot
lie in `J(R)`, so each image remains nonzero, and orthogonality is preserved.
-/

namespace CountableTopSimpleOrthFinite

variable {R : Type u} [Ring R]

theorem main (h149 : P_149 R) (h29 : P_29 R) (h148 : P_148.left R) : P_39 R := by
  set S := R ⧸ Ring.jacobson R with hS
  have hcS : P_149 S :=
    @Function.Surjective.countable R S h149
      (Ideal.Quotient.mk (Ring.jacobson R)) Ideal.Quotient.mk_surjective
  have h3S : P_3 S := h29
  have h148S : P_148.left S :=
    MarkovMaxPI.P_148_left_of_surjective (Ideal.Quotient.mk (Ring.jacobson R))
      Ideal.Quotient.mk_surjective h148
  have h85S : P_85.left S := T_100624_left ⟨hcS, h3S, h148S⟩
  rintro ⟨e, he, hne⟩
  let q : R →+* S := Ideal.Quotient.mk (Ring.jacobson R)
  have hebar : OrthogonalIdempotents (fun n => q (e n)) :=
    ⟨fun n => (he.idem n).map q, fun i j hij => by
      change q (e i) * q (e j) = 0
      rw [← map_mul, he.ortho hij, map_zero]⟩
  have hnebar : ∀ n, q (e n) ≠ 0 := by
    intro n h0
    have hmem : e n ∈ Ring.jacobson R := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact hne n (eq_zero_of_isIdempotentElem_of_mem_jacobson (he.idem n) hmem)
  apply h85S
  refine ⟨fun n => Submodule.span S {q (e n)}, ?_, ?_⟩
  · intro n
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hnebar n
  · exact MaxRingIND.iSupIndep_span_of_orthogonalIdempotents hebar

end CountableTopSimpleOrthFinite

variable {R : Type u} [Ring R]

/-- **T_102534** (side codes `0:149 ∧ 0:29 ∧ 2:148 ⟹ 0:39`): *countable ∧ top simple ∧ left
max ⟹ orthogonally finite*. -/
@[dart_ring_theorem]
theorem T_102534 : P_149 R ∧ P_29 R ∧ P_148.left R → P_39 R :=
  fun ⟨h149, h29, h148⟩ => CountableTopSimpleOrthFinite.main h149 h29 h148

/-- Mirror of **T_102534** (side codes `0:149 ∧ 0:29 ∧ 3:148 ⟹ 0:39`). -/
theorem T_102534_right : P_149 R ∧ P_29 R ∧ P_148.right R → P_39 R :=
  fun ⟨h149, h29, h148⟩ =>
    (P_39.symmetric_iff R).mpr <|
      CountableTopSimpleOrthFinite.main (R := Rᵐᵒᵖ) (P_149.symmetric h149)
        (P_29.symmetric h29) h148

end DartLean
