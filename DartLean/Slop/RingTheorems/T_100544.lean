module

public import DartLean.Slop.RingProperties.P_17.Def
public import DartLean.Slop.RingProperties.P_30.Def
public import DartLean.Slop.RingTheorems.T_214

@[expose] public section

universe u

namespace DartLean

/-! # `T_100544` — a fully prime semilocal ring is top simple Artinian

**Proof.**  In a nontrivial ring the Jacobson radical `J` is a proper two-sided ideal, so full
primeness makes `R ⧸ J` a prime ring.  Semilocal means `R ⧸ J` is Artinian; being
semiprimitive it is semisimple, and a prime semisimple ring is simple
(`T_214Aux.isSimpleRing_of_prime`).  (Cf. Blair–Tsutsui, *Fully prime rings*, Comm. Algebra 22
(1994) 5389–5400: a semisimple ring with linearly ordered ideals is simple.) -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_100544 [Nontrivial R] :
    P_17 R ∧ P_24 R → P_30 R :=
  fun ⟨h17, h24⟩ => by
  have h24' : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
  refine ⟨?_, h24'⟩
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson R)
  set T : TwoSidedIdeal R := TwoSidedIdeal.jacobson ⊥ with hTdef
  have hT : T.asIdeal = Ring.jacobson R := by
    rw [hTdef, TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]
  have hTne : T ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ T.asIdeal := by rw [h]; exact TwoSidedIdeal.mem_top _
    rw [hT] at h1
    exact (Ring.jacobson_lt_top (R := R)).ne ((Ideal.eq_top_iff_one _).mpr h1)
  have hp : P_9 (R ⧸ T.asIdeal) := h17 T hTne
  replace hp : P_9 (R ⧸ Ring.jacobson R) := P_9.well_defined (Ideal.quotEquivOfEq hT) hp
  have : Nontrivial (R ⧸ Ring.jacobson R) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ring.jacobson_lt_top (R := R)).ne
  exact T_214Aux.isSimpleRing_of_prime hp

end DartLean
