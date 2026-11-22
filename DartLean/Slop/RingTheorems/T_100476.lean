module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Annihilators.FiniteLocalRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100476` — a finite reduced ring is commutative

**Citation** (`T_100476/CITE.yaml`): Steve Szabo, *Some minimal rings related to 2-primal rings*,
Communications in Algebra 47 (2019), Lemma 2.4 (a finite reduced ring is commutative).

The statement is the entry's.  Proof (`FiniteLocalRing.comm_of_isReduced`): strong induction on
`|R|`.  Idempotents of a reduced ring are central.  If the only idempotents are `0, 1`, the finite
ring is local, its non-units are nilpotent hence `0`, so it is a finite division ring, a field by
little Wedderburn.  Otherwise a central idempotent `e ≠ 0, 1` splits `R` into the smaller reduced
corners `eRe`, `(1-e)R(1-e)`, which are commutative by induction, hence so is `R`. -/

variable {R : Type u} [Ring R]

/-- **T_100476**: a finite (`PROP_000043`) reduced (`PROP_000010`) ring is commutative
(`PROP_000001`). -/
@[dart_ring_theorem]
theorem T_100476 : P_43 R ∧ P_10 R → P_1 R := by
  rintro ⟨hfin, hred⟩
  have : Finite R := hfin
  have : IsReduced R := hred
  exact ⟨⟨FiniteLocalRing.comm_of_isReduced⟩⟩

end DartLean
