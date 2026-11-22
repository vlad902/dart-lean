module

public import DartLean.Slop.Valuation.FGCSemilocal
public import DartLean.Slop.RingProperties.P_31.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100597` — a top-regular FGC ring is semilocal

**Proof.**  `R ⧸ J(R)` is again FGC (a factor ring of an FGC ring is FGC,
`isFGCRing_of_surjective`) and it is von Neumann regular (top regular).  A von Neumann regular
FGC ring is semisimple (`P_168_iff_P_5_of_regular`: in Krull dimension `0` the maximal ideals are
the minimal primes, of which an FGC ring has only finitely many — W. Brandal, *Commutative Rings
whose Finitely Generated Modules Decompose*, LNM 723 (1979), Theorem 8.5 (Brandal–Wiegand)), so
`R ⧸ J(R)` is Artinian, i.e. `R` is semilocal.  No case analysis over Brandal's Main Theorem 9.1 is
needed.

Since semilocal ⟹ top regular holds for every ring (`R ⧸ J` semisimple), for FGC rings
top regular ⟺ semilocal; the converse half is already a DaRT consequence, so the row records the
implication only. -/

variable {R : Type u} [Ring R]

/-- **T_100597** (`0:1 ∧ 0:168 ∧ 0:31 ⟹ 0:24`): *commutative ∧ FGC ∧ top regular ⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_100597 : P_1 R ∧ P_168 R ∧ P_31 R → P_24 R := by
  rintro ⟨-, ⟨hcomm, hfgc⟩, h31⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  set A := R ⧸ Ring.jacobson R
  have hcommA : IsMulCommutative A :=
    (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)).isMulCommutative
  let _ : CommRing A := IsMulCommutative.instCommRing
  let _ : Algebra R A := (Ideal.Quotient.mk (Ring.jacobson R) : R →+* A).toAlgebra
  have hfgcA : IsFGCRing A := isFGCRing_of_surjective hfgc Ideal.Quotient.mk_surjective
  have h5 : P_5 A := (P_168_iff_P_5_of_regular (R := A) ⟨hcommA, h31⟩).mp ⟨hcommA, hfgcA⟩
  have : IsSemisimpleRing A := h5
  exact (inferInstance : IsArtinianRing A)

end DartLean
