module

public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.NotJ2Constructions
public import DartLean.Slop.Excellence.UniversallyJapanese
public import DartLean.Slop.Valuation.FGCSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100729` — commutative ∧ top regular ∧ J-2 ⟹ semilocal

**Proof.**  Let `R` be commutative and J-2 with `Q = R ⧸ J(R)` von Neumann regular.

1. `Q` is a finite-type `R`-algebra, so it is J-2 (`IsJ2.of_finiteType`, Stacks 07QU).
2. A von Neumann regular commutative ring is zero-dimensional: if `x ∉ P` for a prime `P`, then
   `x (1 - y x) = 0 ∈ P` gives `1 - y x ∈ P`, so `x` is a unit modulo `P`.
3. A zero-dimensional J-2 ring has finite spectrum (`NotJ2.finite_setOf_isMaximal_of_isJ2`, the
   BOOL lemma: an infinite zero-dimensional ring has a finite-type algebra whose singular locus is
   not closed).
4. Every maximal ideal of `R` contains `J(R)`, so it is the preimage of a maximal ideal of `Q`;
   hence `R` has finitely many maximal ideals, i.e. it is semilocal.

**Citation.**  None: a genuine search (Matsumura, Stacks' J-2 sections, DaRT's publications)
found no source stating that a J-2 ring with von Neumann regular top is semilocal; the proof is
this project's.

**Not an iff**, hence `variety: 0`: a semilocal ring is top regular, but need not be J-2
(DaRT's `RING_000131`, Akizuki's local domain, is not even J-0).  Top regularity cannot be
dropped: `ℤ` is J-2 but not semilocal. -/

namespace TopRegularJ2

variable {Q : Type u} [CommRing Q]

/-- A von Neumann regular commutative ring is zero-dimensional. -/
theorem krullDimLE_zero_of_vnr (hreg : ∀ x : Q, ∃ y : Q, x = x * y * x) : Ring.KrullDimLE 0 Q := by
  refine Ring.KrullDimLE.mk₀ fun P hP => ?_
  refine Ideal.isMaximal_iff.mpr ⟨(Ideal.ne_top_iff_one P).mp hP.ne_top, fun J x hPJ hxP hxJ => ?_⟩
  obtain ⟨y, hy⟩ := hreg x
  have h0 : x * (1 - y * x) ∈ P := by
    have : x * (1 - y * x) = 0 := by linear_combination hy
    rw [this]; exact P.zero_mem
  have h1 : 1 - y * x ∈ J := hPJ ((hP.mem_or_mem h0).resolve_left hxP)
  have := J.add_mem h1 (J.mul_mem_left y hxJ)
  simpa using this

/-- **Core of T_100729.**  A commutative J-2 ring whose quotient by the Jacobson radical is von
Neumann regular has finitely many maximal ideals. -/
theorem finite_setOf_isMaximal {R : Type u} [CommRing R] (hJ2 : IsJ2 R)
    (hreg : ∀ x : R ⧸ Ring.jacobson R, ∃ y : R ⧸ Ring.jacobson R, x = x * y * x) :
    {I : Ideal R | I.IsMaximal}.Finite := by
  have hft : Algebra.FiniteType R (R ⧸ Ring.jacobson R) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R (Ring.jacobson R))
      Ideal.Quotient.mk_surjective
  have hJ2Q : IsJ2 (R ⧸ Ring.jacobson R) := hJ2.of_finiteType hft
  have := krullDimLE_zero_of_vnr hreg
  have hfin := NotJ2.finite_setOf_isMaximal_of_isJ2 hJ2Q
  refine (hfin.image (Ideal.comap (Ideal.Quotient.mk (Ring.jacobson R)))).subset ?_
  intro M hM
  have hM : M.IsMaximal := hM
  have hJM : Ring.jacobson R ≤ M := by
    rw [Ring.jacobson_eq_sInf_isMaximal]; exact sInf_le hM
  have hcm := Ideal.comap_map_mk (I := Ring.jacobson R) (J := M) hJM
  refine ⟨M.map (Ideal.Quotient.mk (Ring.jacobson R)), ?_, hcm⟩
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective _
    (Ideal.Quotient.mk_surjective (I := Ring.jacobson R)) hM with h | h
  · have := hcm
    rw [h, Ideal.comap_top] at this
    exact absurd this.symm hM.ne_top
  · exact h

end TopRegularJ2

variable {R : Type u} [Ring R]

/-- **T_100729** (`T_100729/LOG.yaml`): *commutative ∧ top regular ∧ J-2 ⟹ semilocal.* -/
@[dart_ring_theorem]
theorem T_100729 : P_1 R ∧ P_31 R ∧ P_134 R → P_24 R := by
  rintro ⟨h1, h31, h134⟩
  obtain ⟨_, hJ2⟩ := h134
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact DartLean.P_24_of_finite_maximal (TopRegularJ2.finite_setOf_isMaximal hJ2 h31)

end DartLean
