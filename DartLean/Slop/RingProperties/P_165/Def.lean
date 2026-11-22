module

public import DartLean.Slop.RingProperties.P_164.Def
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

universe u

namespace DartLean

/-- "Almost maximal valuation ring", as a predicate on a commutative ring: the ideal lattice is
linearly ordered (uniserial, i.e. `P_76`), and for every nonzero ideal `I` the quotient `R ⧸ I`
is a maximal valuation ring.

For the quotient clause only the congruence-solvability half of `P_164` is required: the two
remaining clauses of "`R ⧸ I` is a maximal valuation ring" are automatic — `R ⧸ I` is
commutative because `R` is, and its ideal lattice is order-isomorphic to the interval
`[I, ⊤]` of `R`'s, hence linearly ordered because `R`'s is. So this is equivalent to the
literal reading of DART's definition, while avoiding threading a `SymmetricRingProperty`
through a quotient. -/
def IsAlmostMaximalValuation (R : Type u) [CommRing R] : Prop :=
  P_76.left R ∧ ∀ I : Ideal R, I ≠ ⊥ → CongruenceSolvable (R ⧸ I)

/-- `IsAlmostMaximalValuation` transfers along a ring isomorphism of commutative rings (`R` and `S`
need not share a universe): the uniserial half via `P_76.transfer`, the quotient half via
`Ideal.quotientEquiv` together with `CongruenceSolvable.of_ringEquiv'`. -/
theorem IsAlmostMaximalValuation.of_ringEquiv' {R S : Type*} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (h : IsAlmostMaximalValuation R) : IsAlmostMaximalValuation S := by
  refine ⟨P_76.transfer φ h.1, fun I hI ↦ ?_⟩
  have hmap : I = (I.comap (φ : R →+* S)).map (φ : R →+* S) :=
    (Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective I).symm
  have hne : I.comap (φ : R →+* S) ≠ ⊥ := fun h0 ↦ hI (by rw [hmap, h0, Ideal.map_bot])
  exact CongruenceSolvable.of_ringEquiv'
    (Ideal.quotientEquiv (I.comap (φ : R →+* S)) I φ hmap) (h.2 _ hne)

/-- DART `PROP_000165`, "almost maximal valuation ring".

DART's definition: "`R` is a commutative uniserial ring such that for every nonzero ideal `I`,
the quotient `R/I` is a maximal valuation ring." See `IsAlmostMaximalValuation` above.

DART records `commutative_only = true` and `symmetric = true`. -/
@[dart_property]
def P_165 : SymmetricRingProperty := .ofCommRingProperty
  IsAlmostMaximalValuation
  (fun φ hamv ↦ hamv.of_ringEquiv' φ)

section

universe v w

/-- `P_165` is invariant under `ULift`. -/
theorem P_165.ulift_iff : RingPropertyULifts.{v, w} P_165 P_165 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, IsAlmostMaximalValuation.of_ringEquiv' ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, IsAlmostMaximalValuation.of_ringEquiv' ULift.ringEquiv.symm hp⟩

end

end DartLean
