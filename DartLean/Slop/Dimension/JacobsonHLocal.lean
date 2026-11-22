module

public import DartLean.Slop.RingProperties.P_166.Def
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

/-! # Jacobson h-local domains have dimension `≤ 1`

**Lemma JH1.**  Let `R` be a commutative Jacobson ring in which every nonzero prime ideal lies in a
unique maximal ideal (the second clause of `IsHLocal`).  Then every nonzero prime is maximal: if
`P ≠ 0` is prime and `M` is the unique maximal ideal containing it, the Jacobson property gives
`P = ⋂ {maximal ideals ⊇ P} = M`.  So a Jacobson h-local domain has Krull dimension `≤ 1`.
-/

universe u

namespace DartLean

namespace JacobsonHLocal

variable {R : Type u} [CommRing R] [IsJacobsonRing R]

/-- **JH1.** In a Jacobson ring, a nonzero prime contained in a unique maximal ideal is maximal. -/
theorem isMaximal_of_isPrime (hhl : IsHLocal R) {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    P.IsMaximal := by
  obtain ⟨M, ⟨hM, hPM⟩, huniq⟩ := hhl.2 P hP hP0
  have hjac : P.jacobson = P := IsJacobsonRing.out ‹_› hP.isRadical
  have hset : {J : Ideal R | P ≤ J ∧ J.IsMaximal} = {M} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => huniq J ⟨h2, h1⟩, fun h => h ▸ ⟨hPM, hM⟩⟩
  have : P = M := by
    rw [← hjac, Ideal.jacobson, hset, sInf_singleton]
  exact this ▸ hM

/-- **JH1, dimension form.** A Jacobson h-local domain has dimension `≤ 1`. -/
theorem dimensionLEOne [IsDomain R] (hhl : IsHLocal R) : Ring.DimensionLEOne R :=
  ⟨fun {_} hP0 hP => isMaximal_of_isPrime hhl hP hP0⟩

/-- **JH1, Krull-dimension form.** -/
theorem krullDimLE_one [IsDomain R] (hhl : IsHLocal R) : Ring.KrullDimLE 1 R := by
  have := dimensionLEOne hhl
  infer_instance

/-- **JH1, `ringKrullDim` form.** -/
theorem ringKrullDim_le_one [IsDomain R] (hhl : IsHLocal R) : ringKrullDim R ≤ 1 := by
  have := krullDimLE_one hhl
  exact Ring.krullDimLE_iff.mp this

end JacobsonHLocal

end DartLean
