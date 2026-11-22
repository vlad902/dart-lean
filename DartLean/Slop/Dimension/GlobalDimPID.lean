module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.ChainConditions.ArtinianDomain
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.LinearAlgebra.FreeModule.PID

@[expose] public section

universe u

namespace DartLean

/-!
# Noncommutative principal ideal domains: free ideals, hereditary, not semisimple

* `Submodule.free_of_isPrincipalIdealRing` / `projective_ideal_of_isPrincipalIdealRing'` —
  over a **left** principal ideal domain (no commutativity) every left ideal is free, hence
  projective.  The repo's
  `DartLean.projective_ideal_of_isPrincipalIdealRing` is stated for
  `[CommRing S] [IsDomain S]`.
* `not_isSemisimpleRing_of_isDomain_of_not_isUnit` — a domain with a nonzero non-unit is not
  semisimple, because a semisimple ring is Artinian and a one-sided Artinian domain is a division
  ring (`DartLean.Slop.ChainConditions.ArtinianDomain`).
* `not_isSemisimpleRing_of_isDomain_of_not_P_2`, `not_isSemisimpleRing_of_jacobson_ne_bot` — the
  two standard suppliers of `¬ P_5` (not semisimple).
-/

/-- **Every left ideal of a left principal ideal domain is projective**, i.e. a left PID is left
hereditary (`P_70.left`).  The primed name avoids clashing with
`DartLean.projective_ideal_of_isPrincipalIdealRing`, which is the
commutative statement. -/
theorem projective_ideal_of_isPrincipalIdealRing' {R : Type u} [Ring R] [IsDomain R]
    [IsPrincipalIdealRing R] (I : Ideal R) : Module.Projective R I :=
  have := Submodule.free_of_isPrincipalIdealRing I
  Module.Projective.of_free

/-- A left principal ideal domain is left hereditary: `P_65.left R → P_70.left R`. -/
theorem P_70_left_of_P_65_left {R : Type u} [Ring R] (h : P_65.left R) : P_70.left R := by
  obtain ⟨_, _⟩ := h
  exact fun I ↦ projective_ideal_of_isPrincipalIdealRing' I

/-- **A domain with a nonzero non-unit is not semisimple.**  A semisimple ring is (left) Artinian,
and a left Artinian domain is a division ring (`isUnit_of_isArtinianRing_of_isDomain`). -/
theorem not_isSemisimpleRing_of_isDomain_of_not_isUnit {R : Type u} [Ring R] [IsDomain R]
    {a : R} (ha : a ≠ 0) (hu : ¬ IsUnit a) : ¬ IsSemisimpleRing R := fun _ ↦
  not_isArtinianRing_of_isDomain ha hu inferInstance

/-- **A domain that is not a division ring is not semisimple.**  Restatement of
`not_isSemisimpleRing_of_isDomain_of_not_isUnit` in terms of `P_2`, which is how DART's rings
usually already record "not a division ring". -/
theorem not_isSemisimpleRing_of_isDomain_of_not_P_2 {R : Type u} [Ring R] [IsDomain R]
    (h : ¬ P_2 R) : ¬ IsSemisimpleRing R := fun _ ↦
  h ⟨inferInstance, fun _ ha ↦ isUnit_of_isArtinianRing_of_isDomain ha⟩

/-- **A ring with nonzero Jacobson radical is not semisimple** (`IsSemisimpleRing.jacobson_eq_bot`
contrapositive).  The standard supplier of `¬ P_5` for the local/triangular rings. -/
theorem not_isSemisimpleRing_of_jacobson_ne_bot {R : Type u} [Ring R]
    (h : Ring.jacobson R ≠ ⊥) : ¬ IsSemisimpleRing R := fun _ ↦
  h (IsSemisimpleRing.jacobson_eq_bot R)

end DartLean
