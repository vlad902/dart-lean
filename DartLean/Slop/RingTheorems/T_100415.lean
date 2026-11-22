module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.Slop.RingProperties.P_175.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100415` — a ?-ring is uniform, Ikeda–Nakayama, and not P-injective

**Citation:** none (no published source identified; own proof).  The statement is exactly the entry's.

**What the proof actually uses** (stronger than the entry, not DaRT-expressible):
* uniform and IN need only *commutative arithmetical with a prime `P` below every prime and the
  ideals below `P` a chain* (`InjectivityRules.P_105_left_of_least_prime`,
  `P_106_left_of_least_prime`); `P ≠ 0`, `¬ local` and the h-local clause are not used;
* "not P-injective" needs only *commutative, `P ≠ 0` prime below every prime with a chain below
  it, not local* (`not_P_95_left_of_least_prime`); arithmeticity is not used.

The localization argument of the entry is replaced by an elementwise one: arithmeticity gives
`x P = P` for `x ∉ P` (as `P` is nil), and for `x ∈ P` the ideals `x B`, `x C ⊆ P` are
comparable, which forces `x B = 0` or `x C = 0` when `x (B ∩ C) = 0`. -/

variable {R : Type u} [Ring R]

/-- **T_100415**: a ?-ring is uniform and Ikeda–Nakayama on both sides and not principally
injective on either side. -/
@[dart_ring_theorem]
theorem T_100415 : P_175 R →
    (P_105.left R ∧ P_105.right R) ∧ (P_106.left R ∧ P_106.right R) ∧
      ¬ P_95.left R ∧ ¬ P_95.right R := by
  rintro ⟨hcomm, harith, ⟨P, hP0, hP, hmin, hch, -, -⟩, hnl⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have ha : ArithCriterion R := (P_159_iff_arithCriterion R).mp harith
  have h105 := InjectivityRules.P_105_left_of_least_prime ha hP hmin hch
  have h106 := InjectivityRules.P_106_left_of_least_prime ha hP hmin hch
  have h95 := InjectivityRules.not_P_95_left_of_least_prime hP hmin hch hP0 hnl
  refine ⟨⟨h105, P_105.well_defined (RingEquiv.toOpposite R) h105⟩,
    ⟨h106, P_106.well_defined (RingEquiv.toOpposite R) h106⟩, h95, fun h => h95 ?_⟩
  exact P_95.well_defined (RingEquiv.toOpposite R).symm h

end DartLean
