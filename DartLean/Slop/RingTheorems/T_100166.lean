module

public import DartLean.Slop.PI.PISemiprimeNoetherian
public import DartLean.RingProperties.P_64.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100166` — semiprime PI ring: right Noetherian iff left Noetherian

**Citation** (`T_100166/CITE.yaml`): J. C. McConnell and J. C. Robson, *Noncommutative Noetherian
Rings*, AMS Graduate Studies in Mathematics 30 (2001), Theorem 13.6.15, p. 501: for a semiprime
PI ring, ACC on two-sided ideals, right Noetherian and left Noetherian are equivalent.

**Proof** (`PISemiprimeNoetherian.isNoetherianRing_of_right`): finitely many primes with zero
intersection (Noetherian induction on two-sided ideals), and for each prime factor Formanek's
central coordinates `c · s = ∑ᵢ φᵢ(s) vᵢ` (`PIRowen.exists_central_coords`, from Razmyslov's
central polynomial `PIRowen`/`P51.razPoly` and the Cramer identity), which transport ACC from right
to left ideals.

**Generalization.**  None in the statement: it is exactly the entry. (The proof only uses ACC on
two-sided ideals for the prime decomposition, but still uses right Noetherianity in the prime case.)
Semiprime cannot be dropped (M–R 1.1.9: `[[ℤ, ℚ], [0, ℚ]]` is PI, right but not left Noetherian). -/

variable {R : Type u} [Ring R]

/-- A semiprime (`PROP_000011`) PI (`PROP_000051`) ring is right Noetherian iff it is left
Noetherian (`PROP_000064` right ⟺ left). -/
theorem T_100166_iff :
    P_11 R ∧ P_51 R ∧ P_64.right R ↔ P_11 R ∧ P_51 R ∧ P_64.left R :=
  and_congr_right_iff.mpr fun h11 => and_congr_right_iff.mpr fun h51 => by
  constructor
  · intro h
    have : IsNoetherianRing Rᵐᵒᵖ := h
    exact PISemiprimeNoetherian.isNoetherianRing_of_right h11 h51
  · intro h
    have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := (RingProperty.left_iff_right_op (P := P_64) R).mp h
    exact PISemiprimeNoetherian.isNoetherianRing_of_right (P_11.symmetric h11)
      (P_51.symmetric h51)

/-- **T_100166**: a semiprime (`PROP_000011`) PI (`PROP_000051`) right Noetherian ring is left
Noetherian (`PROP_000064`); the converse is its mirror, see `T_100166_iff`. -/
@[dart_ring_theorem]
theorem T_100166 : P_11 R ∧ P_51 R ∧ P_64.right R → P_64.left R := fun h =>
  (T_100166_iff.mp h).2.2

end DartLean
