module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Socle.VRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100159` — a V domain is simple

**Citation** (`T_100159/CITE.yaml`): J. Cozzens and C. Faith, *Simple Noetherian Rings*,
Cambridge Tracts in Mathematics 69 (1975), Proposition 5.18, p. 90: a right V-ring that is a
domain is simple.

**Generalization.**  T_100159 is the right-handed row (`symmetric: false`).  The argument is
side-symmetric, so `T_100159` takes a V ring on the left *or* right, and `LOG.yaml` is recorded
with `symmetric: true` (the entry itself notes the mirror holds).

Proof (left-handed core): over a left V ring every two-sided ideal is idempotent
(Michler–Villamayor), so a two-sided ideal containing a left-regular element contains `1`
(`one_mem_of_leftRegular_of_vRing`).  In a domain every nonzero element is left-regular. -/

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_100159`: a domain that is a left V ring is simple. -/
theorem P_3_of_P_8_of_P_75_left (hd : P_8 R) (hV : P_75.left R) : P_3 R := by
  have : IsDomain R := hd
  change IsSimpleRing R
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : ∀ c ∈ I, c = 0
  · exact Or.inl (eq_bot_iff.mpr fun c hc => (TwoSidedIdeal.mem_bot R).mpr (hI c hc))
  · right
    push Not at hI
    obtain ⟨c, hc, hc0⟩ := hI
    have h1 : (1 : R) ∈ I.asIdeal :=
      one_mem_of_leftRegular_of_vRing hV
        (fun x hx r => TwoSidedIdeal.mem_asIdeal.mpr
          (I.mul_mem_right _ _ (TwoSidedIdeal.mem_asIdeal.mp hx)))
        (TwoSidedIdeal.mem_asIdeal.mpr hc) (fun x hx => (mul_eq_zero.mp hx).resolve_right hc0)
    exact (TwoSidedIdeal.one_mem_iff I).mp (TwoSidedIdeal.mem_asIdeal.mp h1)

/-- **`T_100159`** (T_100159, generalized to either side): a domain that is a V ring on the left or
on the right is simple. -/
@[dart_ring_theorem]
theorem T_100159 :
    P_8 R ∧ (P_75.left R ∨ P_75.right R) → P_3 R :=
  fun ⟨hd, hV⟩ => by
  rcases hV with hV | hV
  · exact P_3_of_P_8_of_P_75_left hd hV
  · exact (P_3.symmetric_iff R).mpr
      (P_3_of_P_8_of_P_75_left (R := Rᵐᵒᵖ) ((P_8.symmetric_iff R).mp hd) hV)

/-- The literal T_100159 row: a domain that is a right V ring is simple. -/
theorem T_100159_right (hd : P_8 R) (hV : P_75.right R) : P_3 R :=
  T_100159 ⟨hd, (Or.inr hV)⟩

end DartLean
