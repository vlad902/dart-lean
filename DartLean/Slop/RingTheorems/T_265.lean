module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_19.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingTheorems.T_184
public import DartLean.Slop.RingTheorems.T_564

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000265` (no citation recorded upstream): *"ring is commutative AND ring is local AND
ring is quasi-Frobenius `===>` ring is simple socle on the left and right."*

Raw DART: `hyps = ring_deduced("has",0,1) AND ring_deduced("has",0,23) AND ring_deduced("has",0,19)`,
`concs = ring_deduced("has",1,98)`, all hypothesis side codes `0` (`P_1`, `P_23`, `P_19` are all
`SymmetricRingProperty`s), conclusion side code `1` (two-sided), so the goal is
`P_98.left R ∧ P_98.right R`.

**Chain**, composing already-proved theorems:

1. `isArtinianRing_of_P_19` (`DartLean/Slop/RingProperties/P_19/Def.lean`, the Faith/Hopkins–Levitzki
   fact used throughout the QF-ring theory in this repo) turns the quasi-Frobenius hypothesis
   `P_19 R` into `IsArtinianRing R`, i.e. `P_63.left R`.
2. Commutativity (`P_1 R = IsMulCommutative R`) transports that to the right via
   `RingProperty.right_of_isMulCommutative`, giving `P_63.right R` — so `R` is Artinian on both
   sides.
3. `T_184` (`LOG_000184`, commutative QF ⟹ Frobenius) turns `P_1 R ∧ P_19 R` into `P_18 R`.
4. `T_564` (`LOG_000564`, over a local two-sided-Artinian ring: simple socle on both sides `↔`
   Frobenius) is an iff whose `mpr` direction consumes exactly `P_23 R`, the two-sided Artinian
   fact from steps 1–2, and the Frobenius fact from step 3, and returns (among other things) the
   two-sided simple-socle conclusion. -/
@[dart_ring_theorem]
theorem T_265 : P_1 R ∧ P_23 R ∧ P_19 R → P_98.left R ∧ P_98.right R := by
  rintro ⟨hcomm, hloc, hqf⟩
  have hart : P_63.left R := isArtinianRing_of_P_19 hqf
  have hartop : P_63.right R := RingProperty.right_of_isMulCommutative hcomm hart
  have hfrob : P_18 R := T_184 ⟨hcomm, hqf⟩
  exact (T_564.mpr ⟨hloc, ⟨hart, hartop⟩, hfrob⟩).2.2

end DartLean
