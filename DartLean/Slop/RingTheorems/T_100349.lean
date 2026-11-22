module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Socle.NoetherianHereditaryVRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100349` — two-sided Noetherian hereditary rings: right V ⟺ left V

**Citation** (`T_100349/CITE.yaml`): A. K. Boyle and K. R. Goodearl, *Rings over which certain
modules are injective*, Pacific J. Math. **58** (1975), no. 1, 43–53, Theorem 5 ((a) ⟺ (b)) with
Theorem 3.  Theorem 5 assumes a left and right Noetherian ring with `(Q/R)_R` and `_R(Q/R)`
injective; for a one-sided V-ring this follows from two-sided hereditary (Theorem 3, the easy
half), which is the form recorded here.

**Statement vs. entry.** Same as the entry.  The proof (`DartLean/Slop/Socle/NoetherianHereditaryVRing.lean`)
does not go through Boyle–Goodearl's `Ext¹`-duality or Faith's structure theorem: it uses an
elementwise anti-isomorphism between the left ideals containing `R a` and the right ideals
containing `a R` (`a` regular), which only needs two-sided hereditary and the Goldie quotient ring.
-/

variable {R : Type u} [Ring R]

/-- **T_100349** (Boyle–Goodearl 1975, Thm 5 with Thm 3): for a left and right Noetherian, left and
right hereditary ring, right V-ring ⟺ left V-ring. -/
@[dart_ring_theorem]
theorem T_100349 :
    P_64.left R ∧ P_64.right R ∧ P_70.left R ∧ P_70.right R ∧ P_75.right R ↔ P_64.left R ∧ P_64.right R ∧ P_70.left R ∧ P_70.right R ∧ P_75.left R :=
  and_congr_right_iff.mpr fun hnl => and_congr_right_iff.mpr fun hnr => and_congr_right_iff.mpr fun hhl => and_congr_right_iff.mpr fun hhr => have : IsNoetherianRing R := hnl
  have : IsNoetherianRing Rᵐᵒᵖ := hnr
  NoetherianHereditaryVRing.P_75_right_iff_left hhl hhr

end DartLean
