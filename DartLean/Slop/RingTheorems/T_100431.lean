module

public import DartLean.Slop.RingTheorems.T_100432
public import DartLean.Slop.RingTheorems.T_116

@[expose] public section

universe u

namespace DartLean

/-! # `T_100431` — semiprime PI + finite uniform dimension (either side) ⟹ Goldie and Ore

**Citation** (`T_100431/CITE.yaml`): L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure
and Applied Mathematics 84, Academic Press, New York, 1980, Theorem 1.7.34 (iii) ⟹ (ii) (via
Propositions 1.7.31 and 1.7.33).

**Proof used here.**  Not the entry's route (FUD ⟹ ACC on annihilator ideals by a direct-sum
argument): a semiprime PI ring is left nonsingular (`T_100188`), so finite left uniform dimension
already makes it left Goldie (`T_100046`), hence ACC on left annihilators (`T_116`), and
`T_100432` gives both sides.  The right-hand hypothesis is the mirror.

**Statement vs. entry.**  Same as the entry.
-/

variable {R : Type u} [Ring R]

/-- **T_100431** (Rowen 1980, Thm 1.7.34): a semiprime PI ring with finite left or right uniform
dimension is Goldie and Ore on both sides. -/
@[dart_ring_theorem]
theorem T_100431 :
    P_51 R ∧ P_11 R ∧ (P_85.left R ∨ P_85.right R) → (P_86.left R ∧ P_86.right R) ∧ (P_94.left R ∧ P_94.right R) :=
  fun ⟨h51, h11, h85⟩ => by
  refine T_100432 ⟨h51, h11, (h85.imp (fun h => ?_) fun h => ?_)⟩
  · exact (T_116_mirror.mp (T_100046_mirror ⟨h, T_100188 ⟨h11, h51⟩⟩)).1
  · exact (T_116.mp (T_100046 ⟨h, T_100188_right h11 h51⟩)).1

end DartLean
