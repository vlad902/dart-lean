module

public import DartLean.Slop.PI.PIPrimeUniformDimension
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_100046
public import DartLean.Slop.RingTheorems.T_100188

@[expose] public section

universe u

namespace DartLean

/-! # `T_100138` — a prime PI ring is left and right Goldie

**Citation** (`T_100138/CITE.yaml`): C. Faith, *Rings and Things and a Fine Array of Twentieth
Century Associative Algebra*, AMS Math. Surveys and Monographs 65 (1999), Corollary 15.7A, p. 224
(Posner–Rowen), deduced there from Posner's theorem (central localization, central polynomials).

**Proof used here** (no central polynomials, no Posner localization): Posner's original route of
verifying the Goldie conditions directly, as in L. H. Rowen, *Ring Theory*, Vol. II, Academic
Press (1988), §6.1, Exercises 17 and 17′.
* finite left uniform dimension, in fact `udim ≤ d - 1` for an identity of degree `d`:
  `P51.P_85_left_of_P_9_of_P_51` (`DartLean/Slop/PI/PIPrimeUniformDimension.lean`);
* left nonsingular: `T_100188` (semiprime PI ⟹ nonsingular);
* finite uniform dimension + nonsingular ⟹ ACC on left annihilators: `T_100046_mirror`.
The right-hand half is the same argument in `Rᵐᵒᵖ`, which is again prime and PI.

**Statement vs. entry.**  Same as the entry.  `prime` cannot be weakened to `semiprime` (an
infinite product of fields is commutative, semiprime and not Goldie).  The helper file also
records the quantitative bound `udim R ≤ d - 1` (`P51.false_of_iSupIndep`), which DaRT cannot
express.
-/

variable {R : Type u} [Ring R]

/-- Left half of **T_100138**: a prime PI ring is left Goldie. -/
theorem T_100138_left (hp : P_9 R) (hpi : P_51 R) : P_86.left R :=
  T_100046_mirror ⟨P51.P_85_left_of_P_9_of_P_51 hp hpi, T_100188 ⟨(T_29 hp), hpi⟩⟩

/-- **T_100138** (Faith, *Rings and Things*, Cor. 15.7A, Posner–Rowen): a prime ring satisfying a
polynomial identity is left and right Goldie. -/
@[dart_ring_theorem]
theorem T_100138 :
    P_9 R ∧ P_51 R → P_86.left R ∧ P_86.right R :=
  fun ⟨hp, hpi⟩ => ⟨T_100138_left hp hpi, T_100138_left (R := Rᵐᵒᵖ) (P_9.symmetric hp) (P_51.symmetric hpi)⟩

end DartLean
