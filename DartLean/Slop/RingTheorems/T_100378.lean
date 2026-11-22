module

public import DartLean.Slop.Distributive.SerialOre

@[expose] public section

universe u

namespace DartLean

/-! # `T_100378` — a serial ring is an Ore ring on both sides

**Citation** (`T_100378/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Mathematics and its Applications 449, Kluwer (1998), Proposition 11.70(2) (pp. 296–297), credited
to O. E. Gregul and V. V. Kirichenko, *On semihereditary serial rings*, Ukr. Mat. Zh. 39 (1987),
no. 2, 156–161: a serial ring has a classical ring of quotients.

**Proof** (`SerialOre.lean`, elementwise in the Peirce decomposition `1 = ∑ eᵢ` with all `eᵢA`
and `Aeᵢ` uniserial).  Diagonal elements with "good" (cancellable) entries form a right Ore set
(11.67, 11.70(1)); every element is brought to monomial form by units on both sides (11.53(2),
by induction on the rows), so some power of `u r v` is diagonal (11.55(1)); for regular `r` this
power is a good diagonal element, which turns the Ore condition for `r` into the one for the
diagonal set.  The left condition is the right one in `Aᵐᵒᵖ`.

**Statement vs. entry.** Same as the entry. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_100378 :
    P_77.left R ∧ P_77.right R → P_94.left R ∧ P_94.right R :=
  fun ⟨h77l, h77r⟩ => SerialOre.P_94_left_right_of_serial h77l h77r

end DartLean
