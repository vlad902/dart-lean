module

public import DartLean.Slop.Injectivity.InjectivityHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100593` — left FI-injective ∧ right linearly compact ⟹ left self-injective

**Proof.**  Let `g : I → R` be left linear.  For a finitely generated left ideal `T ≤ I`, `g(T)` is
finitely generated, so FI-injectivity makes `g|_T` right multiplication by some `c_T`; the set of
such elements is the coset `c_T + r(T)` of the *right* ideal `r(T)`.  These cosets are finitely
solvable (a finite sum of finitely generated left ideals is finitely generated), so linear
compactness of `R_R` gives one `c` in all of them.  Each `x ∈ I` lies in the finitely generated
`Rx`, so `g = (· * c)` on `I`, and Baer's criterion gives `_R R` injective.  Lean:
`InjectivityHelpers.P_80_left_of_P_108_left_of_P_170_right`, via
`injective_of_forall_fg_extends_of_P_170_right`, which only needs maps from finitely generated left
ideals to extend (left F-injectivity, not a DaRT property).

The sides matter: the annihilator cosets are cosets of right ideals, so the linear compactness is
needed on the side opposite to the injectivity.

**Literature.**  A search (Nicholson–Yousif, *Quasi-Frobenius Rings*; Faith, *Rings and Things*;
Müller 1970 and Onodera 1972 on linear compactness and Morita duality; Wisbauer, *Foundations*
§47) found no statement of this implication.  The nearest route is Zimmermann's theorem
(`_R M_S` with `M_S` linearly compact ⟹ `_R M` pure-injective) with "FP-injective ∧
pure-injective ⟹ injective" (Faith, *Rings and Things* 6.B, 6.D'), but that needs left
FP-injectivity, which FI-injectivity does not give; so this is the project's own proof.
-/

variable {R : Type u} [Ring R]

/-- **T_100593** (`2:108 ∧ 3:170 ⟹ 2:80`): *left FI-injective ∧ right linearly compact ⟹ left
self-injective.* -/
@[dart_ring_theorem]
theorem T_100593 : P_108.left R ∧ P_170.right R → P_80.left R :=
  fun ⟨hfi, hlc⟩ => InjectivityHelpers.P_80_left_of_P_108_left_of_P_170_right hfi hlc

/-- Mirror of T_100593 (`3:108 ∧ 2:170 ⟹ 3:80`). -/
theorem T_100593_right : P_108.right R ∧ P_170.left R → P_80.right R :=
  fun ⟨hfi, hlc⟩ => T_100593 (R := Rᵐᵒᵖ) ⟨hfi, (RingProperty.left_iff_right_op R).mp hlc⟩

end DartLean
