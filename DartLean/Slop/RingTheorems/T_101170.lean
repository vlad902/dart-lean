module

public import DartLean.Slop.CSContinuous.PInjUniformCSHelpers
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101170` — right serial ∧ right Artinian ∧ left P-injective ⟹ right CS

**Literature.**  None found for the statement (Puninski–Wisbauer–Yousif 1995 treat two-sided
serial P-injective rings; see also Nicholson–Yousif, *Quasi-Frobenius Rings*).  This is the
project's own proof.

**Proof** (left-module form `PInjCS.isCSRing_of_serial`, for `A = Rᵐᵒᵖ`: `A` left Artinian, left
serial, right P-injective, i.e. `r(a) ⊆ r(b) ⟹ b ∈ A a`).
1. The serial decomposition gives complete orthogonal idempotents `εᵢ` with `A εᵢ` uniserial; the
   nonzero ones are local.  `A` is semiprimary, so semiperfect with essential right socle, hence
   right Kasch (T_100144): every local `e` has `0 ≠ s ∈ l(J) e`.
2. For `0 ≠ x ∈ A e`, `r(x) ⊆ r(s)` (an `e z ∉ J` with `x z = 0` would give
   `e ∈ e z A` and `x = 0`), so `s ∈ A x`.  Hence every element of the left socle has
   `x e ∈ A s`, so `J x = 0` forces `x J = 0`.
3. `c = c e`, `d e = 0`, `l(c) ⊆ l(d)` and `d A` simple give `d ∈ c A`: otherwise
   `r(c + d) ⊆ r(d)`, so `d = t (c + d)`, `t c = d e = 0`, `t d = 0`, `d = 0`.
4. For `c ∈ A εᵢ`, `d ∈ A (1 - εᵢ)` with `l(c) ⊆ l(d)`, `d ∈ c A`: induct on `k` with
   `J^k c = 0`; `J c = A z c` (uniserial, finitely generated), the induction hypothesis gives
   `z d = z c y₁`, and `d - c y₁` is killed by `J`; split it along the rows and use 2 and 3.
   So every map `X → A (1 - εᵢ)` from a submodule `X ≤ A εᵢ` extends to `A εᵢ`.
5. *Assembly* (`PInjCS.isCSRing_of_extends`, in place of Dung–Huynh–Smith–Wisbauer, *Extending
   Modules*, Prop. 7.10).  The extension property spreads to sums of rows.  For `N ≤ ⊕_{i ∈ T} A εᵢ`:
   if `N ∩ A εᵢ = 0` for some `i`, the graph of `N → A εᵢ` is `N = N e_{T'} (1 + y)` with
   `y ∈ e_{T'} A εᵢ`, `y² = 0`, and induction on `T' = T ∖ {i}` applies to `N (1 - y)`; otherwise
   `N` meets every uniform row and is essential in `⊕_{i ∈ T} A εᵢ`.

Right
quasi-continuous in place of right CS is already derivable from this row and the rule base; dropping
right Artinian clashes with the ring table. -/

open PInjCS

variable {R : Type u} [Ring R]

/-- **T_101170** (DaRT side codes `3, 3, 2 ⟹ 3`): a right serial, right Artinian, left principally
injective ring is right CS. -/
@[dart_ring_theorem]
theorem T_101170 : P_77.right R ∧ P_63.right R ∧ P_95.left R → P_110.right R :=
  fun ⟨h77, h63, h95⟩ =>
    have : IsArtinianRing Rᵐᵒᵖ := h63
    fun I _ => isCSRing_of_serial (A := Rᵐᵒᵖ) h77 (RingProperty.right_op_of_left R h95) I

/-- Mirror of T_101170 (DaRT side codes `2, 2, 3 ⟹ 2`): a left serial, left Artinian, right
principally injective ring is left CS. -/
theorem T_101170_left : P_77.left R ∧ P_63.left R ∧ P_95.right R → P_110.left R :=
  fun ⟨h77, h63, h95⟩ =>
    have : IsArtinianRing R := h63
    fun I _ => isCSRing_of_serial h77 h95 I

end DartLean
