module

public import DartLean.Slop.Injectivity.InjectivityRules
public import DartLean.RingProperties.P_1.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100428` — a commutative Baer ring is Ikeda–Nakayama

**Citation:** none (no published source identified; own proof).  The statement is exactly the entry's (both sides are given).

Proof (`InjectivityRules.P_106_left_of_comm_baer`): with `ann B = R e`, `ann C = R f` and `a`
killing `B ∩ C ⊇ B C`, the element `h = a(1-e)(1-f)` sends `B` into `ann C = R f`, so
`h y = h f y = 0`; hence `h ∈ R e` and `h = h e = 0`, and `a = a e + a(1-e) f`.  This is shorter
than the entry's argument and does not pass through reducedness. -/

variable {R : Type u} [Ring R]

/-- **T_100428**: a commutative Baer ring is right Ikeda–Nakayama. -/
@[dart_ring_theorem]
theorem T_100428 :
    P_1 R ∧ P_7 R → P_106.right R :=
  fun ⟨hc0, hc1⟩ => (show P_1 R → P_7 R → P_106.right R from fun h1 h7 => by
  have hc : ∀ a b : R, a * b = b * a := fun a b => by
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
    exact mul_comm a b
  exact InjectivityRules.P_106_left_of_comm_baer (R := Rᵐᵒᵖ)
    (fun a b => MulOpposite.unop_injective (hc b.unop a.unop)) (P_7.symmetric h7)) hc0 hc1

/-- T_100428 on the left. -/
theorem T_100428_left : P_1 R → P_7 R → P_106.left R := fun h1 h7 => by
  have hc : ∀ a b : R, a * b = b * a := fun a b => by
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
    exact mul_comm a b
  exact InjectivityRules.P_106_left_of_comm_baer hc h7

end DartLean
