module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.RingProperties.P_162.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100427` — a commutative Ikeda–Nakayama ring is simple-injective

**Citation.**  None (no published source identified; `citation: []`).

**Proof** (`SimpleInjectiveRules.P_107_left_of_comm_of_P_106`).  For `f : T → R` with simple
image `K` and `s = f t₀ ≠ 0`, the Ikeda–Nakayama identity `ann(A ∩ B) = ann A + ann B` applied to
`(K, R t₀)` forces `s ∈ R t₀`, `s = d t₀`; applied to `(ker f, R t₀)` it splits `d = b + c` with
`b` killing `ker f` and `t₀ c = 0`, and then `f = (· * b)`.  The other side follows since a
commutative ring is anti-automorphic.

**Statement vs. entry.**  Same as the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100427**: commutative ∧ Ikeda–Nakayama ⟹ simple-injective on both sides. -/
@[dart_ring_theorem]
theorem T_100427 :
    P_1 R ∧ P_106.right R → P_107.left R ∧ P_107.right R :=
  fun ⟨hc, hIN⟩ => by
  have hr : P_107.right R :=
    SimpleInjectiveRules.P_107_left_of_comm_of_P_106 (R := Rᵐᵒᵖ) (P_1.symmetric hc) hIN
  exact ⟨(RingProperty.left_iff_right_of_antiAutomorphic (P_162_of_isMulCommutative R hc)).mpr hr,
    hr⟩

end DartLean
