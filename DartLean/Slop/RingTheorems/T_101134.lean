module

public import DartLean.Slop.FPF.FPFExchangeBezoutHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101134` — semiprime ∧ exchange ∧ right FPF ⟹ right semihereditary

**Proof** (`DartLean/Slop/FPF/FPFExchangeBezoutHelpers.lean`, left-handed, `B` semiprime, exchange,
left FPF, `Q = Qˡ_max(B)`).  By `T_101133` every f.g. left ideal is `B t`.  The stalk
analysis of `T_101133` gives `A ≅ Mₘ(V)` with `V` a left chain domain, so every stalk image `A` is
left semihereditary (`MP_2_P_71`) and of finite left uniform dimension (`MP_2_P_85`); by Goldie's
theorem `A` is left Ore in `S` (`FPFExchBez.stalkOre_of_P_85`), so elements of `S` are left
fractions (`left_frac`).

* *Stalk.*  `A τ` projective gives `g ∈ A` with `g τ = τ` and `l_A(τ) ⊆ l_A(g)`; with `τ y τ = τ`
  in the regular `S` and left fractions, `l_S(τ) ⊆ l_S(g)`, so `g = τ (y g)`.
* *Glue* (`exists_reg`): some `r ∈ Q` has `t r ∈ B` and `t r t = t` (the condition patches along
  central idempotents).
* *Projectivity* (`projective_span`): then `G = t r` is an idempotent of `B` and `B t ≅ B G`.

Gluing idempotents that generate `r(t)` on the stalks does not work (that condition is not visibly
open); the gluable condition is `t r t = t`, `t r ∈ B`.
With `T_100740` this gives T_101132 (Ore on the FPF side).
Based on W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra
12 (14) (1984) 1729–1750; this is this project's own proof.  The semiperfect case is Faith–Page, *FPF Ring Theory* (1984),
Prop. 3.25.
-/

variable {R : Type u} [Ring R]

/-- **T_101134** (mirror): semiprime ∧ exchange ∧ left FPF ⟹ left semihereditary. -/
theorem T_101134_left : P_11 R ∧ P_47 R ∧ P_79.{u}.left R → P_71.left R :=
  fun ⟨h11, h47, h79⟩ => FPFExchBez.P_71_left h11 h47 h79

/-- **T_101134**: semiprime ∧ exchange ∧ right FPF ⟹ right semihereditary. -/
@[dart_ring_theorem]
theorem T_101134 : P_11 R ∧ P_47 R ∧ P_79.{u}.right R → P_71.right R :=
  fun ⟨h11, h47, h79⟩ => FPFExchBez.P_71_left (B := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11)
    ((SymmetricRingProperty.symmetric_iff' R P_47).mp h47) h79

end DartLean
