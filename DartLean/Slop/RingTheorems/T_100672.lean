module

public import DartLean.Slop.Annihilators.LocalQuasiDuoMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_100672` — local ∧ T-nilpotent radical (either side) ⟹ McCoy (both sides)

**Proof.**  Elementary; no literature source known.
* *Local Lemma.*  In a local ring, if `f g = 0` and `f` has a unit coefficient then `g = 0`:
  with `C = Σ R g_j`, `p` the top index with `f_p` a unit and `q` the top index with
  `g_q ∉ J C`, coefficient `p + q` of `f g` gives `f_p g_q ∈ J C`, so `g_q ∈ J C`; hence
  `C ⊆ J C` and `C = 0` by Nakayama.  The mirror (via `Rᵐᵒᵖ`): if `g` has a unit coefficient then
  `f = 0`.  So a zero-divisor pair `f g = 0`, `f, g ≠ 0`, has all coefficients in `J`.
* *Local nilpotence.*  T-nilpotence of `J` on either side makes every finite subset `G ⊆ J` have
  all words of some length `N` zero (König's lemma; the right-hand case through `Rᵐᵒᵖ`).
* A nonzero word of maximal length in the coefficients of `g` (resp. `f`) is killed by every
  coefficient on the right (resp. left): `w g = 0` (left McCoy), `f w = 0` (right McCoy).

The Lean proof is `LocalQuasiDuoMcCoy.P_156_and_right_of_P_23_of_P_97`.
-/

variable {R : Type u} [Ring R]

/-- **T_100672** (matching `T_100672/LOG.yaml`, side codes `0:23 ∧ 4:97 ⟹ 1:156`): *a local ring with
left or right T-nilpotent Jacobson radical is McCoy on both sides.* -/
@[dart_ring_theorem]
theorem T_100672 : P_23 R ∧ (P_97.left R ∨ P_97.right R) → P_156.left R ∧ P_156.right R :=
  fun ⟨h23, h97⟩ => LocalQuasiDuoMcCoy.P_156_and_right_of_P_23_of_P_97 h23 h97

end DartLean
