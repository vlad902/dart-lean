module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.Socle.VRingAnnihilatorSplit
public import DartLean.Slop.Socle.VRingCountableNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_101162` — countable ∧ left V ∧ right ACC annihilator ⟹ left Goldie

No source states it; the structure step is F.
Hansen, Pacific J. Math. 58 (1975) Theorem 1 (mirrored), the countable step is this project's own.

**Proof** (`DartLean/Slop/Socle/VRingAnnihilatorSplit.lean`).
1. Every two-sided ideal of a left V ring with DCC on left annihilators is `l(e)` for a central
   idempotent `e` (`exists_central_idempotent`, see `T_101161`); in particular the annihilator
   of any module is a left annihilator.
2. Among countable Baer (= injective) modules `S`, DCC gives one with `ann S` minimal.  If
   `t ≠ 0` killed `S`, pick a maximal left ideal `𝔪 ∌ t` (`J(R) = 0` in the Villamayor form);
   `R/𝔪` is countable and injective, and `ann(S × R/𝔪) ⊊ ann S`.  So `S` is faithful
   (`exists_faithful_countable_baer`).
3. A ring with a faithful countable injective module has ACC on left annihilators and finite
   left uniform dimension (counting arguments, `VRingCountableNonsingular`): an infinite chain or
   independent family would give an injection `Set ℕ ↪ S`.

Countability of `R` is used only to make the simple modules `R/𝔪` countable.
-/

variable {R : Type u} [Ring R]

/-- **T_101162** (side `2`/`3` as in DaRT): *left V ring ∧ ACC on right annihilators ∧ countable ⟹
left Goldie*. -/
@[dart_ring_theorem]
theorem T_101162 : P_75.left R ∧ P_89.right R ∧ P_149 R → P_86.left R := by
  rintro ⟨hV, h89, hc⟩
  have : Countable R := hc
  obtain ⟨S, _, _, hSc, hB, hfaith⟩ :=
    VRingAnnihilatorSplit.exists_faithful_countable_baer hV h89
  exact ⟨VRingCountableNonsingular.hasFiniteUniformDimension_of_faithful hB hfaith,
    VRingCountableNonsingular.wellFoundedGT_leftAnnihilator_of_faithful hB hfaith⟩

/-- The side-swapped mirror of `T_101162`. -/
theorem T_101162_right : P_75.right R ∧ P_89.left R ∧ P_149 R → P_86.right R := by
  rintro ⟨hV, h89, hc⟩
  exact T_101162 ⟨hV, (RingProperty.left_iff_right_op R).mp h89, P_149.symmetric hc⟩

end DartLean
