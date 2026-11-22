module

public import DartLean.Slop.PIRPrimaryOre.Reduction
public import DartLean.Slop.PIRPrimaryOre.Deep
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101137` — left PIR ∧ finite right uniform dimension ⟹ right Ore

**Citation.**  None: no published statement is known.  The structure theory used is A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture
Notes in Math. 123, Springer 1970, Ch. II, 4.1 and 5.1.

**Proof.**  Let `R` be a left PIR (every left ideal `R a`) with finite right uniform dimension.

* *Reduction* (`PIRPrimaryOre.exists_ringEquiv_pi_primary`, Johnson's first theorem 4.1): `R` is a
  finite product of left PIRs `B`, each with a nilpotent two-sided `W` and `B ⧸ W` prime; finite
  right uniform dimension passes to the factors and right Ore back to `R`
  (`PIRPrimaryOre.P_85_right_of_ringEquiv_pi`, `PIRPrimaryOre.P_94_right_of_ringEquiv_pi`).
* *`W = 0`*: `B` is prime, and a semiprime left Noetherian ring with finite right uniform
  dimension is right Goldie, hence right Ore (`PIRFudOre.P_94_right_of_semiprime`).
* *`W² = 0 ≠ W`* (`PIRPrimaryOre.P_94_right_of_sq_eq_bot`): `R̄ = B ⧸ W` embeds in `B_B`, so it is
  a prime two-sided Goldie ring with comaximal right Ore relations `ā t̄ = s̄ b̄`,
  `ū b̄ + v̄ t̄ = 1`; left multiplication by a regular `s` maps `W` onto `W` (5.1 and an
  essentiality argument), which corrects a lifted relation by an element of `W`, and comaximality
  makes the lifted `t` regular.
* *`W² ≠ 0`*: `B` is left Artinian (`PIRPrimaryOre.isArtinianRing_of_sq_ne_bot`), so regular
  elements are units.  With `W = B w` and `w r = r′ w`, a rank argument in the classical quotient
  ring of `B ⧸ W` (`PIRPrimaryOre.eq_bot_of_rankTrick`) shows `ℓ(w) ⊆ W`, so `ρ(r̄) = r̄′` is an
  injective endomorphism of `B ⧸ W` sending regular elements to units, and then that
  `w^{k-1} y w = 0 ⟹ y ∈ W` (`W^{k+1} = 0 ≠ W^k`).  Hence `ȳ ↦ w^{k-1} y w` embeds `B ⧸ W`,
  with right action twisted by `ρ`, into `B_B`; finite right uniform dimension then makes every
  regular element of `B ⧸ W` a unit, so `B ⧸ W` is semisimple and `B` is left Artinian.

The left
Noetherian generalization is false (try_rule: 51 ring-table clashes, e.g. Chatters' and
Small–Stafford's non-Ore rings).
-/

namespace T101137

/-- The primary case: `B` a left PIR with a nilpotent two-sided `W`, `B ⧸ W` prime, and finite
right uniform dimension. -/
theorem P_94_right_of_primary {B : Type u} [Ring B] [IsPrincipalIdealRing B] (W : Ideal B)
    [W.IsTwoSided] {t : ℕ} (ht : W ^ t = ⊥)
    (hprime : ∀ x y : B, (∀ r, x * r * y ∈ W) → x ∈ W ∨ y ∈ W) (h85 : P_85.right B) :
    P_94.right B := by
  by_cases hW : W = ⊥
  · subst hW
    refine PIRFudOre.P_94_right_of_semiprime (fun a ha => ?_) h85
    simpa using hprime a a (by simpa using ha)
  by_cases hW2 : W ^ 2 = ⊥
  · exact PIRPrimaryOre.P_94_right_of_sq_eq_bot W hprime hW2 hW h85
  · have := PIRPrimaryOre.isArtinianRing_of_sq_ne_bot W ht hprime h85 hW2
    exact PIRPrimaryOre.P_94_right_of_isArtinianRing

/-- **A left PIR with finite right uniform dimension is right Ore.** -/
theorem P_94_right_of_isPrincipalIdealRing {R : Type u} [Ring R] [IsPrincipalIdealRing R]
    (h85 : P_85.right R) : P_94.right R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact PIRPrimaryOre.P_94_right_of_forall_exists fun _ _ _ =>
      ⟨1, one_mem _, 0, Subsingleton.elim _ _⟩
  obtain ⟨ι, _, T, _, ⟨e⟩, hfac⟩ := PIRPrimaryOre.exists_ringEquiv_pi_primary (R := R)
  refine PIRPrimaryOre.P_94_right_of_ringEquiv_pi e fun i => ?_
  obtain ⟨W, _, t, ht, hprime⟩ := hfac i
  have : IsPrincipalIdealRing (R ⧸ T i) := IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (T i)) Ideal.Quotient.mk_surjective
  exact P_94_right_of_primary W ht hprime (PIRPrimaryOre.P_85_right_of_ringEquiv_pi e h85 i)

end T101137

variable {R : Type u} [Ring R]

/-- **T_101137** (matching `T_101137/LOG.yaml`, `2:66 ∧ 3:85 ⟹ 3:94`): *a left principal ideal ring
with finite right uniform dimension is right Ore.* -/
@[dart_ring_theorem]
theorem T_101137 : P_66.left R ∧ P_85.right R → P_94.right R := by
  rintro ⟨h66, h85⟩
  have : IsPrincipalIdealRing R := h66
  exact T101137.P_94_right_of_isPrincipalIdealRing h85

/-- Mirror of **T_101137** (`3:66 ∧ 2:85 ⟹ 2:94`), applied to `Rᵐᵒᵖ`. -/
theorem T_101137_left : P_66.right R ∧ P_85.left R → P_94.left R := by
  rintro ⟨h66, h85⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101137 (R := Rᵐᵒᵖ) ⟨h66, (RingProperty.left_iff_right_op R).mp h85⟩)

end DartLean
