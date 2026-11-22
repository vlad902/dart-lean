module

public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.RingTheorems.T_100907

@[expose] public section

universe u

namespace DartLean

/-! # `T_100968` — right serial ∧ semiprime ∧ left self-injective ⟹ semisimple

It settles Jain's question (Fisher 1977, Problem 10: is a semiprime self-injective ring regular?)
for one-sided serial rings.

**Proof** (this project's own).  Write `1 = Σ eₗ` with idempotents `eₗ` and every `eₗR`
uniserial (`SerialAnn.exists_idempotents` on `Rᵐᵒᵖ`).

1. Each corner `C = eₗReₗ` is semiprime (`SerialSemiprimeSI.P_11_corner`), left self-injective
   (`SerialSemiprimeSI.injective_corner`: a left `C`-map on a left ideal `L` induces a well-defined
   `R`-map on `R·L` because `R` is semiprime, then Baer) and right chain (`SerialSemiprimeNoeth.rc_corner`).
2. A right chain ring is right serial, so `T_100907_mirror` makes `C` right linearly compact, and
   **T_100965** (right chain ∧ semiprime ∧ right linearly compact ⟹ domain) makes `C` a domain when
   `eₗ ≠ 0`.  A left self-injective domain has right inverses (`SerialSemiprimeSI.exists_mul_eq_one`).
3. *Each `eₗR` is a minimal right ideal* (`SerialSemiprimeSI.exists_eq_mul`): for `0 ≠ x ∈ eₗR`,
   semiprimeness gives `s` with `x s x ≠ 0`, hence `eₗ x s eₗ ≠ 0` in `C`; its right inverse `z`
   gives `eₗ = x (s eₗ z)`.  So `R_R = Σ eₗR` is semisimple.

Step 3 needs only
the corners' right inverses and semiprimeness.

`T_100968_of_T_100965` is the reduction to T_100965; `T_100968` instantiates it with
`SerialSemiprimeSI.isDomain_of_chain_semiprime_LC` (`T_100965`). -/

open MulOpposite SerialSemiprimeSI

variable (R : Type u) [Ring R]

/-- **T_100968 modulo T_100965**: if every nontrivial semiprime right chain right linearly compact ring is a
domain, then a right serial semiprime left self-injective ring is semisimple. -/
theorem T_100968_of_T_100965
    (hT100965 : ∀ (S : Type u) [Ring S] [Nontrivial S], P_76.right S → P_11 S → P_170.right S → P_8 S) :
    P_77.right R ∧ P_11 R ∧ P_80.left R → P_5 R := by
  rintro ⟨h77, h11, h80⟩
  obtain ⟨κ, hκ, x, hsum, hid, hch⟩ := SerialAnn.exists_idempotents (R := Rᵐᵒᵖ) h77
  let e : κ → R := fun l => unop (x l)
  have hide : ∀ l, IsIdempotentElem (e l) := fun l => by
    change unop (x l) * unop (x l) = unop (x l)
    rw [← unop_mul, (hid l).eq]
  have hsum' : ∑ l, e l = 1 := by
    have := congrArg (opAddEquiv : R ≃+ Rᵐᵒᵖ).symm hsum
    rw [map_sum] at this
    simpa [e] using this
  have hrc : ∀ l, ∀ a b : R, e l * a = a → e l * b = b → (∃ r, a = b * r) ∨ ∃ r, b = a * r := by
    intro l a b ha hb
    rcases hch l (op a) (op b) with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; refine ⟨unop r, ?_⟩
      have := congrArg unop hr
      simp only [unop_mul, unop_op] at this
      change unop (x l) * a = _ at ha; change unop (x l) * b = _ at hb
      rw [ha, hb] at this; exact this
    · right; refine ⟨unop r, ?_⟩
      have := congrArg unop hr
      simp only [unop_mul, unop_op] at this
      change unop (x l) * a = _ at ha; change unop (x l) * b = _ at hb
      rw [ha, hb] at this; exact this
  have hinj : Module.Injective R R := h80
  refine isSemisimpleRing_of_corners h11 e hsum' hide fun l y hy => ?_
  have hel : e l ≠ 0 := by
    intro h0
    have h1 := Corner.mul_val (hide l) y
    apply hy; apply Subtype.ext
    change y.val = 0
    generalize y.val = a at h1
    rw [h0, zero_mul] at h1; exact h1.symm
  have : Nontrivial (hide l).Corner :=
    ⟨⟨1, 0, fun h => hel (congrArg Subtype.val h)⟩⟩
  have c11 := P_11_corner h11 (hide l)
  have cinj := injective_corner h11 hinj (hide l)
  have c76 : P_76.right (hide l).Corner := P_76_right_of_rc (SerialSemiprimeNoeth.rc_corner _ (hrc l))
  have c170 : P_170.right (hide l).Corner :=
    T_100907_mirror ⟨P_77_right_of_P_76_right c76, cinj⟩
  have : IsDomain (hide l).Corner := hT100965 _ c76 c11 c170
  exact exists_mul_eq_one cinj hy

/-- **T_100968**: *right serial ∧ semiprime ∧ left self-injective ⟹ semisimple*. -/
@[dart_ring_theorem]
theorem T_100968 : P_77.right R ∧ P_11 R ∧ P_80.left R → P_5 R :=
  T_100968_of_T_100965 R fun S _ _ => isDomain_of_chain_semiprime_LC S

/-- Mirror of **T_100968**: *left serial ∧ semiprime ∧ right self-injective ⟹ semisimple*. -/
theorem T_100968_mirror : P_77.left R ∧ P_11 R ∧ P_80.right R → P_5 R := by
  rintro ⟨h77, h11, h80⟩
  have := T_100968 Rᵐᵒᵖ ⟨RingProperty.right_op_of_left R h77,
    (SymmetricRingProperty.symmetric_iff' R P_11).mp h11,
    (RingProperty.right_iff_left_op R).mp h80⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_5).mpr this

end DartLean
