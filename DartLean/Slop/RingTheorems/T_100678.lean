module

public import DartLean.Slop.Socle.SimpleLeftSocle
public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100678` — simple socle (left) ∧ π-regular ⟹ nonzero socle (right)

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Let `L = soc(_R R)` be a minimal left ideal; it is two-sided, so for each `r` right
multiplication by `r` on `L` is `0` or injective (`SimpleSocle.mul_eq_zero_of_mem`).  Fix
`0 ≠ ℓ ∈ L` and `r` with `ℓ r ≠ 0`.  Then `ℓ r^n ≠ 0` for all `n`.  π-regularity gives `n > 0`
and `x` with `r^n x r^n = r^n`; `m = ℓ r^n x - ℓ ∈ L` has `m r^n = 0`, so `m = 0`, i.e.
`ℓ = ℓ r (r^{n-1} x)`.  Hence every nonzero element of `ℓ R` regenerates it, `ℓ R` is a minimal
right ideal (`SimpleSocle.socle_op_ne_bot_of_cyclic`), and the right socle is nonzero.
(Equivalently: `R / r(L)` embeds in the division ring `End(L)`, and a π-regular domain is a
division ring.)
-/

namespace T100678

open SimpleSocle

variable {R : Type u} [Ring R]

theorem core (hL : IsAtom (Ring.socle R)) (h46 : P_46 R) : Ring.socle Rᵐᵒᵖ ≠ ⊥ := by
  obtain ⟨ℓ, hℓL, hℓ0⟩ := (Submodule.ne_bot_iff _).mp hL.1
  refine socle_op_ne_bot_of_cyclic hℓ0 fun r hr => ?_
  have hpow : ∀ n : ℕ, ℓ * r ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hℓ0
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact mul_ne_zero_of_mem hL hℓL hr (Ideal.mul_mem_right _ _ hℓL) ih
  obtain ⟨x, n, hn, hx⟩ := h46 r
  have hm : (ℓ * r ^ n * x - ℓ) * r ^ n = 0 := by
    rw [sub_mul, mul_assoc ℓ, mul_assoc ℓ, hx, sub_self]
  have hmL : ℓ * r ^ n * x - ℓ ∈ Ring.socle R :=
    Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hℓL)) hℓL
  have hm0 : ℓ * r ^ n * x - ℓ = 0 := by
    by_contra hne
    exact mul_ne_zero_of_mem hL hℓL (hpow n) hmL hne hm
  refine ⟨r ^ (n - 1) * x, ?_⟩
  rw [sub_eq_zero] at hm0
  calc ℓ * r * (r ^ (n - 1) * x) = ℓ * r ^ (n - 1 + 1) * x := by
        rw [pow_succ']; simp only [mul_assoc]
    _ = ℓ := by rw [Nat.sub_add_cancel hn, hm0]

end T100678

/-- **T_100678**: a ring with simple left socle that is π-regular has nonzero right socle. -/
@[dart_ring_theorem]
theorem T_100678 {R : Type u} [Ring R] :
    P_98.left R ∧ P_46 R → P_100.right R :=
  fun ⟨h98, h46⟩ => T100678.core (isSimpleModule_iff_isAtom.mp h98) h46

/-- **T_100678, mirror**: simple right socle ∧ π-regular ⟹ nonzero left socle. -/
theorem T_100678_left {R : Type u} [Ring R] (h98 : P_98.right R) (h46 : P_46 R) :
    P_100.left R :=
  P_100.well_defined (RingEquiv.opOp R).symm
    (T100678.core (R := Rᵐᵒᵖ) (isSimpleModule_iff_isAtom.mp h98) (P_46.symmetric h46))

end DartLean
