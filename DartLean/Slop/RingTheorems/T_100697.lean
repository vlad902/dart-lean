module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

universe u

open IsLocalRing

namespace DartLean

/-! # `T_100697` — complete local ∧ finitely cogenerated ⟹ nilpotent radical

`T_100697/LOG.yaml`: "ring is finitely cogenerated on the left AND ring is complete local ===> ring
is nilpotent radical" (complete local is commutative-only, so `R` is commutative).

**Proof.**  Let `(R, 𝔪)` be commutative, complete local and finitely cogenerated.  Completeness
(indeed already `𝔪`-adic separatedness) gives `⋂ₙ 𝔪ⁿ = 0`.  `P_103` is the lattice form of "finitely
cogenerated": a family of ideals with zero intersection has a finite subfamily with zero
intersection.  Applied to the chain `𝔪ⁿ`, it gives `𝔪ᴺ = 0` for `N` the largest index of the finite
subfamily.  So `J(R) = 𝔪` is nilpotent.

(The cofinite-intersection formulation of `P_103` makes the finite-dimensional essential socle
unnecessary.)
Only `⋂ₙ 𝔪ⁿ = 0` is used from completeness; DaRT has no property for that.  Uncited: a search of
DaRT's publications found no source stating this rule; it is the
folklore Krull-intersection argument.

Since `R` is commutative the side of `P_103` is immaterial: `T_100697` uses DaRT's side code `2`
(left), and `T_100697_right` is the mirror.
-/

namespace CompleteLocalFinCogen

variable {R : Type u} [CommRing R]

/-- In a finitely cogenerated commutative ring (lattice form `P_103`), an ideal whose powers
intersect to zero is nilpotent. -/
theorem exists_pow_eq_bot (h103 : P_103.toPred R) (I : Ideal R) (hI : (⨅ n : ℕ, I ^ n) = ⊥) :
    ∃ N : ℕ, I ^ N = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := h103 (ULift.{u} ℕ) (fun n => I ^ n.down) (by
    rw [eq_bot_iff, ← hI]
    exact le_iInf fun n => iInf_le_of_le (ULift.up n) le_rfl)
  refine ⟨s.sup ULift.down, ?_⟩
  rw [eq_bot_iff, ← hs]
  exact le_iInf₂ fun i hi => Ideal.pow_le_pow_right (Finset.le_sup (f := ULift.down) hi)

/-- **Core of T_100697.** A complete (indeed `𝔪`-adically separated) local commutative ring that is
finitely cogenerated has nilpotent maximal ideal. -/
theorem exists_maximalIdeal_pow_eq_bot [IsLocalRing R] [IsHausdorff (maximalIdeal R) R]
    (h103 : P_103.toPred R) : ∃ N : ℕ, maximalIdeal R ^ N = ⊥ := by
  refine exists_pow_eq_bot h103 _ (eq_bot_iff.mpr fun x hx => ?_)
  rw [Ideal.mem_iInf] at hx
  rw [Ideal.mem_bot]
  refine IsHausdorff.haus (I := maximalIdeal R) inferInstance x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact hx n

end CompleteLocalFinCogen

variable {R : Type u} [Ring R]

/-- **T_100697** (matching `T_100697/LOG.yaml`, side codes `2:103 ∧ 0:143 ⟹ 0:21`):
*finitely cogenerated ∧ complete local ⟹ nilpotent radical.* -/
@[dart_ring_theorem]
theorem T_100697 : P_103.left R ∧ P_143 R → P_21 R := by
  rintro ⟨h103, hc, hloc, hcomp⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsHausdorff (maximalIdeal R) R := hcomp.toIsHausdorff
  obtain ⟨N, hN⟩ := CompleteLocalFinCogen.exists_maximalIdeal_pow_eq_bot h103
  refine ⟨N, ?_⟩
  change Ring.jacobson R ^ N = ⊥
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  exact hN

/-- **T_100697, right-handed version** (side codes `3:103 ∧ 0:143 ⟹ 0:21`). -/
theorem T_100697_right : P_103.right R ∧ P_143 R → P_21 R := by
  rintro ⟨h103, h143⟩
  have hc : IsMulCommutative R := h143.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact T_100697 ⟨P_103.well_defined (RingEquiv.toOpposite R).symm h103, h143⟩

end DartLean
