module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.SetTheory.Cardinal.Continuum
import DartLean.Slop.Rings.R_224.P_16
import DartLean.Slop.Rings.R_125.Properties

@[expose] public section

/-! # Cardinality and classical Krull dimension of the Herbera–Menal restricted product -/

namespace DartLean

open Cardinal OreLocalization

/-- The restricted product has continuum cardinality, as it contains every binary sequence
and is contained in the countable power of a countable division ring. -/
@[dart_ring_fact]
theorem R_224_card_eq : Cardinal.mk R_224 = Cardinal.continuum := by
  let : Countable R_125 := P_149_R_125
  have : Countable R_125.Frac := by
    refine Function.Surjective.countable
      (f := fun p : R_125 × nonZeroDivisors R_125 ↦ p.1 /ₒ p.2) ?_
    intro x
    induction x using OreLocalization.ind with
    | _ r s => exact ⟨(r, s), rfl⟩
  apply le_antisymm
  · calc
      Cardinal.mk R_224 ≤ Cardinal.mk (ℕ → R_125.Frac) :=
        Cardinal.mk_le_of_injective (fun _ _ h ↦ R_224.ext (congrFun h))
      _ ≤ Cardinal.continuum ^ ℵ₀ := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
        exact Cardinal.power_le_power_right
          ((Cardinal.mk_le_aleph0_iff.mpr ‹Countable R_125.Frac›).trans
            Cardinal.aleph0_le_continuum)
      _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
  · let encode (f : ℕ → Bool) : R_224 :=
      RestrictedProduct.mk (fun i ↦ if f i then 1 else 0)
        (Filter.Eventually.of_forall fun i ↦ by cases f i <;> simp)
    have hencode : Function.Injective encode := by
      intro f g h
      funext i
      have hi := congrArg (R_224.eval i) h
      change (if f i then (1 : R_125.Frac) else 0) = (if g i then 1 else 0) at hi
      cases hf : f i <;> cases hg : g i <;> simp_all
    have hc : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool,
        Cardinal.mk_nat, Cardinal.two_power_aleph0]
    rw [← hc]
    exact Cardinal.mk_le_of_injective hencode

/-- Every prime two-sided ideal is maximal, since each element generates an ideal
containing its central support idempotent. -/
@[dart_ring_fact]
theorem R_224_krullDim_eq : ringClassicalKrullDim R_224 = 0 := by
  classical
  have hmax : ∀ P : {P : TwoSidedIdeal R_224 // IsPrimeIdeal P}, IsMax P := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ (hPQ : P ≤ Q) a haQ
    by_contra haP
    obtain ⟨e, heQ, he⟩ := R_224.exists_support_idempotent_mem Q a
      (Q.mul_mem_left a a haQ)
    have hzero (r : R_224) : a * r * (1 - e) = 0 := R_224.ext fun i ↦ by
      simp only [map_mul, map_sub, map_one, map_zero, he]
      by_cases h : R_224.eval i a = 0 <;> simp [h]
    have hmem : 1 - e ∈ P :=
      (hP.2 a (1 - e) fun r ↦ by rw [hzero]; exact P.zero_mem).resolve_left haP
    have h1 : (1 : R_224) ∈ Q := by
      simpa using Q.add_mem (hPQ hmem) heQ
    exact hQ.1 ((TwoSidedIdeal.one_mem_iff Q).mp h1)
  exact le_antisymm (Order.krullDim_nonpos_iff_forall_isMax.mpr hmax)
    Order.krullDim_nonneg

end DartLean
