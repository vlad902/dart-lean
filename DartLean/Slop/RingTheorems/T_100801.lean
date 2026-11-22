module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Radicals.PrimeRadical
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100801` — classical Krull dimension `0` ⟹ nil Jacobson radical

**Proof.**  Elementary; this project's own argument (no published source states the rule).  Let `P` be a prime two-sided ideal and `m ⊇ P` a maximal
left ideal.  The core `core(m) = {a | a R ⊆ m}` (a primitive ideal) is prime and contains `P`,
so dimension `0` forces `P = core(m)`.  The Jacobson radical is two-sided and lies in `m`, hence
in `core(m) = P`.  So `J` lies in the prime radical, which is nil.

**Strengthening.**  Proved for `ringClassicalKrullDim R ≤ 0`, which also covers the zero ring.
-/

namespace KrullDimZeroNil

variable {R : Type u} [Ring R]

/-- In classical Krull dimension `≤ 0` the Jacobson radical lies in every prime ideal. -/
theorem jacobson_le_of_isPrimeIdeal (hdim : ringClassicalKrullDim R ≤ 0) {P : TwoSidedIdeal R}
    (hP : IsPrimeIdeal P) {x : R} (hx : x ∈ Ring.jacobson R) : x ∈ P := by
  obtain ⟨m, hm, hPm⟩ := Ideal.exists_le_maximal P.asIdeal (by
    rw [Ne, Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.one_mem_iff]
    exact hP.1)
  have hPc : P ≤ coreIdeal m := fun a ha =>
    mem_coreIdeal.mpr fun r => hPm (TwoSidedIdeal.mem_asIdeal.mpr (P.mul_mem_right a r ha))
  have hc := isPrimeIdeal_coreIdeal hm
  have heq : P = coreIdeal m := by
    by_contra hne
    have hlt : (⟨P, hP⟩ : {Q : TwoSidedIdeal R // IsPrimeIdeal Q}) < ⟨coreIdeal m, hc⟩ :=
      lt_of_le_of_ne hPc (fun h => hne (congrArg Subtype.val h))
    have hmax := (Order.krullDim_nonpos_iff_forall_isMax.mp hdim) ⟨P, hP⟩
    exact hmax.not_lt hlt
  rw [heq, mem_coreIdeal]
  intro r
  exact Ring.jacobson_le_of_isMaximal m ((Ring.jacobson R).mul_mem_right r hx)

/-- **Classical Krull dimension `≤ 0` ⟹ the Jacobson radical is nil.** -/
theorem P_22_of_krullDim_nonpos (hdim : ringClassicalKrullDim R ≤ 0) : P_22 R := fun _ hx =>
  isNilpotent_of_mem_primeRadical (mem_primeRadical.mpr fun _ hP =>
    jacobson_le_of_isPrimeIdeal hdim hP hx)

end KrullDimZeroNil

/-- **T_100801** (`DIM_000001 = 0 ⟹ 0:22`): *classical Krull dimension `0` ⟹ nil Jacobson
radical.* -/
@[dart_ring_theorem]
theorem T_100801 {R : Type u} [Ring R] : ringClassicalKrullDim R = 0 → P_22 R := fun h =>
  KrullDimZeroNil.P_22_of_krullDim_nonpos h.le

end DartLean
