module

public import DartLean.Slop.Rings.R_230.Dimension
public import DartLean.Slop.Rings.R_230.Properties
public import DartLean.Slop.Dimension.AlephOneBooleanIdeal
public import DartLean.Slop.RingTheorems.T_100034
public import DartLean.Slop.RingTheorems.T_100384
public import DartLean.Slop.RingTheorems.T_100603

@[expose] public section

/-! # Global dimension of `R_230`

`2` is a non-zero-divisor.  Partition `ℕ` into infinitely many infinite sets `N_k`; the indicators
of the unions `⋃_{k ∈ T} N_k` form a Boolean family whose singletons are not divisible by `2`, so
`globalDimension_eq_of_family` applies, as for `R_151`. -/

namespace DartLean

namespace R_230

theorem weakGlobalDim_eq : weakGlobalDim R_230 = 1 := by
  have hc : P_1 R_230 := (inferInstance : IsMulCommutative R_230)
  have hred : P_10 R_230 :=
    isReduced_of_injective R_230.subring.subtype Subtype.val_injective
  exact T_100034 R_230 ⟨(T_100603 ⟨hc, hred, P_79_left_R_230⟩).1.1,
    fun h14 => not_P_141_R_230 (T_100384 ⟨hc, h14⟩)⟩

theorem two_mem_nonZeroDivisors : (2 : R_230) ∈ nonZeroDivisors R_230 := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha => Subtype.ext (funext fun i => ?_)
  have h : a.val i * 2 = 0 := congrFun (congrArg Subtype.val ha) i
  exact (mul_eq_zero.mp h).resolve_right two_ne_zero

open scoped Classical in
/-- The indicator of `⋃_{k ∈ T} N_k`, where `N_k = {n | (Nat.unpair n).1 = k}`. -/
noncomputable def family (T : Set ℕ) : R_230 := ofInt fun n => if n.unpair.1 ∈ T then 1 else 0

theorem family_inter (S T : Set ℕ) : family (S ∩ T) = family S * family T := by
  classical
  rw [family, family, family, ← map_mul]
  congr 1
  funext n
  by_cases hS : n.unpair.1 ∈ S <;> by_cases hT : n.unpair.1 ∈ T <;> simp [hS, hT]

theorem family_empty : family ∅ = 0 := by
  rw [family, ← map_zero ofInt]
  congr 1
  funext n
  simp

theorem family_singleton_notMem (k : ℕ) : family {k} ∉ Ideal.span {(2 : R_230)} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hinf : {n : ℕ | n.unpair.1 = k}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun m => Nat.pair k m)
      (fun a b h => (Nat.pair_eq_pair.mp h).2) fun m => by simp
  refine hinf (c.property.subset fun n hn => ?_)
  rintro ⟨z, hz⟩
  have hn : n.unpair.1 = k := hn
  have h1 : c.val n * 2 = (family {k}).val n := congrFun (congrArg Subtype.val hc) n
  have h2 : (family {k}).val n = 1 := by simp [family, hn]
  rw [← hz, h2, eq_intCast] at h1
  have h3 : z * 2 = 1 := by exact_mod_cast h1
  omega

end R_230

@[dart_ring_fact]
theorem R_230_globalDimension_eq :
    globalDimension.{0} R_230 =
      ((alephIndexENat Cardinal.continuum.{0} + 2 : ℕ∞) : WithBot ℕ∞) :=
  globalDimension_eq_of_family R_230.two_mem_nonZeroDivisors R_230.family R_230.family_inter
    R_230.family_empty R_230.family_singleton_notMem R_230.weakGlobalDim_eq.le R_230_card_eq.le

end DartLean
