module

public import DartLean.Slop.Products.EventuallyConstSubring
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # The tail map `R(D, S) ↠ S`

Every sequence in the eventually-constant ring `R(D, S) = EvConst S` has a well-defined eventual
value in `S`; taking it is a surjective ring hom `EvConst.tail : EvConst S →+* S` (split by the
constant sequences). Its kernel is the ideal `⊕ D` of finitely supported sequences.

Applied to DART's rings this exhibits `R_69 = ℤ_(2)` as a homomorphic image of
`R_95 = R(ℚ, ℤ_(2))` (`RR_100005`) and `R_1 = ℤ` as one of `R_96 = R(ℚ, ℤ)`
(`RR_100004`). Since `J(R(ℚ, S)) = 0` (`EvConst.jacobson_eq_bot`) while `J(ℤ_(2)) ≠ 0`,
these are the `MP_4` witnesses for every "`J(R)` is small" property. -/

namespace DartLean

section CommRing

variable {D : Type*} [CommRing D] (S : Subring D)

/-- The eventual value of an eventually-constant sequence. -/
noncomputable def EvConst.tailFun (a : EvConst S) : S :=
  ⟨(mem_EvConst.mp a.property).choose, (mem_EvConst.mp a.property).choose_spec.1⟩

theorem EvConst.tailFun_eq {a : EvConst S} {b : D} {N : ℕ}
    (h : ∀ i ≥ N, (a : ℕ → D) i = b) : (EvConst.tailFun S a : D) = b := by
  obtain ⟨_, N', hN'⟩ := (mem_EvConst.mp a.property).choose_spec
  rw [← h (max N N') (le_max_left _ _)]
  exact (hN' _ (le_max_right _ _)).symm

/-- **The tail map** `R(D, S) → S`, sending a sequence to its eventual value. -/
noncomputable def EvConst.tail : EvConst S →+* S where
  toFun := EvConst.tailFun S
  map_one' := Subtype.ext (EvConst.tailFun_eq S (N := 0) fun _ _ => rfl)
  map_zero' := Subtype.ext (EvConst.tailFun_eq S (N := 0) fun _ _ => rfl)
  map_mul' a c := by
    obtain ⟨b, -, N, hN⟩ := mem_EvConst.mp a.property
    obtain ⟨b', -, N', hN'⟩ := mem_EvConst.mp c.property
    apply Subtype.ext
    rw [Subring.coe_mul, EvConst.tailFun_eq S hN, EvConst.tailFun_eq S hN']
    exact EvConst.tailFun_eq S (N := max N N') fun i hi => by
      simp [hN i (le_trans (le_max_left _ _) hi), hN' i (le_trans (le_max_right _ _) hi)]
  map_add' a c := by
    obtain ⟨b, -, N, hN⟩ := mem_EvConst.mp a.property
    obtain ⟨b', -, N', hN'⟩ := mem_EvConst.mp c.property
    apply Subtype.ext
    rw [Subring.coe_add, EvConst.tailFun_eq S hN, EvConst.tailFun_eq S hN']
    exact EvConst.tailFun_eq S (N := max N N') fun i hi => by
      simp [hN i (le_trans (le_max_left _ _) hi), hN' i (le_trans (le_max_right _ _) hi)]

theorem EvConst.tail_surjective : Function.Surjective (EvConst.tail S) := fun s =>
  ⟨⟨constSeq (s : D), constSeq_mem_EvConst s.property⟩,
    Subtype.ext (EvConst.tailFun_eq S (N := 0) fun _ _ => rfl)⟩

/-- `S` is a homomorphic image of `R(D, S)`. -/
theorem EvConst.imageOf : ImageOf S (EvConst S) :=
  ⟨EvConst.tail S, EvConst.tail_surjective S⟩

end CommRing

end DartLean
