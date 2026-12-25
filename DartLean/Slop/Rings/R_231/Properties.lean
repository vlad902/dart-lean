module

public import DartLean.Slop.Rings.R_227.Properties
public import DartLean.Slop.Rings.R_231.Subsets
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

/-! # `R_231`: ring-property facts -/

namespace DartLean

section

/-- `RING_000231` is von Neumann regular (`PROP_000014`): the coordinatewise inverse of an
eventually periodic sequence is eventually periodic. -/
@[dart_ring_property]
theorem P_14_R_231 : P_14 R_231 := fun x =>
  ⟨R_231.inv x, Subtype.ext (funext fun i => (mul_inv_mul_cancel (x.val i)).symm)⟩

end

section

/-- `RING_000231` is countable (`PROP_000149`): an eventually periodic sequence is a periodic
sequence plus a finitely supported one. -/
@[dart_ring_property]
theorem P_149_R_231 : P_149 R_231 := by
  have : Countable (PeriodicSeq ℚ) := R_227_countable
  have hsub : (EvPeriodic (⊤ : Subring ℚ) : Set (ℕ → ℚ)) ⊆
      Set.range fun (p : PeriodicSeq ℚ × (ℕ →₀ ℚ)) (i : ℕ) => p.1.val i + p.2 i := by
    intro a ha
    obtain ⟨N, hN⟩ := EvPeriodic.exists_tail ⟨a, ha⟩
    set p := EvPeriodic.tail ⊤ ⟨a, ha⟩
    refine ⟨(p, Finsupp.ofSupportFinite (fun i => a i - p.val i) ?_), funext fun i => ?_⟩
    · refine (Set.finite_Iio N).subset fun i hi => ?_
      by_contra h
      exact hi (sub_eq_zero.mpr (hN i (not_lt.mp h)))
    · exact add_sub_cancel (p.val i) (a i)
  exact ((Set.countable_range _).mono hsub).to_subtype

end

section

/-- `RING_000231` has essential socle (`PROP_000101`): if `x k ≠ 0`, the ideal `(x)` contains the
socle element `δₖ`. -/
@[dart_ring_property]
theorem P_101_left_R_231 : P_101.left R_231 := by
  intro K hK hcon
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨k, hk⟩ := Function.ne_iff.mp fun h : x.val = 0 => hx0 (Subtype.ext h)
  have hmem : (⟨Pi.single k 1, R_231.single_mem k 1⟩ : R_231) ∈ Ring.socle R_231 ⊓ K :=
    ⟨SubringPiSocle.single_mem_socle R_231.single_mem k 1,
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
        (SubringPiSocle.single_mem_span R_231.single_mem hk 1)⟩
  rw [hcon, Submodule.mem_bot] at hmem
  have h1 : (Pi.single k (1 : ℚ) : ℕ → ℚ) k = 0 := congrFun (congrArg Subtype.val hmem) k
  simp at h1

end

end DartLean
