module

public import DartLean.Slop.RingProperties.P_95.Def
public import DartLean.Slop.Injectivity.SimpleInjective
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.RingTheorems.T_100118

@[expose] public section

universe u

namespace DartLean

/-! # `T_100629` — a principally injective almost maximal ring is a maximal ring

`T_100629/LOG.yaml`: "ring is principally injective on the left AND ring is almost maximal ring
===> ring is maximal ring".  `P_174` is commutative-only, so `R` is commutative (`T_101289_16`).

**Proof.**
* *`R` not a domain*: `R` is maximal by `T_100118_gen` (T_100118).
* *`R` a domain*: for `a ≠ 0` the map `R a → R`, `r a ↦ r`, is well defined; principal injectivity
  extends it to multiplication by some `c`, so `a c = 1`.  `R` is a field, hence maximal.

**Citation.**  None as stated (cf. T_100609/T_100612: Brandal LNM 723, Gill 1971, Vámos 1975,
Faith *Rings and Things*); this project's own proof. -/

variable {R : Type u} [Ring R]

/-- **T_100629** (`2:95 ∧ 0:174 ⟹ 0:171`): *a principally injective almost maximal ring is a
maximal ring.* -/
@[dart_ring_theorem]
theorem T_100629 : P_95.left R ∧ P_174 R → P_171 R := by
  rintro ⟨h95, h174⟩
  have hcomm : IsMulCommutative R := h174.fst
  by_cases hdom : P_8 R
  · let : CommRing R := IsMulCommutative.instCommRing
    have : IsDomain R := hdom
    refine P_171_of_isField ⟨exists_pair_ne R, mul_comm, fun {a} ha => ?_⟩
    let f : (Ideal.span ({a} : Set R)) →ₗ[R] R := (LinearEquiv.coord R R a ha).toLinearMap
    obtain ⟨c, hc⟩ := (extends_iff_eq_mulRight f).mp (h95 a f)
    refine ⟨c, ?_⟩
    rw [← hc a (Ideal.mem_span_singleton_self a)]
    exact LinearEquiv.coord_self R R a ha
  · exact T_100118 ⟨h174, hdom⟩

/-- **T_100629, mirror** (`3:95 ∧ 0:174 ⟹ 0:171`). -/
theorem T_100629_right : P_95.right R ∧ P_174 R → P_171 R := by
  rintro ⟨h95, h174⟩
  exact T_100629 ⟨(RingProperty.left_iff_right_of_isMulCommutative h174.fst).mpr h95, h174⟩

end DartLean
