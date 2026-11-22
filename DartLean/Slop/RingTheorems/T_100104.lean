module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_31
public import DartLean.Slop.RingTheorems.T_33
public import DartLean.Slop.RingTheorems.T_59

@[expose] public section

universe u

namespace DartLean

/-! # `T_100104` — right P-injective ∧ right Rickart ⟺ von Neumann regular

**Citation** (`T_100104/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Example 5.8, p. 98: a ring is von Neumann regular iff it
is right P-injective and right PP (= right Rickart).

**Statement vs entry.**  Same as the entry; the left-handed mirror `T_100104_left` is proved too
(so `symmetric: true` in `LOG.yaml`).

Proof (left form): `l(a) = R e` with `e² = e` (`P_72.left`), so `1 - e ∈ r(l(a)) = aR`
(`P_95.left`), say `1 - e = a c`; since `e a = 0`, `a = (1 - e) a = a c a`.  Conversely regular
rings are P-injective (`T_33`) and semihereditary (`T_31`), hence Rickart (`T_59`). -/

variable {R : Type u} [Ring R]

/-- Left P-injective ∧ left Rickart ⟹ von Neumann regular. -/
theorem P_14_of_P_95_left_of_P_72_left (hp : P_95.left R) (hr : P_72.left R) : P_14 R := by
  intro a
  obtain ⟨e, he, hL⟩ := (P7.isCompl_iff_eq_span _).mp (hr a)
  have hmem : ∀ y : R, y * a = 0 ↔ ∃ r, r * e = y := fun y => by
    rw [← Ideal.mem_span_singleton', ← hL]
    simp [LinearMap.mem_ker]
  have hea : e * a = 0 := (hmem e).mpr ⟨1, one_mul e⟩
  obtain ⟨c, hc⟩ := (P_95_iff R).mp hp a (1 - e) fun y hy => by
    obtain ⟨r, rfl⟩ := (hmem y).mp hy
    rw [mul_sub, mul_one, mul_assoc, he.eq, sub_self]
  refine ⟨c, ?_⟩
  rw [← hc, sub_mul, one_mul, hea, sub_zero]

/-- Left-handed form of **T_100104**: *left P-injective ∧ left Rickart ⟺ von Neumann regular*. -/
theorem T_100104_left : P_95.left R ∧ P_72.left R ↔ P_14 R :=
  ⟨fun ⟨hp, hr⟩ => P_14_of_P_95_left_of_P_72_left hp hr,
    fun h => ⟨(T_33 h).1, T_59 (T_31 h).1⟩⟩

/-- **T_100104** (DaRT side codes `3 ∧ 3 ⟺ 0`): *right P-injective ∧ right Rickart ⟺ von Neumann
regular*. -/
@[dart_ring_theorem]
theorem T_100104 : P_95.right R ∧ P_72.right R ↔ P_14 R :=
  (T_100104_left (R := Rᵐᵒᵖ)).trans (SymmetricRingProperty.symmetric_iff R P_14).symm

end DartLean
