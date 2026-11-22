module

public import DartLean.Slop.RingProperties.P_50.Def
public import DartLean.Slop.Regular.RegularWeaklyClean
public import DartLean.Slop.Regular.StableRange

@[expose] public section

namespace DartLean

/-! # `T_100268` — a semiregular ring is weakly clean

**Citation** (`T_100268/CITE.yaml`): J. Šter, *Weakly clean rings*, J. Algebra 401 (2014) 1–12,
Example 2.7(2) (semiregular rings are weakly clean), resting on Prop. 2.3(iii): if `R ⧸ J(R)` is
weakly clean and idempotents lift modulo `J(R)` then `R` is weakly clean.  The theorem is exactly
the entry; the lifting step is proved separately as `P_53_of_quotient_jacobson`.

Proof: `R ⧸ J` is von Neumann regular, hence weakly clean (`P_53_of_P_14`).  Write
`ā = ē + ū + (1 - ē) r̄ ā`, lift `ē` to an idempotent `e` and `ū` to `u₀` (a unit, since units
lift modulo `J`).  The error `j := a - e - u₀ - (1 - e) r a` lies in `J`, so `u := u₀ + j` is still
a unit and `a - e - u = (1 - e) r a` on the nose. -/

variable {R : Type*} [Ring R]

/-- **Šter, Prop. 2.3(iii) (⇐)**: if idempotents lift modulo `J(R)` and `R ⧸ J(R)` is weakly
clean, then `R` is weakly clean. -/
theorem P_53_of_quotient_jacobson (hlift : P50.LiftRad R)
    (h : P_53 (R ⧸ Ring.jacobson R)) : P_53 R := by
  intro a
  obtain ⟨e', u', r', he', hu', ha'⟩ := h (Ideal.Quotient.mk (Ring.jacobson R) a)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e'
  obtain ⟨u₀, rfl⟩ := Ideal.Quotient.mk_surjective u'
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
  obtain ⟨e, he, hex⟩ := hlift x he'
  set j : R := a - e - u₀ - (1 - e) * r * a with hj
  have hj0 : Ideal.Quotient.mk (Ring.jacobson R) j = 0 := by
    simp only [hj, map_sub, map_mul, map_one]
    rw [hex, ha', sub_self]
  refine ⟨e, u₀ + j, r, he, isUnit_of_isUnit_quotient_jacobson R ?_, ?_⟩
  · rw [map_add, hj0, add_zero]; exact hu'
  · rw [hj]; abel

/-- **T_100268** (Šter, Ex. 2.7(2)): *semiregular ⟹ weakly clean*. -/
@[dart_ring_theorem]
theorem T_100268 : P_50 R → P_53 R := fun ⟨hlift, hreg⟩ =>
  P_53_of_quotient_jacobson hlift (P_53_of_P_14 hreg)

end DartLean
