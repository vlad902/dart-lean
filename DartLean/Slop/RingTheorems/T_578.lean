module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_157.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The left half of DART `LOG_000578`: a domain has the Unique Generator Property on the left.

Given `R a = R b` (spelled elementwise, as in `P_157`), membership of `a` on the left gives
`a = r * b` and membership of `b` on the right gives `b = s * a`.

* If `a = 0` then `b = s * 0 = 0`, and `u = 1` works.
* Otherwise `a = r * s * a`, so `(r * s - 1) * a = 0` and, `R` being a domain with `a ≠ 0`,
  `r * s = 1`. Also `b ≠ 0` (else `a = r * 0 = 0`), and symmetrically `b = s * r * b` forces
  `s * r = 1`. Hence `r` is a unit with inverse `s`, and `a = r * b`. -/
theorem T_578_left : P_8 R → P_157.left R := by
  dsimp [P_8, P_157]
  intro h a b hab
  have ha : ∃ r : R, a = r * b := by
    have : a ∈ {x : R | ∃ r : R, x = r * a} := ⟨1, (one_mul a).symm⟩
    rw [hab] at this
    exact this
  have hb : ∃ s : R, b = s * a := by
    have : b ∈ {x : R | ∃ r : R, x = r * b} := ⟨1, (one_mul b).symm⟩
    rw [← hab] at this
    exact this
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  by_cases ha0 : a = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [one_mul, hs, ha0, mul_zero]
  · have hb0 : b ≠ 0 := fun hc ↦ ha0 (by rw [hr, hc, mul_zero])
    have hrs : r * s = 1 := by
      have : (r * s - 1) * a = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hs, ← hr, sub_self]
      rcases mul_eq_zero.mp this with hc | hc
      · exact sub_eq_zero.mp hc
      · exact absurd hc ha0
    have hsr : s * r = 1 := by
      have : (s * r - 1) * b = 0 := by
        rw [sub_mul, one_mul, mul_assoc, ← hr, ← hs, sub_self]
      rcases mul_eq_zero.mp this with hc | hc
      · exact sub_eq_zero.mp hc
      · exact absurd hc hb0
    exact ⟨r, ⟨⟨r, s, hrs, hsr⟩, rfl⟩, hr⟩

/-- DART `LOG_000578`: "ring is domain ===> ring is UGP ring on the left and right".

The conclusion carries DART side code `1` ("left AND right"), so it is a genuine conjunction
`P_157.left R ∧ P_157.right R` — `PROP_000157` is recorded `symmetric: false`, so the two sides are
tracked separately and neither follows formally from the other.

Both halves come from the single generic lemma `T_578_left`: the right half is `T_578_left`
instantiated at `R := Rᵐᵒᵖ` (`P_157.right R` is by definition `P_157.left Rᵐᵒᵖ`), fed by
`P_8.symmetric` (a domain's opposite is a domain). Note `P_157`'s `Def.lean` puts the *left*
sentence (`R a = R b → a = u * b`) in the `.left` slot, whereas DART's own phrasing of
`PROP_000157` is the right-handed one; because the conclusion here is the two-sided conjunction,
that bookkeeping is immaterial — both readings are asserted.

The proof is the standard "principal ideals agree ⟹
generators are associates" argument and genuinely uses `NoZeroDivisors` plus cancellation.
The degenerate `a = 0` case is handled (there `b = 0` too and `u = 1` works), and `IsDomain`'s `Nontrivial`
component is never invoked. -/
@[dart_ring_theorem]
theorem T_578 : P_8 R → P_157.left R ∧ P_157.right R := by
  intro h
  exact ⟨T_578_left h, T_578_left (R := Rᵐᵒᵖ) (P_8.symmetric h)⟩

end DartLean
