module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.Slop.Socle.VRingAnnihilatorSplit

@[expose] public section

universe u

namespace DartLean

/-! # `T_101360` — left V ∧ right ACC annihilator ⟹ compressible

**Source.** F. Hansen, *On one-sided prime ideals*, Pacific J. Math. 58 (1975) 79–85, Theorem 1:
a right V-ring with ACC on left annihilators is a finite direct sum of simple V-rings.  Mirrored
(left V, ACC on right annihilators) this is `VRingAnnihilatorSplit.exists_central_idempotent`:
every two-sided ideal is `l(f) = R(1 - f)` for a central idempotent `f`.

**Proof.**  Let `e` be idempotent and `K = R e R`.  Write `K = l(f)` with `f` central idempotent.
Then `u = 1 - f` is central, lies in `K` (`(1 - f) f = 0`) and `e u = e` (`e ∈ K`, so `e f = 0`).
The Morita step `cornerCenter_eq_centerCorner_of_mem_span` (a central `u ∈ R e R` with `e u = e`
gives `Z(eRe) = e Z(R) e`) finishes.
-/

variable {R : Type u} [Ring R]

/-- **T_101360** (side `2`/`3` as in DaRT): *left V ring ∧ ACC on right annihilators ⟹
compressible*. -/
@[dart_ring_theorem]
theorem T_101360 : P_75.left R ∧ P_89.right R → P_144 R := by
  rintro ⟨hV, h89⟩ e he
  let K : Ideal R := Submodule.span R (Set.range (e * ·))
  obtain ⟨f, hf, hfc, hmem⟩ := VRingAnnihilatorSplit.exists_central_idempotent hV h89 (P := K)
    fun a ha r => mul_mem_span_range ha r
  have hu : (1 - f) ∈ Set.center R := Semigroup.mem_center_iff.mpr fun y => by
    rw [mul_sub, sub_mul, mul_one, one_mul, hfc]
  have heK : e ∈ K := Submodule.subset_span ⟨1, mul_one e⟩
  have hef : e * f = 0 := (hmem e).mp heK
  refine cornerCenter_eq_centerCorner_of_mem_span he hu (by rw [mul_sub, mul_one, hef, sub_zero])
    ((hmem _).mpr ?_)
  rw [sub_mul, one_mul, hf.eq, sub_self]

/-- The side-swapped mirror of `T_101360`. -/
theorem T_101360_right : P_75.right R ∧ P_89.left R → P_144 R := by
  rintro ⟨hV, h89⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_144).mpr
    (T_101360 ⟨hV, (RingProperty.left_iff_right_op R).mp h89⟩)

end DartLean
