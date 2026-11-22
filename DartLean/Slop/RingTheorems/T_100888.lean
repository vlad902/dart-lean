module

public import DartLean.Slop.RingTheorems.T_100735
public import DartLean.Slop.RingTheorems.T_100855

@[expose] public section

universe u

namespace DartLean

/-! # `T_100888` — `I₀` ∧ McCoy (left or right) ⟹ stably finite

**Proof.**  Elementary, no literature source (DaRT's publications and the held `I₀`/McCoy papers
were searched).  Let `R` be `I₀` and McCoy on some side, `T = R ⧸ J(R)`.
1. *(T_100735 step 1, `T100735.peirce_mem_jacobson`.)*  `e R (1 - e) ⊆ J` for every idempotent `e`
   of `R`, so `ē` is central in `T`.
2. *`T` has no nonzero square-zero elements.*  If `x̄² = 0`, `x ∉ J`, `I₀` gives a nonzero
   idempotent `g = s x`; `ḡ` is central, so `ḡ = ḡ² = ḡ s̄ x̄ = s̄ (ḡ x̄) = 0`
   (`ḡ x̄ = s̄ x̄² = 0`), and an idempotent in `J` is `0`.
3. Hence idempotents of `T` are central, and `I₀` makes every nonzero `x̄` have `r̄ x̄` a nonzero
   idempotent: `T` has property `T100855.Q`, so `T` is stably finite (`T100855.mul_eq_one_comm`,
   the engine of T_100855), and stable finiteness lifts from `R ⧸ J` to `R`.
-/

namespace T100888

open T100855

variable {R : Type u} [Ring R]

/-- **Step 1 + 2**: `R ⧸ J(R)` has no nonzero square-zero elements. -/
theorem eq_zero_of_sq (hmc : P_156.left R ∨ P_156.right R) (h48 : P_48 R)
    (w : R ⧸ Ring.jacobson R) (hw : w * w = 0) : w = 0 := by
  set π := Ideal.Quotient.mk (Ring.jacobson R)
  -- idempotents of `R` are central modulo `J`
  have hcent : ∀ e : R, IsIdempotentElem e → ∀ y, π e * y = y * π e := by
    intro e he y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : π (e * r * (1 - e)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (T100735.peirce_mem_jacobson hmc h48 he r)
    have h2 : π ((1 - e) * r * (1 - (1 - e))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (T100735.peirce_mem_jacobson hmc h48 he.one_sub r)
    rw [sub_sub_cancel] at h2
    have h3 : π (e * r - r * e) = π (e * r * (1 - e)) - π ((1 - e) * r * e) := by
      rw [← map_sub]; congr 1
      noncomm_ring
    rw [h1, h2, sub_zero, map_sub, sub_eq_zero] at h3
    simpa only [map_mul] using h3
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [Ideal.Quotient.eq_zero_iff_mem]
  by_contra hxJ
  obtain ⟨s, hg, hg0⟩ := exists_idempotent h48 hxJ
  apply hg0
  apply eq_zero_of_mem_jacobson hg
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change π (s * x) = 0
  have hgx : π (s * x) * π x = 0 := by rw [map_mul, mul_assoc, hw, mul_zero]
  calc π (s * x) = π (s * x) * π (s * x) := by rw [← map_mul, hg.eq]
    _ = π (s * x) * π s * π x := by rw [mul_assoc, ← map_mul π s x]
    _ = π s * (π (s * x) * π x) := by rw [hcent _ hg (π s), mul_assoc]
    _ = 0 := by rw [hgx, mul_zero]

/-- **Step 3**: `R ⧸ J(R)` has property `Q` (as in T_100855, from step 2). -/
theorem Q_quotient_jacobson (hmc : P_156.left R ∨ P_156.right R) (h48 : P_48 R) :
    Q (R ⧸ Ring.jacobson R) := by
  have hsq := eq_zero_of_sq hmc h48
  constructor
  · intro e he x
    have hze : (e * x - e * x * e) * e = 0 := by
      rw [sub_mul, mul_assoc (e * x) e e, he.eq, sub_self]
    have hew : e * (x * e - e * x * e) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, he.eq, sub_self]
    have h1 : e * x - e * x * e = 0 := by
      apply hsq
      calc (e * x - e * x * e) * (e * x - e * x * e)
          = (e * x - e * x * e) * e * x - (e * x - e * x * e) * e * x * e := by noncomm_ring
        _ = 0 := by rw [hze]; simp
    have h2 : x * e - e * x * e = 0 := by
      apply hsq
      calc (x * e - e * x * e) * (x * e - e * x * e)
          = (x - e * x) * (e * (x * e - e * x * e)) := by noncomm_ring
        _ = 0 := by rw [hew, mul_zero]
    rw [sub_eq_zero] at h1 h2
    rw [h1, h2]
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxJ : x ∉ Ring.jacobson R := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    obtain ⟨r, hr, hr0⟩ := exists_idempotent h48 hxJ
    refine ⟨Ideal.Quotient.mk _ r, by rw [← map_mul]; exact hr.map _, ?_⟩
    rw [← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => hr0 (eq_zero_of_mem_jacobson hr h)

end T100888

open T100855 T100888

/-- **T_100888** (`T_100888/LOG.yaml`, `0:48 ∧ 4:156 ⟹ 0:42`): *an `I₀` ring that is McCoy on the
left or on the right is stably finite.* -/
@[dart_ring_theorem]
theorem T_100888 {R : Type u} [Ring R] :
    P_48 R ∧ (P_156.left R ∨ P_156.right R) → P_42 R := by
  rintro ⟨h48, hmc⟩
  have hQ := T100888.Q_quotient_jacobson hmc h48
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ⟨Ring.jacobson R, inferInstance,
    Ring.jacobson_le_of_isMaximal M, ⟨fun n => ⟨fun {A B} h => ?_⟩⟩⟩
  exact mul_eq_one_comm n _ hQ A B h

end DartLean
