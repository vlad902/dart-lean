module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_170.Def

@[expose] public section

namespace DartLean

/-- **`e_72` is a full idempotent of `R_72`**: `1 - e_72 = x * e_72 * y` for
`x = e72 0 0 1 0 0 0 0 0 0`, `y = e72 0 1 0 0 0 0 0 0 0`, so `1 ∈ TwoSidedIdeal.span {e_72}`. -/
theorem e_72_full : TwoSidedIdeal.span ({e_72} : Set R_72) = ⊤ := by
  refine TwoSidedIdeal.eq_top _ ?_
  have hx : (e72 0 0 1 0 0 0 0 0 0 : R_72) * e_72 * e72 0 1 0 0 0 0 0 0 0
      = e72 0 0 0 1 0 0 0 0 0 := by
    change e72 0 0 1 0 0 0 0 0 0 * e72 1 0 0 0 0 0 1 0 0 * e72 0 1 0 0 0 0 0 0 0
        = e72 0 0 0 1 0 0 0 0 0
    rw [e72_mul_e72, e72_mul_e72]
    norm_num
  have h1 : (1 : R_72) = e_72 + e72 0 0 0 1 0 0 0 0 0 := by
    rw [e72_one]
    change e72 1 0 0 1 0 0 1 0 0 = e72 1 0 0 0 0 0 1 0 0 + e72 0 0 0 1 0 0 0 0 0
    rw [e72_add]
    norm_num
  rw [h1, ← hx]
  refine TwoSidedIdeal.add_mem _ (TwoSidedIdeal.subset_span rfl) ?_
  exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
    (TwoSidedIdeal.subset_span rfl))

/-- `RINGRELATION_000020`: `RING_000170` (basic ring of Nakayama's QF ring) `FULL_CORNER_OF`
`RING_000072` (Nakayama's quasi-Frobenius ring that isn't Frobenius): `R_170` is *literally*
`e_72_isIdempotentElem.Corner`, and `e_72` is full (`e_72_full`). -/
@[dart_ring_rel]
theorem RR_20 : FullCornerOf R_170 R_72 :=
  ⟨e_72, e_72_isIdempotentElem, e_72_full, ⟨RingEquiv.refl _⟩⟩

end DartLean
