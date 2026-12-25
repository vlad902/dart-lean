module

public import DartLean.Slop.Rings.R_230.Ultra
public import DartLean.Ring
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- The units: no zero entry, and almost all entries `±1`. -/
@[dart_ring_fact]
theorem R_230_units_eq :
    units R_230 = {x | (∀ i, x.val i ≠ 0) ∧ {i | ¬ (x.val i = 1 ∨ x.val i = -1)}.Finite} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy : ∀ i, x.val i * y.val i = 1 := fun i => congrFun (congrArg Subtype.val hy) i
    refine ⟨fun i h => by simpa [h] using hxy i,
      (x.property.union y.property).subset fun i hi => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h
    have h1 : a * b = 1 := by
      have := hxy i
      rw [← ha, ← hb, eq_intCast, eq_intCast] at this
      exact_mod_cast this
    refine hi ?_
    rw [← ha]
    rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one b h1) with rfl | rfl <;> simp
  · rintro ⟨h0, hfin⟩
    refine isUnit_iff_exists_inv.mpr
      ⟨⟨fun i => (x.val i)⁻¹, R_230.mem_of_finite hfin fun i hi => ?_⟩,
        Subtype.ext (funext fun i => mul_inv_cancel₀ (h0 i))⟩
    rcases not_not.mp hi with h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by norm_num⟩

/-- The idempotents are the `0/1` sequences. -/
@[dart_ring_fact]
theorem R_230_idempotents_eq :
    idempotents R_230 = {x : R_230 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun _ => isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- The zero divisors are the sequences with a zero entry. -/
@[dart_ring_fact]
theorem R_230_zeroDivisors_eq : zeroDivisors R_230 = {x | ∃ i, x.val i = 0} := by
  ext x
  constructor
  · intro hx
    by_contra h
    refine hx (mem_nonZeroDivisors_iff_right.mpr fun y hy => Subtype.ext (funext fun i => ?_))
    exact (mul_eq_zero.mp (congrFun (congrArg Subtype.val hy) i)).resolve_right fun hi => h ⟨i, hi⟩
  · rintro ⟨i, hi⟩ hx
    have h := mem_nonZeroDivisors_iff_right.mp hx ⟨Pi.single i 1, R_230.single_mem i 1⟩
      (Subtype.ext (funext fun j => ?_))
    · simpa using congrFun (congrArg Subtype.val h) i
    · change (Pi.single i 1 : ℕ → ℚ) j * x.val j = 0
      by_cases hj : j = i
      · rw [hj, hi, mul_zero]
      · rw [Pi.single_eq_of_ne hj, zero_mul]

/-- The socle is `⊕ ℚ`, the finitely supported sequences. -/
@[dart_ring_fact]
theorem R_230_socle_eq : Ring.socle R_230 = SubringPiSocle.finsupp R_230.subring :=
  SubringPiSocle.socle_eq R_230.single_mem

/-- The right socle is `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_230_socle_op_eq :
    (Ring.socle R_230ᵐᵒᵖ : Set R_230ᵐᵒᵖ) =
      MulOpposite.op '' (SubringPiSocle.finsupp R_230.subring : Set R_230.subring) :=
  coe_socle_op_eq _ (congrArg SetLike.coe R_230_socle_eq)

end DartLean
