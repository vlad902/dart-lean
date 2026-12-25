module

public import DartLean.Slop.Rings.R_229.Def
public import DartLean.Slop.Rings.R_228.DorrohCoord
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

/-! # Subsets of `RING_000229`

The units, idempotents and zero divisors are described on the sequences `R_229.seqEquiv x`.  The
socle is the ideal `⊕ ℚ`: each `ℚ · eᵢ` is a minimal ideal, and a minimal ideal containing `x`
with `x i ≠ 0` is `ℚ · eᵢ`. -/

namespace DartLean

open R_221

/-- The units of `R_229` are the `(r, v)` such that the sequence `r + v` has no zero entry and the
entries of `r` are `±1`. -/
@[dart_ring_fact]
theorem R_229_units_eq : units R_229 =
    {x | (∀ i, (R_229.seqEquiv x).val i ≠ 0) ∧ ∀ i, x.fst.val i = 1 ∨ x.fst.val i = -1} := by
  ext x
  refine ⟨fun hx => ⟨fun i => (IsUnit.map (DorrohExt.ev (D := ℚ) i) hx).ne_zero,
    fun i => Int.isUnit_iff.mp (IsUnit.map (ev i) (IsUnit.map (DorrohExt.fst (D := ℚ)) hx))⟩, ?_⟩
  rintro ⟨h0, h1⟩
  obtain ⟨N, hN⟩ := DorrohExt.exists_tail (D := ℚ) x
  refine IsUnit.of_mul_eq_one (DorrohExt.glue N (fun i => (DorrohExt.ev (D := ℚ) i x)⁻¹)
    (DorrohExt.fst (D := ℚ) x)) (DorrohExt.ext_ev (D := ℚ) fun i => ?_)
  have h1' : DorrohExt.cst ℚ i (DorrohExt.fst (D := ℚ) x) = 1 ∨
      DorrohExt.cst ℚ i (DorrohExt.fst (D := ℚ) x) = -1 :=
    (h1 i).imp (fun h => (congrArg Int.cast h).trans Int.cast_one)
      fun h => (congrArg Int.cast h).trans (by norm_num)
  rw [map_mul, map_one, DorrohExt.ev_glue]
  split_ifs with hi
  · exact mul_inv_cancel₀ (h0 i)
  · rw [hN i (by omega)]
    rcases h1' with h | h <;> rw [h] <;> norm_num

/-- The idempotents of `R_229` are the sequences with every entry `0` or `1`. -/
@[dart_ring_fact]
theorem R_229_idempotents_eq : idempotents R_229 =
    {x | ∀ i, (R_229.seqEquiv x).val i = 0 ∨ (R_229.seqEquiv x).val i = 1} :=
  DorrohExt.idempotents_eq (D := ℚ)

/-- The zero divisors of `R_229` are the sequences with some entry `0`. -/
@[dart_ring_fact]
theorem R_229_zeroDivisors_eq : zeroDivisors R_229 =
    {x | ∃ i, (R_229.seqEquiv x).val i = 0} :=
  DorrohExt.zeroDivisors_eq (D := ℚ)

theorem R_229.single_mem_span {x : R_229} {i : ℕ} (hi : DorrohExt.ev (D := ℚ) i x ≠ 0) (q : ℚ) :
    (DorrohExt.single i q : R_229) ∈ Ideal.span {x} := by
  refine Ideal.mem_span_singleton'.mpr ⟨DorrohExt.single i (q / DorrohExt.ev (D := ℚ) i x), ?_⟩
  rw [mul_comm, DorrohExt.mul_single, mul_div_cancel₀ _ hi]

theorem R_229.isAtom_span_single (i : ℕ) :
    IsAtom (Ideal.span {(DorrohExt.single i 1 : R_229)}) := by
  refine isAtom_span_singleton_of_regenerates
    (DorrohExt.single_eq_zero_iff.not.mpr one_ne_zero) fun z hz hz0 => ?_
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  refine R_229.single_mem_span ?_ 1
  rw [DorrohExt.mul_single, mul_one] at hz0 ⊢
  rw [DorrohExt.ev_single, ite_eq_left rfl]
  exact DorrohExt.single_eq_zero_iff.not.mp hz0

/-- The socle of `R_229` is the ideal `⊕ ℚ`, i.e. the kernel of the projection onto `R_221`. -/
theorem R_229.socle_eq_ker : Ring.socle R_229 = RingHom.ker (DorrohExt.fst (D := ℚ)) := by
  rw [socle_eq_sSup_atoms]
  refine le_antisymm (sSup_le fun p hp => ?_) fun x hx => ?_
  · obtain ⟨y, hyp, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp.1
    obtain ⟨i, hi⟩ := DorrohExt.exists_ev_ne_zero (D := ℚ) hy0
    have hle : Ideal.span {(DorrohExt.single i 1 : R_229)} ≤ p :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyp) (R_229.single_mem_span hi 1)))
    rw [← (hp.le_iff.mp hle).resolve_left (R_229.isAtom_span_single i).1, Ideal.span_le,
      Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr rfl
  · have hx' : x = ∑ i ∈ x.snd.support, DorrohExt.single i (x.snd i) := by
      refine DorrohExt.ext_ev (D := ℚ) fun i => ?_
      have h0 : x.fst = 0 := hx
      rw [map_sum]
      simp only [DorrohExt.ev_single, Finset.sum_ite_eq', Finsupp.mem_support_iff]
      rw [DorrohExt.ev_apply, h0]
      split_ifs with h
      · exact zero_add _
      · rw [not_not.mp h]; exact zero_add _
    rw [hx']
    refine Submodule.sum_mem _ fun i _ =>
      (le_sSup (R_229.isAtom_span_single i) : _ ≤ sSup {p : Ideal R_229 | IsAtom p})
        (R_229.single_mem_span ?_ _)
    rw [DorrohExt.ev_single, ite_eq_left rfl]
    exact one_ne_zero

/-- The left socle of `R_229` is the ideal `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_229_socle_eq :
    (Ring.socle R_229 : Set R_229) = Set.range (Unitization.inr : (ℕ →₀ ℚ) → R_229) := by
  rw [R_229.socle_eq_ker]
  ext x
  exact ⟨fun h => ⟨x.snd, Unitization.ext (Eq.symm h) rfl⟩, by rintro ⟨v, rfl⟩; rfl⟩

/-- The right socle of `R_229` is the ideal `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_229_socle_op_eq : (Ring.socle R_229ᵐᵒᵖ : Set R_229ᵐᵒᵖ) =
    MulOpposite.op '' Set.range (Unitization.inr : (ℕ →₀ ℚ) → R_229) :=
  coe_socle_op_eq _ R_229_socle_eq

end DartLean
