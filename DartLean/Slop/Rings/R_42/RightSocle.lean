module

public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.Rings.R_42.Def

@[expose] public section

namespace DartLean

/-! # The right socle of Lam's ring `RING_000042`

In Lam's model `R = k⟦x⟧ ⊕ k⟦x⟧·y` the right action on `k⟦x⟧·y` is through
`c + dy ↦ c(0)`, so `(b y)·(c + dy) = c(0)·b y`: the right submodules of `k⟦x⟧·y` are exactly
its `k`-subspaces, every line `k·by` (`b ≠ 0`) is a minimal right ideal, and no minimal right
ideal meets the rest of the ring.  Hence the **right socle is all of `k⟦x⟧·y`**
(`R_42.socle_op_eq_opTail`). -/

namespace R_42

variable {k : Type u} [Field k]

/-- **The right ideal `k⟦x⟧·y`**, presented as a left ideal of `(Lam k)ᵐᵒᵖ`: the elements with
vanishing `k⟦x⟧`-part.  It is a right ideal because `(a + by)(c + dy)` has `k⟦x⟧`-part `ac`. -/
def opTail (k : Type u) [Field k] : Ideal (Lam k)ᵐᵒᵖ where
  carrier := {z | TrivSqZeroExt.fst z.unop = 0}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw
    change TrivSqZeroExt.fst (z.unop + w.unop) = 0
    rw [TrivSqZeroExt.fst_add, hz, hw, add_zero]
  smul_mem' := by
    intro c z hz
    change TrivSqZeroExt.fst (z.unop * c.unop) = 0
    rw [TrivSqZeroExt.fst_mul, hz, zero_mul]

@[simp] theorem mem_opTail {z : (Lam k)ᵐᵒᵖ} :
    z ∈ opTail k ↔ TrivSqZeroExt.fst z.unop = 0 := Iff.rfl

/-- `(b y)·(c + dy) = c(0)·b y`. -/
theorem pair_zero_mul (b c d : PowerSeries k) :
    pair 0 b * pair c d = pair 0 (b * eps k c) := by
  rw [pair_mul]
  simp

/-- **Every line `k·by` is a minimal right ideal** (`b ≠ 0`): in `(Lam k)ᵐᵒᵖ`, `span {op (by)}`
is an atom.  This is DaRT's reason, for every `b` rather than only `b = xⁿ`. -/
theorem isAtom_span_op_pair_zero {b : PowerSeries k} (hb : b ≠ 0) :
    IsAtom (Ideal.span ({MulOpposite.op (pair 0 b)} : Set (Lam k)ᵐᵒᵖ)) := by
  have hne : MulOpposite.op (pair (0 : PowerSeries k) b) ≠ 0 := by
    intro h
    exact hb (pair_eq_zero_iff.mp (MulOpposite.op_injective h)).2
  refine isAtom_span_singleton hne fun z hz hz0 => ?_
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hz
  set β : k := PowerSeries.constantCoeff (MulOpposite.unop a).fst with hβ
  have hzeq : z = MulOpposite.op (pair 0 (b * PowerSeries.C β)) := by
    rw [← ha, smul_eq_mul, ← MulOpposite.op_unop a, ← MulOpposite.op_mul,
      ← pair_fst_snd (MulOpposite.unop a), pair_zero_mul, eps_apply]
  have hβne : β ≠ 0 := by
    intro h0
    exact hz0 (by rw [hzeq, h0, map_zero, mul_zero, pair_zero, MulOpposite.op_zero])
  refine Submodule.mem_span_singleton.2 ⟨MulOpposite.op (pair (PowerSeries.C β⁻¹) 0), ?_⟩
  rw [smul_eq_mul, hzeq, ← MulOpposite.op_mul, pair_zero_mul, eps_apply,
    PowerSeries.constantCoeff_C, mul_assoc, ← map_mul, mul_inv_cancel₀ hβne, map_one, mul_one]

/-- `k⟦x⟧·y` is contained in the right socle: each of its nonzero elements spans a minimal right
ideal. -/
theorem opTail_le_socle : opTail k ≤ Ring.socle ((Lam k)ᵐᵒᵖ) := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · exact Submodule.zero_mem _
  have hzeq : z = MulOpposite.op (pair 0 (TrivSqZeroExt.snd z.unop).val) :=
    MulOpposite.unop_injective (TrivSqZeroExt.ext (mem_opTail.mp hz) rfl)
  have hbne : (TrivSqZeroExt.snd z.unop).val ≠ 0 := by
    intro h0
    exact hz0 (by rw [hzeq, h0, pair_zero, MulOpposite.op_zero])
  have hatom : IsAtom (Ideal.span ({z} : Set (Lam k)ᵐᵒᵖ)) := by
    rw [hzeq]; exact isAtom_span_op_pair_zero hbne
  refine (TauCeti.le_socle (m := Ideal.span ({z} : Set (Lam k)ᵐᵒᵖ)) ?_) (Ideal.subset_span rfl)
  exact isSimpleModule_iff_isAtom.mpr hatom

/-- The right socle is contained in `k⟦x⟧·y`: a minimal right ideal `I` containing some
`a + by` with `a ≠ 0` also contains `(a + by)·y = a y ≠ 0`, which lies in `k⟦x⟧·y`, so
`I ⊓ k⟦x⟧·y ≠ ⊥` and minimality forces `I ≤ k⟦x⟧·y`. -/
theorem socle_le_opTail : Ring.socle ((Lam k)ᵐᵒᵖ) ≤ opTail k := by
  rw [socle_eq_sSup_atoms]
  refine sSup_le fun I hI => ?_
  rcases hI.le_iff.mp (inf_le_left : I ⊓ opTail k ≤ I) with hbot | heq
  · intro z hz
    have hmem : MulOpposite.op (pair 0 (TrivSqZeroExt.fst z.unop)) ∈ I ⊓ opTail k := by
      refine ⟨?_, rfl⟩
      have := I.smul_mem (MulOpposite.op (yElt k)) hz
      rwa [smul_eq_mul, ← MulOpposite.op_unop z, ← MulOpposite.op_mul,
        ← pair_fst_snd z.unop, yElt, pair_mul, mul_zero, mul_one, eps_apply,
        map_zero, map_zero, mul_zero, add_zero] at this
    rw [hbot, Submodule.mem_bot] at hmem
    have := (pair_eq_zero_iff.mp (MulOpposite.op_injective hmem)).2
    exact this
  · exact heq.ge.trans inf_le_right

/-- **The right socle of Lam's ring is exactly `k⟦x⟧·y`.** -/
theorem socle_op_eq_opTail : Ring.socle ((Lam k)ᵐᵒᵖ) = opTail k :=
  le_antisymm socle_le_opTail opTail_le_socle

end R_42

end DartLean
