module

public import DartLean.Slop.Socle.SocleSimpleCells
public import DartLean.RingProperties.P_35.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101085` — reversible ∧ nonzero left socle ⟹ nonzero right socle

Together: in a reversible ring the left socle is nonzero iff the right socle is (`T_101085_iff`).

**Proof** (this project's own; a search of the held reversible-ring and socle literature found
no source).  Let `R` be reversible (`ab = 0 ⟺ ba = 0`) and `Rx` a minimal left
ideal.  Then `M := l(x) = r(x)` is a two-sided ideal and `Rx ≅ R/M`, so `M` is a maximal left ideal.
For `xr ≠ 0`: `rx ≠ 0`, so minimality of `Rx` gives `t` with `trx = x`, i.e. `1 - tr ∈ M`.  Then
`t ∉ M` (else `tr ∈ M` and `1 ∈ M`), so likewise `1 - t't ∈ M` for some `t'`.  Working modulo the
two-sided ideal `M`, `t' ≡ t'tr ≡ r`, hence `rt ≡ t't ≡ 1`, i.e. `x r t = x`.  So every nonzero
element of `xR` generates `xR`: `xR` is a minimal right ideal and the right socle is nonzero.

Weaker hypotheses do not suffice: semicommutative and left or right duo each clash with the DaRT
table. -/

namespace ReversibleSocle

variable {R : Type u} [Ring R]

/-- Core elementwise step: in a reversible ring, if `Rx` is minimal (`r x ≠ 0 ⟹ x ∈ R r x`), then
every `x r ≠ 0` satisfies `x ∈ x r R`. -/
theorem exists_mul_mul_eq (hrev : P_35 R) {x : R}
    (hmin : ∀ r : R, r * x ≠ 0 → ∃ t : R, t * (r * x) = x) {r : R} (hr : x * r ≠ 0) :
    ∃ s : R, x * r * s = x := by
  have hM : ∀ a : R, a * x = 0 ↔ x * a = 0 := fun a => ⟨hrev _ _, hrev _ _⟩
  have hrx : r * x ≠ 0 := fun h => hr ((hM r).mp h)
  obtain ⟨t, ht⟩ := hmin r hrx
  -- `1 - t r ∈ M`
  have h1 : (1 - t * r) * x = 0 := by rw [sub_mul, one_mul, mul_assoc, ht, sub_self]
  have htx : t * x ≠ 0 := by
    intro h0
    have h2 : x * t = 0 := (hM t).mp h0
    have : x * (t * r) = 0 := by rw [← mul_assoc, h2, zero_mul]
    have h3 : (t * r) * x = 0 := (hM _).mpr this
    have hx : x = 0 := by
      have := h1; rw [sub_mul, one_mul, h3, sub_zero] at this; exact this
    simp [hx] at hr
  obtain ⟨t', ht'⟩ := hmin t htx
  -- `1 - t' t ∈ M`
  have h4 : (1 - t' * t) * x = 0 := by rw [sub_mul, one_mul, mul_assoc, ht', sub_self]
  refine ⟨t, ?_⟩
  -- `x (r t - 1) = 0`, since `r t - 1 = (r - t') t - (1 - t' t)` and `r - t' ∈ M`.
  have h5 : x * (1 - t * r) = 0 := (hM _).mp h1
  have h6 : x * (1 - t' * t) = 0 := (hM _).mp h4
  -- `t' - r = t' (1 - t r) - (1 - t' t) r ∈ M`
  have h7 : x * (t' - r) = 0 := by
    have e : t' - r = t' * (1 - t * r) - (1 - t' * t) * r := by noncomm_ring
    have ha : (t' * (1 - t * r)) * x = 0 := by rw [mul_assoc, h1, mul_zero]
    have hb : x * ((1 - t' * t) * r) = 0 := by rw [← mul_assoc, h6, zero_mul]
    rw [e, mul_sub, (hM _).mp ha, hb, sub_zero]
  have e2 : r * t - 1 = -((t' - r) * t) - (1 - t' * t) := by noncomm_ring
  have h8 : x * (r * t - 1) = 0 := by
    rw [e2, mul_sub, mul_neg, ← mul_assoc, h7, zero_mul, h6, neg_zero, sub_zero]
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h8
  exact h8

/-- A nonzero left socle contains `Rx` with `x ≠ 0` and `R x` minimal. -/
theorem exists_minimal_of_socle_ne_bot (hsoc : Ring.socle R ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ ∀ r : R, r * x ≠ 0 → ∃ t : R, t * (r * x) = x := by
  obtain ⟨W, hW⟩ : ∃ W : Ideal R, IsAtom W := by
    by_contra h
    push Not at h
    apply hsoc
    have : {p : Ideal R | IsAtom p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    rw [socle_eq_sSup_atoms, this, sSup_empty]
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1
  have hWx : W = Ideal.span {x} := by
    refine ((hW.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hxW)).resolve_left ?_).symm
    simpa [Ideal.span_singleton_eq_bot] using hx0
  refine ⟨x, hx0, fun r hr => ?_⟩
  have hrW : r * x ∈ W := W.mul_mem_left r hxW
  have hspan : Ideal.span {r * x} = W := by
    refine (hW.le_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hrW)).resolve_left ?_
    simpa [Ideal.span_singleton_eq_bot] using hr
  have : x ∈ Ideal.span {r * x} := hspan ▸ hxW
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp this
  exact ⟨t, ht⟩

/-- **Reversible ∧ nonzero left socle ⟹ nonzero right socle.** -/
theorem socle_op_ne_bot (hrev : P_35 R) (hsoc : Ring.socle R ≠ ⊥) : Ring.socle Rᵐᵒᵖ ≠ ⊥ := by
  obtain ⟨x, hx0, hmin⟩ := exists_minimal_of_socle_ne_bot hsoc
  have hatom : IsAtom (Ideal.span ({op x} : Set Rᵐᵒᵖ)) := by
    refine isAtom_span_singleton (by simpa using hx0) fun y hy hy0 => ?_
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hr : x * unop a ≠ 0 := fun h => hy0 (by
      apply unop_injective; simpa using h)
    obtain ⟨s, hs⟩ := exists_mul_mul_eq hrev hmin hr
    refine Ideal.mem_span_singleton'.mpr ⟨op s, ?_⟩
    apply unop_injective
    simpa [mul_assoc] using hs
  exact P_100_of_isAtom hatom

end ReversibleSocle

variable {R : Type u} [Ring R]

/-- **T_101085** (DaRT side codes `0:35 ∧ 2:100 ⟹ 3:100`): a reversible ring with nonzero left socle
has nonzero right socle. -/
@[dart_ring_theorem]
theorem T_101085 : P_35 R ∧ P_100.left R → P_100.right R := fun ⟨hrev, hsoc⟩ =>
  ReversibleSocle.socle_op_ne_bot hrev hsoc

/-- **T_101085, mirror** (`0:35 ∧ 3:100 ⟹ 2:100`, T_101086): a reversible ring with nonzero right socle
has nonzero left socle. -/
theorem T_101085_mirror : P_35 R ∧ P_100.right R → P_100.left R := fun ⟨hrev, hsoc⟩ => by
  have h := ReversibleSocle.socle_op_ne_bot (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_35).mp hrev) hsoc
  exact P_100.well_defined (RingEquiv.opOp R).symm h

/-- In a reversible ring the left socle is nonzero iff the right socle is. -/
theorem T_101085_iff (hrev : P_35 R) : P_100.left R ↔ P_100.right R :=
  ⟨fun h => T_101085 ⟨hrev, h⟩, fun h => T_101085_mirror ⟨hrev, h⟩⟩

end DartLean
