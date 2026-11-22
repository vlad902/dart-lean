module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.RingProperties.P_12.Def
public import DartLean.Slop.RingProperties.P_16.VonNeumannRegular
public import DartLean.Slop.RingTheorems.T_100189

@[expose] public section

universe u

namespace DartLean

/-! # `T_100339` — fully semiprime one-sided duo rings are strongly regular

**Source of the entry:** R. C. Courter, *Fully idempotent rings have regular centroids*, Proc.
Amer. Math. Soc. **43** (1974) 293–296, **Theorem 1.6** (a fully idempotent duo ring is von
Neumann regular).  **Citation** (`T_100339/CITE_2.yaml`): the generalization is Y. C. Jeon,
N. K. Kim and Y. Lee, *On fully idempotent rings*, Bull. Korean Math. Soc. **47** (2010) 715–726,
**Proposition 2.7**.

**Generalization.**  Only one duo side is needed and the conclusion is strong regularity
(`PROP_000012`, regular ∧ reduced).  Proof (left duo): `a r ∈ R a`, so `R a²` is a two-sided
ideal containing every `a r a`; full semiprimeness (`factorSemiprime_of_P_16`) gives
`a = x a²`, which makes `R` reduced, and then `b = a - a x a` satisfies `b a = 0`, hence
`b² = 0`, `b = 0`.  The right-duo case is the mirror.  Conversely a strongly regular ring is
fully semiprime and duo on both sides, so for one-sided duo rings `P_16 ⟺ P_12`
(`T_100339_iff`). -/

variable {R : Type u} [Ring R]

namespace FullySemiprimeDuo

/-- A fully semiprime left duo ring satisfies `a ∈ R a²` for every `a`. -/
theorem exists_mul_sq_eq (h16 : P_16 R) (hduo : P_84.left R) (a : R) :
    ∃ x : R, x * (a * a) = a := by
  let I : Ideal R := Ideal.span {a * a}
  have : I.IsTwoSided := ⟨fun {y} b hy => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨r₁, hr₁⟩ := DuoDistributive.exists_mul_eq_of_duo hduo a b
    obtain ⟨r₂, hr₂⟩ := DuoDistributive.exists_mul_eq_of_duo hduo a r₁
    refine Ideal.mem_span_singleton'.mpr ⟨z * r₂, ?_⟩
    rw [mul_assoc, mul_assoc, mul_assoc, ← hr₁, ← mul_assoc a r₁, ← hr₂, mul_assoc]⟩
  refine Ideal.mem_span_singleton'.mp (factorSemiprime_of_P_16 h16 I inferInstance a fun r => ?_)
  obtain ⟨r', hr'⟩ := DuoDistributive.exists_mul_eq_of_duo hduo a r
  exact Ideal.mem_span_singleton'.mpr ⟨r', by rw [← mul_assoc, hr']⟩

/-- If every element satisfies `a ∈ R a²`, the ring is strongly regular. -/
theorem P_12_of_forall_exists (h : ∀ a : R, ∃ x : R, x * (a * a) = a) : P_12 R := by
  have hred : IsReduced R := DuoDistributive.isReduced_of_sq fun a ha => by
    obtain ⟨x, hx⟩ := h a
    rw [← hx, ha, mul_zero]
  refine ⟨fun a => ?_, hred⟩
  obtain ⟨x, hx⟩ := h a
  refine ⟨x, ?_⟩
  set b := a - a * x * a with hb
  have hba : b * a = 0 := by
    rw [hb, sub_mul, mul_assoc (a * x), mul_assoc a x, hx, sub_self]
  have hab : a * b = 0 := by
    refine hred.eq_zero _ ⟨2, ?_⟩
    rw [sq, mul_assoc, ← mul_assoc b, hba, zero_mul, mul_zero]
  have hbb : b * b = 0 := by
    rw [hb, mul_sub, ← hb, ← mul_assoc, ← mul_assoc, hba, zero_mul, zero_mul, sub_zero]
  have : b = 0 := hred.eq_zero _ ⟨2, by rw [sq, hbb]⟩
  exact sub_eq_zero.mp this

end FullySemiprimeDuo

open FullySemiprimeDuo in
/-- **T_100339, generalized (`T_100339/LOG.yaml`)**: a fully semiprime (`PROP_000016`) ring that is
duo on one side (`PROP_000084`, left or right) is strongly regular (`PROP_000012`). -/
@[dart_ring_theorem]
theorem T_100339 :
    P_16 R ∧ (P_84.left R ∨ P_84.right R) → P_12 R :=
  fun ⟨h16, hduo⟩ => by
  rcases hduo with hduo | hduo
  · exact P_12_of_forall_exists (exists_mul_sq_eq h16 hduo)
  · refine (SymmetricRingProperty.symmetric_iff' R P_12).mpr
      (P_12_of_forall_exists (exists_mul_sq_eq (R := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_16).mp h16) hduo))

/-- For a one-sided duo ring, fully semiprime (`PROP_000016`) ⟺ strongly regular
(`PROP_000012`). -/
theorem T_100339_iff (hduo : P_84.left R ∨ P_84.right R) : P_16 R ↔ P_12 R :=
  ⟨fun h16 => T_100339 ⟨h16, hduo⟩, fun h12 => P_16_of_vonNeumannRegular h12.1⟩

/-- **T_100339** (Courter, Thm 1.6): a fully semiprime (`PROP_000016`) duo ring (`PROP_000084`, both
sides) is von Neumann regular (`PROP_000014`). -/
theorem T_100339_of_P_84 (h16 : P_16 R) (hl : P_84.left R) (_hr : P_84.right R) : P_14 R :=
  (T_100339 ⟨h16, (Or.inl hl)⟩).1

end DartLean
