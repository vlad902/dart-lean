module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100736` — semicommutative ∧ nonzero socle ⟹ IBN

**Proof.**  Elementary, no literature source (DaRT's publications were searched).
Let `R x` be a minimal left ideal and `m = l.ann(x)`.  If `a x = 0` then `a r x = 0` for every `r`
(semicommutative), so `m` is a two-sided ideal.  For `a ∉ m`, `R a x = R x` by minimality, so
`b a x = x` for some `b`, i.e. `b a ≡ 1 (mod m)`.  So every nonzero element of `R / m` has a left
inverse, and `R / m` is a division ring.  IBN pulls back along the quotient map
(`invariantBasisNumber_of_ringHom`).  For a minimal right ideal apply this to `Rᵐᵒᵖ`.
-/

namespace T100736

variable {R : Type u} [Ring R]

/-- A nontrivial ring in which every nonzero element has a left inverse is a division ring
(elementwise form). -/
theorem isUnit_or_eq_zero_of_leftInv {Q : Type*} [Ring Q] [Nontrivial Q]
    (h : ∀ q : Q, q ≠ 0 → ∃ p : Q, p * q = 1) (q : Q) : IsUnit q ∨ q = 0 := by
  by_cases hq : q = 0
  · exact Or.inr hq
  left
  obtain ⟨p, hp⟩ := h q hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨c, hc⟩ := h p hp0
  have hcq : c = q := by
    calc c = c * (p * q) := by rw [hp, mul_one]
      _ = q := by rw [← mul_assoc, hc, one_mul]
  exact ⟨⟨q, p, by rw [← hcq, hc], hp⟩, rfl⟩

/-- **Core of T_100736.** A semicommutative ring with nonzero left socle has IBN. -/
theorem core (hsc : P_32 R) (hsoc : Ring.socle R ≠ ⊥) : InvariantBasisNumber R := by
  obtain ⟨I, hI⟩ : ∃ I : Ideal R, IsAtom I := by
    by_contra h
    push Not at h
    apply hsoc
    rw [socle_eq_sSup_atoms]
    have : {p : Ideal R | IsAtom p} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
    rw [this, sSup_empty]
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
  -- Minimality: `R a x = R x` whenever `a x ≠ 0`.
  have key : ∀ a : R, a * x ≠ 0 → ∃ b : R, b * a * x = x := by
    intro a hax
    have hle : Ideal.span {a * x} ≤ I :=
      (Ideal.span_singleton_le_iff_mem _).mpr (I.mul_mem_left a hxI)
    have hne : Ideal.span {a * x} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    have heq : Ideal.span {a * x} = I := (hI.le_iff.mp hle).resolve_left hne
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (heq ▸ hxI)
    exact ⟨b, by rw [mul_assoc, hb]⟩
  -- The left annihilator of `x` is two-sided.
  let m : TwoSidedIdeal R := TwoSidedIdeal.mk' {a | a * x = 0} (zero_mul x)
    (fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [add_mul, ha, hb, add_zero])
    (fun {a} ha => by simp only [Set.mem_ofPred_eq] at *; rw [neg_mul, ha, neg_zero])
    (fun {r a} ha => by simp only [Set.mem_ofPred_eq] at *; rw [mul_assoc, ha, mul_zero])
    (fun {a r} ha => hsc a x ha r)
  let π : R →+* m.ringCon.Quotient := m.ringCon.mk'
  have hπ : ∀ a b : R, π a = π b ↔ (a - b) * x = 0 := by
    intro a b
    change m.ringCon.toQuotient a = m.ringCon.toQuotient b ↔ _
    rw [RingCon.eq, TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hπ0 : ∀ a : R, π a = 0 ↔ a * x = 0 := by
    intro a
    rw [← map_zero π, hπ, sub_zero]
  have hnt : Nontrivial m.ringCon.Quotient :=
    ⟨⟨π 1, π 0, fun h => hx0 (by simpa using (hπ 1 0).mp h)⟩⟩
  have hunit : ∀ q : m.ringCon.Quotient, IsUnit q ∨ q = 0 := by
    refine isUnit_or_eq_zero_of_leftInv (fun q hq => ?_)
    obtain ⟨a, rfl⟩ := m.ringCon.mk'_surjective q
    have hax : a * x ≠ 0 := fun h => hq ((hπ0 a).mpr h)
    obtain ⟨b, hb⟩ := key a hax
    refine ⟨π b, ?_⟩
    change π b * π a = π 1
    rw [← map_mul, hπ, sub_mul, hb, one_mul, sub_self]
  let : DivisionRing m.ringCon.Quotient := DivisionRing.ofIsUnitOrEqZero hunit
  exact invariantBasisNumber_of_ringHom π

end T100736

open T100736

/-- **T_100736**: a semicommutative ring with nonzero left socle has IBN. -/
@[dart_ring_theorem]
theorem T_100736 {R : Type u} [Ring R] :
    P_32 R ∧ P_100.left R → P_44 R :=
  fun ⟨h32, h100⟩ => core h32 h100

/-- **T_100736, mirror**: a semicommutative ring with nonzero right socle has IBN. -/
theorem T_100736_right {R : Type u} [Ring R] (h32 : P_32 R) (h100 : P_100.right R) : P_44 R :=
  MulOpposite.invariantBasisNumber_iff.mp (core (R := Rᵐᵒᵖ) (P_32.symmetric h32) h100)

end DartLean
