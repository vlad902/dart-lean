module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101104` — reversible ∧ dual (L) ⟹ Ikeda-Nakayama (L)

**Proof.**  Reversibility (`ab = 0 ⟹ ba = 0`) makes the left and right annihilators of any set
coincide; call the common value `ann`.  Left duality then says `ann (ann L) = L` for every left
ideal `L`, so `ann` is an order-reversing involution of the lattice of left ideals
(`ReversibleDual.annIso`).  Hence for left ideals `B`, `C`,
`r(B ⊓ C) = ann (B ⊓ C) = ann B ⊔ ann C = r(B) + r(C)`, which is `P_106.left`.

Reversibility
cannot be weakened to semicommutativity or left duo: there is a left duo, semicommutative, left
dual ring that is not left Ikeda-Nakayama.  The conclusion cannot be made two-sided: reversible
left dual rings need not be right Ikeda-Nakayama (e.g. DaRT's `RING_38`).  The mirror
`T_101104_right` follows by applying the theorem to `Rᵐᵒᵖ`.

No source stating this one-sided form is known; the argument is this project's own.
-/

namespace ReversibleDual

variable {R : Type u} [Ring R]

/-- The left annihilator `{x | ∀ b ∈ I, x * b = 0}` of a left ideal, as a left ideal. -/
def ann (I : Ideal R) : Ideal R where
  carrier := {x | ∀ b ∈ I, x * b = 0}
  add_mem' {x y} hx hy b hb := by simp [add_mul, hx b hb, hy b hb]
  zero_mem' b _ := zero_mul b
  smul_mem' r x hx b hb := by simp [smul_eq_mul, mul_assoc, hx b hb]

theorem ann_antitone {I K : Ideal R} (h : I ≤ K) : ann K ≤ ann I :=
  fun _ hx b hb => hx b (h hb)

section Hyp

variable (hrev : ∀ a b : R, a * b = 0 → b * a = 0)
include hrev

theorem mem_ann' {I : Ideal R} {x : R} : x ∈ ann I ↔ ∀ b ∈ I, b * x = 0 :=
  ⟨fun h b hb => hrev _ _ (h b hb), fun h b hb => hrev _ _ (h b hb)⟩

/-- Under reversibility, `P_91.left` says exactly that `ann` is an involution. -/
theorem ann_ann_of_P_91 (hdual : P_91.left R) (B : Ideal R) : ann (ann B) = B := by
  have h := hdual B
  ext x
  change x ∈ (ann (ann B) : Set R) ↔ x ∈ (B : Set R)
  rw [← h]
  exact ⟨fun hx y hy => hx y fun b hb => hrev _ _ (hy b hb),
    fun hx y hy => hx y fun b hb => hrev _ _ (hy b hb)⟩

end Hyp

variable (hann : ∀ B : Ideal R, ann (ann B) = B)
include hann

/-- `ann` is an order isomorphism from the lattice of left ideals onto its dual. -/
def annIso : Ideal R ≃o (Ideal R)ᵒᵈ where
  toFun I := OrderDual.toDual (ann I)
  invFun I := ann (OrderDual.ofDual I)
  left_inv I := hann I
  right_inv I := hann (OrderDual.ofDual I)
  map_rel_iff' {I K} := by
    change ann K ≤ ann I ↔ I ≤ K
    refine ⟨fun h => ?_, ann_antitone⟩
    have := ann_antitone h
    rwa [hann, hann] at this

theorem ann_inf (A B : Ideal R) : ann (A ⊓ B) = ann A ⊔ ann B :=
  congrArg OrderDual.ofDual ((annIso hann).map_inf A B)

end ReversibleDual

open ReversibleDual in
/-- **T_101104** (side codes `0 ∧ 2 ⟹ 2`): a reversible left dual ring is left Ikeda-Nakayama. -/
@[dart_ring_theorem]
theorem T_101104 {R : Type u} [Ring R] : P_35 R ∧ P_91.left R → P_106.left R := by
  rintro ⟨h35, h91⟩
  have hrev : ∀ a b : R, a * b = 0 → b * a = 0 := h35
  have hann := ann_ann_of_P_91 hrev h91
  intro B C a
  have key : (∀ x ∈ B ⊓ C, x * a = 0) ↔ a ∈ ann B ⊔ ann C := by
    rw [← ann_inf hann, mem_ann' hrev]
  rw [key, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    exact ⟨b, c, (mem_ann' hrev).mp hb, (mem_ann' hrev).mp hc, rfl⟩
  · rintro ⟨b, c, hb, hc, rfl⟩
    exact ⟨b, (mem_ann' hrev).mpr hb, c, (mem_ann' hrev).mpr hc, rfl⟩

/-- **T_101104, mirror** (side codes `0 ∧ 3 ⟹ 3`), by `T_101104` at `Rᵐᵒᵖ`. -/
theorem T_101104_right {R : Type u} [Ring R] : P_35 R ∧ P_91.right R → P_106.right R :=
  fun ⟨h35, h91⟩ =>
    T_101104 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff' R P_35).mp h35, h91⟩

end DartLean
