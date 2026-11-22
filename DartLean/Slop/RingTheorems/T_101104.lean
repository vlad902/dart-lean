module

public import DartLean.Slop.RingTheorems.T_101054
public import DartLean.Slop.RingProperties.P_106.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101104` — reversible ∧ dual (L) ⟹ Ikeda-Nakayama (L)

**Proof.**  Reversibility (`ab = 0 ⟹ ba = 0`) makes the left and right annihilators of any set
coincide; call the common value `ann`.  Left duality then says `ann (ann L) = L` for every left
ideal `L`, so `ann` is an order-reversing involution of the lattice of left ideals
(`ReversibleDual.annIso`, from `T_101054`).  Hence for left ideals `B`, `C`,
`r(B ⊓ C) = ann (B ⊓ C) = ann B ⊔ ann C = r(B) + r(C)`, which is `P_106.left`.

Reversibility
cannot be weakened to semicommutativity or left duo: there is a left duo, semicommutative, left
dual ring that is not left Ikeda-Nakayama.  The conclusion cannot be made two-sided: reversible
left dual rings need not be right Ikeda-Nakayama (e.g. DaRT's `RING_38`).  The mirror
`T_101104_right` follows by applying the theorem to `Rᵐᵒᵖ`.

No source stating this one-sided form is known; the argument is this project's own.
-/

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
