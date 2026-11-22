module

public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

universe u

namespace DartLean

/-! # Socles of rings that are duo on both sides

If `R` is duo on both sides (`P_84.left R ∧ P_84.right R`: every left ideal and every
right ideal is two-sided), then a subset of `R` is a left ideal iff it is a right ideal. So
`I ↦ op '' I` is an order isomorphism `Ideal R ≃o Ideal Rᵐᵒᵖ` (`DuoSocle.opIdealOrderIso`). Any
order isomorphism of ideal lattices carries the socle (the supremum of the atoms) to the socle
(`DuoSocle.orderIso_socle`), so the left and right socles coincide as sets, and every
lattice-theoretic property of the socle (nonzero, an atom, compact = finitely generated,
essential) holds on one side iff it holds on the other.
-/

namespace DuoSocle

open MulOpposite

variable {R : Type u} [Ring R]

/-- For a ring duo on both sides, `I ↦ unop ⁻¹' I` is an order isomorphism from the left ideals
of `R` to the left ideals of `Rᵐᵒᵖ` (the right ideals of `R`). -/
def opIdealOrderIso (hl : P_84.left R) (hr : P_84.right R) : Ideal R ≃o Ideal Rᵐᵒᵖ where
  toFun I :=
    { carrier := unop ⁻¹' (I : Set R)
      add_mem' := fun ha hb => I.add_mem ha hb
      zero_mem' := I.zero_mem
      smul_mem' := fun r x hx => by
        have := hl I
        change unop x * unop r ∈ I
        exact Ideal.mul_mem_right _ _ hx }
  invFun J :=
    { carrier := op ⁻¹' (J : Set Rᵐᵒᵖ)
      add_mem' := fun ha hb => J.add_mem ha hb
      zero_mem' := J.zero_mem
      smul_mem' := fun r x hx => by
        have := hr J
        change op x * op r ∈ J
        exact Ideal.mul_mem_right _ _ hx }
  left_inv I := by ext x; rfl
  right_inv J := by ext x; rfl
  map_rel_iff' {I J} := by
    constructor
    · intro h x hx
      exact h (show unop (op x) ∈ I from hx)
    · intro h x hx
      exact h hx

@[simp] theorem mem_opIdealOrderIso (hl : P_84.left R) (hr : P_84.right R) (I : Ideal R)
    (x : Rᵐᵒᵖ) : x ∈ opIdealOrderIso hl hr I ↔ unop x ∈ I := Iff.rfl

/-- An order isomorphism of left-ideal lattices carries the socle onto the socle. -/
theorem orderIso_socle {S : Type*} [Ring S] (e : Ideal R ≃o Ideal S) :
    e (Ring.socle R) = Ring.socle S := by
  rw [socle_eq_sSup_atoms, socle_eq_sSup_atoms, OrderIso.map_sSup_eq_sSup_symm_preimage]
  congr 1
  ext p
  simp

/-- In a ring duo on both sides, `x` lies in the left socle iff it lies in the right
socle. -/
theorem op_mem_socle_iff (hl : P_84.left R) (hr : P_84.right R) (x : R) :
    op x ∈ Ring.socle Rᵐᵒᵖ ↔ x ∈ Ring.socle R := by
  rw [← orderIso_socle (opIdealOrderIso hl hr)]
  rfl

/-- Compactness is an order-theoretic notion, so an order isomorphism preserves it. -/
theorem _root_.OrderIso.isCompactElement_apply {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) {k : α} (hk : IsCompactElement k) : IsCompactElement (e k) := by
  intro s u hs hd hlub hku
  have hlub' : IsLUB (e.symm '' s) (e.symm u) := e.symm.isLUB_image'.mpr hlub
  have hd' : DirectedOn (· ≤ ·) (e.symm '' s) :=
    hd.mono_comp (fun _ _ h => e.symm.monotone h)
  obtain ⟨_, ⟨x, hx, rfl⟩, hkx⟩ := hk _ _ (hs.image _) hd' hlub' (e.le_symm_apply.mpr hku)
  exact ⟨x, hx, e.le_symm_apply.mp hkx⟩

/-- The four socle conditions transfer along any order isomorphism of left-ideal lattices. -/
theorem socle_ne_bot_of_orderIso {S : Type*} [Ring S] (e : Ideal R ≃o Ideal S)
    (h : Ring.socle R ≠ ⊥) : Ring.socle S ≠ ⊥ := by
  rw [← orderIso_socle e]
  exact fun h0 => h (e.injective (h0.trans e.map_bot.symm))

theorem isSimpleModule_socle_of_orderIso {S : Type*} [Ring S] (e : Ideal R ≃o Ideal S)
    (h : IsSimpleModule R (Ring.socle R)) : IsSimpleModule S (Ring.socle S) := by
  rw [isSimpleModule_iff_isAtom] at h ⊢
  rw [← orderIso_socle e]
  exact (e.isAtom_iff _).mpr h

theorem socle_fg_of_orderIso {S : Type*} [Ring S] (e : Ideal R ≃o Ideal S)
    (h : (Ring.socle R).FG) : (Ring.socle S).FG := by
  have hc : IsCompactElement (Ring.socle R) := (Submodule.fg_iff_compact _).mp h
  have := e.isCompactElement_apply hc
  rw [orderIso_socle e] at this
  exact (Submodule.fg_iff_compact (Ring.socle S)).mpr this

theorem isEssential_socle_of_orderIso {S : Type*} [Ring S] (e : Ideal R ≃o Ideal S)
    (h : IsEssential (Ring.socle R)) : IsEssential (Ring.socle S) := by
  intro K hK
  rw [← orderIso_socle e]
  have hK' : e.symm K ≠ ⊥ := fun h0 => hK (by simpa using congrArg e h0)
  have := h _ hK'
  intro h0
  apply this
  have h1 := congrArg e.symm h0
  rwa [e.symm.map_inf, e.symm_apply_apply, e.symm.map_bot] at h1

end DuoSocle

end DartLean
