module

public import DartLean.Slop.Rings.R_46.Def
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

namespace DartLean

/-! # The top `R_46 / J(R_46) ≅ F₂ × F₂`

DART's reason for both `PROP_000024` (semilocal) and `PROP_000029` (top simple) on `RING_000046`
is *"`R/J(R)` is isomorphic to `F₂ × F₂`"*.  This file is that computation, once:
`J([[F₂,F₂],[0,ℤ_(2)]]) = [[0,F₂],[0,2ℤ_(2)]]`, and the quotient by it is `F₂ × F₂` via
`[[a,n],[0,b]] ↦ (a, b mod 2)`. -/

/-- `2 ≠ 0` in `ℤ_(2)`. -/
theorem R_69_two_ne_zero : (2 : R_69) ≠ 0 := by
  have : CharZero R_69 := charZero_of_injective_algebraMap R_69_algebraMap_injective
  norm_num

theorem R_46residue_surjective : Function.Surjective R_46residue := by
  intro y
  have hy : y = 0 ∨ y = 1 := by revert y; decide
  rcases hy with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, map_one _⟩

theorem R_46_ker_residue : RingHom.ker R_46residue = IsLocalRing.maximalIdeal R_69 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact IsLocalRing.eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective R_46residue R_46residue_surjective)

theorem R_46_jacobson_R_69 : Ring.jacobson R_69 = RingHom.ker R_46residue := by
  rw [R_46_ker_residue, IsLocalRing.ringJacobson_eq_maximalIdeal]

/-- **The top of `RING_000046`**: `[[a, n], [0, b]] ↦ (a, b mod 2)`. -/
noncomputable def R_46top : R_46 →+* ZMod 2 × ZMod 2 :=
  (RingHom.prodMap (RingHom.id (ZMod 2)) R_46residue).comp
    (TrivSqZeroExt.fstRingHom (ZMod 2 × R_69) (TriBimod (ZMod 2) R_69 R_46N))

@[simp] theorem R_46top_apply (x : R_46) : R_46top x = (x.fst.1, R_46residue x.fst.2) := rfl

@[simp] theorem R_46top_mk (a : ZMod 2) (b : R_69) (n : ZMod 2) :
    R_46top (R_46.mk a b n) = (a, R_46residue b) := by
  rw [R_46top_apply, R_46.mk, Triangular.fst_mk]

theorem R_46top_surjective : Function.Surjective R_46top := by
  rintro ⟨u, v⟩
  obtain ⟨b, hb⟩ := R_46residue_surjective v
  exact ⟨R_46.mk u b 0, by rw [R_46top_mk, hb]⟩

theorem R_46_jacobson_zmod2 : Ring.jacobson (ZMod 2) = ⊥ := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  refine le_antisymm (fun a ha => ?_) bot_le
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at ha
  rcases h01 a with rfl | rfl
  · exact Ideal.mem_bot.2 rfl
  · exact absurd (ha 1) (by decide)

/-- **`J(R_46) = [[0, F₂], [0, 2ℤ_(2)]]`**, i.e. the kernel of the top map. -/
theorem R_46_mem_jacobson_iff (x : R_46) :
    x ∈ Ring.jacobson R_46 ↔ x.fst ∈ Ring.jacobson (ZMod 2 × R_69) :=
  TrivSqZeroExt.mem_jacobson_iff

end DartLean
