module

public import DartLean.Slop.Rings.R_24.Rep
public import DartLean.RingProperty

@[expose] public section

namespace DartLean

namespace R_24

/-! # `R_24` is isomorphic to its opposite ring

Reversing words is an anti-automorphism of the free algebra which preserves `(SxS)²`-type
relations but sends `xyz, yzx, zxy` to `zyx, xzy, yxz`.  Composing it with the transposition
`y ↔ z` restores the original relation set, so

`R_24 ≃+* R_24ᵐᵒᵖ`,  `x ↦ x, y ↦ z, z ↦ y` (reversed).

Consequently every *chiral* DART cell for `RING_000024` needs only its left half proved: the
right half transports along this isomorphism.  (DART records `left = right` for all four of
`PROP_000073`, `PROP_000084`, `PROP_000098`, `PROP_000104` on this ring, as it must.) -/

/-- The transposition `y ↔ z` of the generator indices. -/
def swapYZ : Fin 3 → Fin 3 := ![0, 2, 1]

@[simp] theorem swapYZ_swapYZ (i : Fin 3) : swapYZ (swapYZ i) = i := by fin_cases i <;> rfl

theorem exists_opAlgHom :
    ∃ ψ : R_24 →ₐ[ZMod 2] R_24ᵐᵒᵖ, ∀ i, ψ (gen i) = MulOpposite.op (gen (swapYZ i)) := by
  refine exists_lift (g := fun i => MulOpposite.op (gen (swapYZ i))) ?_ ?_ ?_ ?_
  · intro a b c d
    apply MulOpposite.unop_injective
    simpa [mul_assoc] using prod_four_gens (swapYZ d) (swapYZ c) (swapYZ b) (swapYZ a) 1 1 1
  · intro i j
    apply MulOpposite.unop_injective
    simpa [mul_assoc] using gen_mul_mul_gen (swapYZ i) (gen (swapYZ j))
  · intro i
    apply MulOpposite.unop_injective
    simpa using gen_sq (swapYZ i)
  · intro i
    apply MulOpposite.unop_injective
    have key : gen (swapYZ (i + 2)) * gen (swapYZ (i + 1)) * gen (swapYZ i) = 0 := by
      fin_cases i
      · simpa [swapYZ] using gen_cyc 1
      · simpa [swapYZ] using gen_cyc 0
      · simpa [swapYZ] using gen_cyc 2
    simpa [mul_assoc] using key

/-- The anti-automorphism `R_24 → R_24ᵐᵒᵖ`. -/
noncomputable def opAlgHom : R_24 →ₐ[ZMod 2] R_24ᵐᵒᵖ := exists_opAlgHom.choose

@[simp] theorem opAlgHom_gen (i : Fin 3) :
    opAlgHom (gen i) = MulOpposite.op (gen (swapYZ i)) := exists_opAlgHom.choose_spec i

theorem opAlgHom_surjective : Function.Surjective opAlgHom := by
  intro b
  obtain ⟨a, rfl⟩ : ∃ a : R_24, MulOpposite.op a = b := ⟨b.unop, rfl⟩
  obtain ⟨s, rfl⟩ := mk_surjective a
  refine FreeAlgebra.induction (ZMod 2) (Fin 3)
    (motive := fun s => ∃ x, opAlgHom x = MulOpposite.op (mk s)) ?_ ?_ ?_ ?_ s
  · intro r
    refine ⟨algebraMap (ZMod 2) R_24 r, ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes]
    rfl
  · intro i
    refine ⟨gen (swapYZ i), ?_⟩
    rw [opAlgHom_gen, swapYZ_swapYZ]
    rfl
  · intro p q hp hq
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨y * x, by rw [map_mul, hx, hy, map_mul]; rfl⟩
  · intro p q hp hq
    obtain ⟨x, hx⟩ := hp
    obtain ⟨y, hy⟩ := hq
    exact ⟨x + y, by rw [map_add, hx, hy, map_add]; rfl⟩

theorem opAlgHom_injective : Function.Injective opAlgHom := by
  have hcomp : Function.Surjective (MulOpposite.unop ∘ opAlgHom) :=
    Function.Surjective.comp (fun a => ⟨MulOpposite.op a, rfl⟩) opAlgHom_surjective
  have := Finite.injective_iff_surjective.mpr hcomp
  intro x y hxy
  exact this (by simpa using congrArg MulOpposite.unop hxy)

end R_24

/-- **`RING_000024` is isomorphic to its opposite ring.**  Hence for every `RingProperty` `P`,
`P.left R_24 ↔ P.right R_24`. -/
noncomputable def R_24_opRingEquiv : R_24 ≃+* R_24ᵐᵒᵖ :=
  RingEquiv.ofBijective (R_24.opAlgHom : R_24 →+* R_24ᵐᵒᵖ)
    ⟨R_24.opAlgHom_injective, R_24.opAlgHom_surjective⟩

theorem R_24_right_of_left {P : RingProperty} (h : P.left R_24) : P.right R_24 :=
  P.well_defined R_24_opRingEquiv h

theorem R_24_not_right_of_not_left {P : RingProperty} (h : ¬ P.left R_24) : ¬ P.right R_24 :=
  fun hr => h (P.well_defined R_24_opRingEquiv.symm hr)

end DartLean
