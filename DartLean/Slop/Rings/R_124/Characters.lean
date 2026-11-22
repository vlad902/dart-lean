module

public import DartLean.Slop.Rings.R_124.Def
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

namespace DartLean

/-! # Two characters of Cohn's `F₂[Γ]` (`RING_000124`)

`Γ = {(0,0)} ∪ {(p,q) : p, q > 0}` has two monoid characters to `(𝔽₂, ·)`: the trivial one
`χ₀ ≡ 1`, and `χ₁` sending `(0,0) ↦ 1` and every strictly positive pair to `0` (a sum is the
origin iff both summands are).  They extend to ring maps `F₂[Γ] → 𝔽₂` (`evOne`, `evOrigin`).
With `a = t^{(1,1)}`, `evOrigin a = 0` and `evOne a = 1`. -/

namespace R_124

/-- In `Γ`, a sum is the origin iff both summands are. -/
theorem coe_add_eq_zero_iff (p q : CohnMonoid) :
    ((p + q : CohnMonoid) : ℚ × ℚ) = 0 ↔ (p : ℚ × ℚ) = 0 ∧ (q : ℚ × ℚ) = 0 := by
  obtain ⟨⟨p1, p2⟩, hp⟩ := p
  obtain ⟨⟨q1, q2⟩, hq⟩ := q
  rw [mem_CohnMonoid] at hp hq
  simp only [AddSubmonoid.coe_add, Prod.mk_add_mk, Prod.mk_eq_zero]
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    constructor <;> intro h <;> simp_all; linarith

/-- The character `Γ → (𝔽₂, ·)` with `(0,0) ↦ 1` and every other element `↦ 0`. -/
noncomputable def chiOrigin : Multiplicative CohnMonoid →* ZMod 2 where
  toFun g := if ((Multiplicative.toAdd g : CohnMonoid) : ℚ × ℚ) = 0 then 1 else 0
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, coe_add_eq_zero_iff]
    split_ifs <;> simp_all

/-- The ring map `F₂[Γ] → 𝔽₂` extending `chiOrigin`. -/
noncomputable def evOrigin : R_124 →+* ZMod 2 :=
  (AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid chiOrigin).toRingHom

/-- The augmentation `F₂[Γ] → 𝔽₂`, extending the trivial character. -/
noncomputable def evOne : R_124 →+* ZMod 2 :=
  (AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid 1).toRingHom

/-- `(1,1) ∈ Γ`. -/
def oneOne : CohnMonoid := ⟨((1 : ℚ), (1 : ℚ)), Or.inr ⟨by norm_num, by norm_num⟩⟩

/-- The monomial `a = t^{(1,1)}`. -/
noncomputable def a : R_124 := AddMonoidAlgebra.single oneOne 1

theorem evOrigin_a : evOrigin a = 0 := by
  change AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid chiOrigin
    (AddMonoidAlgebra.single oneOne (1 : ZMod 2)) = 0
  rw [AddMonoidAlgebra.lift_single]
  simp only [chiOrigin, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, oneOne]
  simp

theorem evOne_a : evOne a = 1 := by
  change AddMonoidAlgebra.lift (ZMod 2) (ZMod 2) CohnMonoid 1
    (AddMonoidAlgebra.single oneOne (1 : ZMod 2)) = 1
  rw [AddMonoidAlgebra.lift_single]
  simp

end R_124

end DartLean
