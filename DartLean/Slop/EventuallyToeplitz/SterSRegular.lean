module

public import DartLean.Slop.EventuallyToeplitz.SterS
public import DartLean.Slop.Rings.R_70.Regular

@[expose] public section

namespace DartLean

namespace SterS

universe u

/-! # Šter's `S(F, F)` is von Neumann regular, for every field `F`

`S(F, F)` *is* Bergman's ring: Šter, *The clean property is not a Morita invariant*, J. Algebra
**420** (2014) 15–38, §4 ("when `A = F`, the above definition coincides with Bergman's ring"),
and Bergman's ring is von Neumann regular over any field — K. R. Goodearl, *von Neumann Regular
Rings*, Monographs and Studies in Mathematics vol. 4, Pitman, Boston, 1979, Example 4.26.

`Rings/R_70/Regular.lean` proves exactly that (`exists_toeplitz_quasiInverse`) for an arbitrary
field, but in the *left*-module model `E_70 F = End_F(F^{(ℕ)})`, whereas `SterS` works in the
*right*-module model `E F = End_{Fᵐᵒᵖ}(F^{(ℕ)})` (which is what a base ring `A` that is not
commutative forces).  For a commutative base the two actions on `F^{(ℕ)}` differ only by
`mul_comm`, so the two endomorphism rings are the same ring: `endEquiv` is the identity on
underlying functions, and it matches entries, hence Toeplitz tails, hence the two subrings.
-/

variable {F : Type u} [Field F]

/-! ### The two module structures on `F^{(ℕ)}` -/

/-- Over a commutative base the right action is the left action. -/
theorem op_smul_eq_smul (r : Fᵐᵒᵖ) (v : W F) : r • v = r.unop • v :=
  Finsupp.ext fun j => by
    simp [Finsupp.smul_apply, mul_comm]

/-- An `F`-linear endomorphism of `F^{(ℕ)}`, read as an `Fᵐᵒᵖ`-linear one. -/
def ofEnd (f : E_70 F) : E F where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    change f (r • v) = r • f v
    rw [op_smul_eq_smul, op_smul_eq_smul, map_smul]

/-- An `Fᵐᵒᵖ`-linear endomorphism of `F^{(ℕ)}`, read as an `F`-linear one. -/
def toEnd (f : E F) : E_70 F where
  toFun := f
  map_add' := f.map_add
  map_smul' r v := by
    change f (r • v) = r • f v
    rw [← MulOpposite.unop_op r, ← op_smul_eq_smul, ← op_smul_eq_smul, map_smul]

/-- **`End_F(F^{(ℕ)}) = End_{Fᵐᵒᵖ}(F^{(ℕ)})`** for a commutative base: the identity on underlying
functions is a ring isomorphism. -/
def endEquiv : E_70 F ≃+* E F where
  toFun := ofEnd
  invFun := toEnd
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem endEquiv_toEnd (g : E F) : endEquiv (toEnd g) = g := rfl

@[simp] theorem endEquiv_apply (f : E_70 F) (v : W F) : endEquiv f v = f v := rfl

/-- `endEquiv` preserves matrix entries. -/
theorem entry_endEquiv (f : E_70 F) (i j : ℕ) : entry (endEquiv f) i j = entry_70 f i j := rfl

/-- …hence Toeplitz tails. -/
theorem isToeplitzTail_endEquiv {f : E_70 F} : IsToeplitzTail (endEquiv f) ↔ Toeplitz_70 f :=
  Iff.rfl

/-- When the base ring *is* the field of scalars, the `F`-tail condition is vacuous. -/
theorem isFTail_self (g : E F) : IsFTail F g :=
  ⟨0, fun i j _ => ⟨entry g i j, rfl⟩⟩

theorem mem_sub_self_iff {g : E F} : g ∈ sub F F ↔ IsToeplitzTail g :=
  ⟨fun h => h.1, fun h => ⟨h, isFTail_self g⟩⟩

/-! ### Regularity -/

/-- **Šter's `S(F, F)` — Bergman's ring — is von Neumann regular over every field.**
Goodearl, Example 4.26, via `exists_toeplitz_quasiInverse`. -/
theorem isVonNeumannRegular_sub_self : IsVonNeumannRegular ↥(sub F F) := by
  intro x
  obtain ⟨Y, hY, hXY⟩ :=
    exists_toeplitz_quasiInverse (A := toEnd (x : E F)) (mem_sub_self_iff.1 x.property)
  refine ⟨⟨endEquiv Y, mem_sub_self_iff.2 (isToeplitzTail_endEquiv.2 hY)⟩, Subtype.ext ?_⟩
  change (x : E F) = (x : E F) * endEquiv Y * (x : E F)
  have h : (endEquiv (toEnd (x : E F) * Y * toEnd (x : E F)) : E F)
      = endEquiv (toEnd (x : E F)) := congrArg _ hXY
  rw [map_mul, map_mul, endEquiv_toEnd] at h
  exact h.symm

end SterS

end DartLean
