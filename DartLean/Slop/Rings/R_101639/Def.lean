module

public import DartLean.Slop.Rings.R_101639.Tower
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

/-! # R_101639: a profinite left self-injective local algebra and its opposite

A one-slot simplification of Iovanov's profinite algebra `(C∨∞)*ᵒᵖ` (`R_101434`; M. C. Iovanov,
*The generating condition for coalgebras*, arXiv:1110.1537 (2011), §4, `K` algebraically closed),
whose step `C ↦ C∨` glues one piece `A_M ⊕ M` for every indecomposable finite-dimensional right
`C`-comodule `M`. This ring uses the same proof mechanism ("slot elements"):

* `K` is any field;
* `B 0 = K`, `B (n+1) = B n ⋉ Hom_K(B n, K)` (`DartLean/Slop/Rings/R_101639/Tower.lean`): each step
  glues one slot, the injective cogenerator `Hom_K(B n, K)` of the finite-dimensional right
  `B n`-modules, with left action through the augmentation;
* `A∞ = lim B n` (compatible sequences, `Ainf`), and `R_101639 prm = A∞ᵐᵒᵖ`, `K = prm.K`.

Every finite-dimensional right `B n`-module embeds in a power of `Hom_K(B n, K)`, so this one slot
per step does the job of Iovanov's family of slots in the proof of left self-injectivity. -/

namespace DartLean

namespace R_101639

variable (K : Type) [Field K]

/-- The inverse limit `lim B n`, as the subalgebra of compatible sequences. -/
noncomputable def limSubalgebra : Subalgebra K (∀ n, B K n) where
  carrier := {x | ∀ n, fst (x (n + 1)) = x n}
  mul_mem' {x y} hx hy n := by
    change fst (x (n + 1) * y (n + 1)) = x n * y n
    rw [fst_mul, hx n, hy n]
  add_mem' {x y} hx hy n := by
    change fst (x (n + 1) + y (n + 1)) = x n + y n
    rw [fst_add, hx n, hy n]
  algebraMap_mem' _ _ := rfl

/-- `A∞ = lim B n`. -/
abbrev Ainf : Type := ↥(limSubalgebra K)

variable {K}

/-- The projection `A∞ → B n`. -/
noncomputable def ev (n : ℕ) : Ainf K →ₐ[K] B K n :=
  (Pi.evalAlgHom K (B K) n).comp (limSubalgebra K).val

theorem ev_apply (n : ℕ) (x : Ainf K) : ev n x = (x : ∀ n, B K n) n := rfl

@[simp] theorem fst_ev (n : ℕ) (x : Ainf K) : fst (ev (n + 1) x) = ev n x := x.property n

theorem Ainf.ext {x y : Ainf K} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

variable (K) in
/-- The augmentation `A∞ → K` (the level-`0` component). -/
noncomputable def εA : Ainf K →ₐ[K] K := (ε K 0).comp (ev 0)

theorem ε_ev : ∀ (n : ℕ) (x : Ainf K), ε K n (ev n x) = εA K x
  | 0, _ => rfl
  | n + 1, x => by rw [ε_succ, fst_ev, ε_ev n x]

/-- An element of `A∞` with nonzero augmentation is a unit. -/
theorem isUnit_of_εA_ne_zero {x : Ainf K} (hx : εA K x ≠ 0) : IsUnit x := by
  have hu : ∀ n, IsUnit (ev n x) := fun n => isUnit_of_ε_ne_zero (by rwa [ε_ev])
  let y : Ainf K := ⟨fun n => ((hu n).unit⁻¹ : (B K n)ˣ), fun n => by
    have h1 : fst (ev (n + 1) x) * fst (((hu (n + 1)).unit⁻¹ : (B K (n + 1))ˣ) : B K (n + 1))
        = 1 := by
      rw [← fst_mul, IsUnit.mul_val_inv, fst_one]
    rw [fst_ev] at h1
    have h2 : ev n x * (((hu n).unit⁻¹ : (B K n)ˣ) : B K n) = 1 := IsUnit.mul_val_inv _
    exact (hu n).mul_left_cancel (h1.trans h2.symm)⟩
  refine isUnit_iff_exists.mpr ⟨y, Ainf.ext fun n => ?_, Ainf.ext fun n => ?_⟩
  · rw [map_mul, map_one]
    exact IsUnit.mul_val_inv _
  · rw [map_mul, map_one]
    exact IsUnit.val_inv_mul _

instance : Nontrivial (Ainf K) :=
  ⟨⟨0, 1, fun h => by simpa using congrArg (εA K) h⟩⟩

instance : IsLocalRing (Ainf K) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases ha : εA K a = 0
    · right
      exact isUnit_of_εA_ne_zero (by simp [ha])
    · exact Or.inl (isUnit_of_εA_ne_zero ha)

/-- A nonunit of `A∞` has augmentation `0`. -/
theorem εA_eq_zero_of_not_isUnit {x : Ainf K} (hx : ¬ IsUnit x) : εA K x = 0 := by
  by_contra h
  exact hx (isUnit_of_εA_ne_zero h)

end R_101639

open R_101639

/-- The parameters of `R_101639`: the base field `K`. -/
structure R_101639.Param where
  K : Type
  [field : Field K]

attribute [instance] R_101639.Param.field

/-- Vacuity guard: the family is nonempty. -/
instance R_101639.Param.nonempty : Nonempty R_101639.Param := ⟨⟨ℚ⟩⟩

/-- **R_101639** (simplified variant, see the module docstring): `A∞ᵐᵒᵖ`, where
`A∞ = lim B n`, `B 0 = K`, `B (n+1) = B n ⋉ Hom_K(B n, K)`. -/
abbrev R_101639 (prm : R_101639.Param) : Type := (Ainf prm.K)ᵐᵒᵖ

end DartLean
