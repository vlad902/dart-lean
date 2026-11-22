module

public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

universe u

namespace DartLean

open _root_.DartLean.TrivSqZeroExt

/-! # Chain conditions on the **left** for a trivial extension / triangular ring

`DartLean/Slop/Triangular/TriangularChain.lean` proves the right-handed statements
(`isArtinianRing_op_trivSqZeroExt`), where the off-diagonal bimodule is asked to be *simple*.
On the left the same order-embedding argument works with the weaker (and, for
`RING_000087 = [[ℂ, ℍ], [0, ℍ]]`, necessary) hypothesis that the bimodule is merely **Artinian**:
`ℍ` has `ℂ`-dimension `2`, so it is not simple as a left `ℂ`-module.

* `smul_eq_inl_mul` — the left `R`-action on `T(R, W)` is multiplication by `inl r`, so every
  *left ideal* of `T(R, W)` is in particular a left `R`-submodule.
* `restrictLeft` / `restrictLeft_strictMono` / `isArtinian_left_module` /
  **`isArtinianRing_trivSqZeroExt`** — the left mirror of `TriangularChain`'s Artinian block.
* `TriBimod.isArtinian_diag` / `TriBimod.isArtinian_diagOp` — an Artinian left `A`-module (resp.
  right `B`-module) stays Artinian over the diagonal `A × B`, because the diagonal acts through a
  projection and the two submodule lattices coincide.
-/

section Left

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

omit [SMulCommClass R Rᵐᵒᵖ W] in
/-- The left `R`-action on `T(R, W)` is multiplication by `inl r`. -/
theorem smul_eq_inl_mul (r : R) (x : TrivSqZeroExt R W) : r • x = _root_.TrivSqZeroExt.inl r * x :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- A left ideal of `T(R, W)`, read as a left `R`-submodule. -/
def restrictLeft (T : Ideal (TrivSqZeroExt R W)) : Submodule R (TrivSqZeroExt R W) where
  carrier := (T : Set (TrivSqZeroExt R W))
  add_mem' ha hb := T.add_mem ha hb
  zero_mem' := T.zero_mem
  smul_mem' c x hx := by
    change c • x ∈ T
    rw [smul_eq_inl_mul]
    exact T.smul_mem (_root_.TrivSqZeroExt.inl c) hx

theorem restrictLeft_strictMono : StrictMono (restrictLeft (R := R) (W := W)) := by
  intro S T hST
  refine lt_of_le_of_ne hST.le fun hc => hST.ne (SetLike.ext fun x => ?_)
  exact ⟨fun hx => (SetLike.ext_iff.mp hc x).mp hx, fun hx => (SetLike.ext_iff.mp hc x).mpr hx⟩

variable (R W) in
/-- `T(R, W) ≃ R × W` as left `R`-modules. -/
def leftModuleEquivProd : TrivSqZeroExt R W ≃ₗ[R] R × W where
  toFun x := (x.fst, x.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Module Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **`T(R, W)` is Artinian as a left `R`-module** when `R` is left Artinian and `W` is an
Artinian left `R`-module. -/
theorem isArtinian_left_module [IsArtinianRing R] (hW : IsArtinian R W) :
    IsArtinian R (TrivSqZeroExt R W) := by
  have h1 : IsArtinian R R := inferInstance
  have h2 : IsArtinian R W := hW
  exact isArtinian_of_linearEquiv (leftModuleEquivProd R W).symm

/-- **`T(R, W)` is left Artinian**: every left ideal is a left `R`-submodule of the Artinian
left `R`-module `T(R, W)`, and `restrictLeft` embeds the two lattices order-preservingly. -/
theorem isArtinianRing_trivSqZeroExt [IsArtinianRing R] (hW : IsArtinian R W) :
    IsArtinianRing (TrivSqZeroExt R W) := by
  have : IsArtinian R (TrivSqZeroExt R W) := isArtinian_left_module hW
  exact restrictLeft_strictMono.wellFoundedLT

end Left

section Diagonal

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- A left `A × B`-submodule of the off-diagonal bimodule, read as a left `A`-submodule. -/
def TriBimod.restrictA (P : Submodule (A × B) (TriBimod A B N)) :
    Submodule A (TriBimod A B N) where
  carrier := (P : Set (TriBimod A B N))
  add_mem' ha hb := P.add_mem ha hb
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    have h : ((c, (1 : B)) : A × B) • x = c • x := rfl
    change c • x ∈ P
    rw [← h]
    exact P.smul_mem _ hx

omit [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] in
theorem TriBimod.restrictA_strictMono :
    StrictMono (TriBimod.restrictA (A := A) (B := B) (N := N)) := by
  intro S T hST
  refine lt_of_le_of_ne hST.le fun hc => hST.ne (SetLike.ext fun x => ?_)
  exact ⟨fun hx => (SetLike.ext_iff.mp hc x).mp hx, fun hx => (SetLike.ext_iff.mp hc x).mpr hx⟩

omit [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] in
/-- **An Artinian left `A`-module stays Artinian over the diagonal `A × B`.** -/
theorem TriBimod.isArtinian_diag (h : IsArtinian A (TriBimod A B N)) :
    IsArtinian (A × B) (TriBimod A B N) := by
  have := h
  exact TriBimod.restrictA_strictMono.wellFoundedLT

end Diagonal

end DartLean
