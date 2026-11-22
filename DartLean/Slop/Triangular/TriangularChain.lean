module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Idealization.TrivialExtension

@[expose] public section

universe u

namespace DartLean

open _root_.DartLean.TrivSqZeroExt

/-! # Chain conditions on the right for a triangular ring

`RING_000019 = [[ℤ, ℚ], [0, ℚ]]` is right (but not left) Noetherian and `RING_000020 =
[[ℚ, k], [0, k]]` is right Artinian; both are instances of the observation already made in
`DartLean/Slop/Idealization/TrivialExtension.lean` for the Noetherian case:

as a **right module over the diagonal `A × B`**, the triangular ring `[[A, N], [0, B]]` is just
`(A × B) ⊕ N`, and every right ideal of it is in particular an `(A × B)`-submodule, so the lattice
of right ideals order-embeds into the lattice of right `(A × B)`-submodules.  When `A × B` is
right Noetherian (resp. Artinian) and `N` is *simple* as a right `B`-module, that lattice is
well-founded in the relevant direction.

This file adds the two missing pieces:

* `TriBimod.isSimpleModule_diagOp` — `N` simple as a right `B`-module makes the off-diagonal
  bimodule simple as a right `A × B`-module (the action factors through the projection to `B`);
* `isArtinianRing_op_trivSqZeroExt` — the Artinian mirror of `isNoetherianRing_op_trivSqZeroExt`,
  via the order embedding of right ideals into right `R`-submodules.
-/

section Bimodule

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- A right `A × B`-submodule of the off-diagonal bimodule, read as a right `B`-submodule. -/
def TriBimod.restrictB (P : Submodule (A × B)ᵐᵒᵖ (TriBimod A B N)) :
    Submodule Bᵐᵒᵖ (TriBimod A B N) where
  carrier := (P : Set (TriBimod A B N))
  add_mem' ha hb := P.add_mem ha hb
  zero_mem' := P.zero_mem
  smul_mem' c x hx := by
    have h : (MulOpposite.op ((1 : A), c.unop) : (A × B)ᵐᵒᵖ) • x = c • x := rfl
    change c • x ∈ P
    rw [← h]
    exact P.smul_mem _ hx

omit [Module A N] [SMulCommClass A Bᵐᵒᵖ N] in
/-- **A right-simple bimodule stays simple over the diagonal.** -/
theorem TriBimod.isSimpleModule_diagOp (h : IsSimpleModule Bᵐᵒᵖ (TriBimod A B N)) :
    IsSimpleModule (A × B)ᵐᵒᵖ (TriBimod A B N) := by
  have := h
  have hnt : Nontrivial (TriBimod A B N) := IsSimpleModule.nontrivial Bᵐᵒᵖ _
  obtain ⟨u, hu⟩ := exists_ne (0 : TriBimod A B N)
  have hbotne : (⊥ : Submodule (A × B)ᵐᵒᵖ (TriBimod A B N)) ≠ ⊤ := by
    intro hc
    have hmem : u ∈ (⊥ : Submodule (A × B)ᵐᵒᵖ (TriBimod A B N)) := hc ▸ Submodule.mem_top
    exact hu ((Submodule.mem_bot _).mp hmem)
  have : Nontrivial (Submodule (A × B)ᵐᵒᵖ (TriBimod A B N)) := ⟨⊥, ⊤, hbotne⟩
  refine (isSimpleModule_iff _ _).mpr { eq_bot_or_eq_top := fun P => ?_ }
  rcases (IsSimpleOrder.eq_bot_or_eq_top (TriBimod.restrictB P)) with hc | hc
  · left
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : x ∈ TriBimod.restrictB P := hx
    rw [hc] at hx'
    exact hx'
  · right
    refine le_antisymm le_top fun x _ => ?_
    have hx' : x ∈ TriBimod.restrictB P := by rw [hc]; exact Submodule.mem_top
    exact hx'

end Bimodule

/-- A division ring is simple as a module over its opposite (i.e. as a right module over
itself). -/
theorem isSimpleModule_op_self (K : Type u) [DivisionRing K] : IsSimpleModule Kᵐᵒᵖ K := by
  have hnt : Nontrivial (Submodule Kᵐᵒᵖ K) :=
    ⟨⊥, ⊤, fun hc => one_ne_zero ((Submodule.mem_bot (R := Kᵐᵒᵖ) (x := (1 : K))).mp
      (hc ▸ Submodule.mem_top))⟩
  refine (isSimpleModule_iff _ _).mpr { eq_bot_or_eq_top := fun P => ?_ }
  by_cases hP : P = ⊥
  · exact Or.inl hP
  refine Or.inr (le_antisymm le_top fun y _ => ?_)
  obtain ⟨x, hxP, hx0⟩ := (Submodule.ne_bot_iff P).mp hP
  have : (MulOpposite.op (x⁻¹ * y) : Kᵐᵒᵖ) • x ∈ P := P.smul_mem _ hxP
  rwa [show (MulOpposite.op (x⁻¹ * y) : Kᵐᵒᵖ) • x = x * (x⁻¹ * y) from rfl,
    ← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at this

section Artinian

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

/-- A right ideal of `T(R, W)`, read as a right `R`-submodule. -/
def restrictRight (T : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)) :
    Submodule Rᵐᵒᵖ (TrivSqZeroExt R W) where
  carrier := (T : Set (TrivSqZeroExt R W))
  add_mem' ha hb := T.add_mem ha hb
  zero_mem' := T.zero_mem
  smul_mem' c x hx := by
    change c • x ∈ T
    rw [op_smul_eq_mul_inl]
    exact T.smul_mem (MulOpposite.op (TrivSqZeroExt.inl c.unop)) hx

theorem restrictRight_strictMono : StrictMono (restrictRight (R := R) (W := W)) := by
  intro S T hST
  refine lt_of_le_of_ne ?_ ?_
  · exact hST.le
  · intro hc
    refine hST.ne (SetLike.ext fun x => ?_)
    exact ⟨fun hx => (SetLike.ext_iff.mp hc x).mp hx, fun hx => (SetLike.ext_iff.mp hc x).mpr hx⟩

omit [Module R W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **`T(R, W)` is Artinian as a right `R`-module** when `R` is right Artinian and `W` is a simple
right `R`-module. -/
theorem isArtinian_right_module [IsArtinianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    IsArtinian Rᵐᵒᵖ (TrivSqZeroExt R W) := by
  have h1 : IsArtinian Rᵐᵒᵖ R := isArtinian_of_linearEquiv (opSelfLinearEquiv R).symm
  have h2 : IsArtinian Rᵐᵒᵖ W := by
    have := hW; infer_instance
  exact isArtinian_of_linearEquiv (rightModuleEquivProd R W).symm

/-- **`T(R, W)` is right Artinian.** -/
theorem isArtinianRing_op_trivSqZeroExt [IsArtinianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    IsArtinianRing (TrivSqZeroExt R W)ᵐᵒᵖ := by
  have hR : IsArtinian Rᵐᵒᵖ (TrivSqZeroExt R W) := isArtinian_right_module hW
  have key : IsArtinian (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W) :=
    restrictRight_strictMono.wellFoundedLT
  exact isArtinian_of_linearEquiv (opSelfLinearEquiv (TrivSqZeroExt R W))

end Artinian

end DartLean
