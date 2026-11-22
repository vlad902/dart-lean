module

public import DartLean.Slop.Rings.R_163.Properties
public import DartLean.Slop.Rings.R_163.P_27
public import DartLean.Slop.Rings.R_163.GlobalDim
public import DartLean.Slop.Dimension.AnnihilatorSumChain
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_163.FreeAlgebraF2Krull
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Rings.R_163.Def
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Dimensions of `RING_000163` -/

namespace DartLean

/-! ## `DIM_000001` for `RING_000163`: infinite classical Krull dimension

Camillo–Nielsen's ring `R₁₆₃` surjects onto the free algebra `𝔽₂⟨x, y⟩`: send the two level-`1`
variables `x_∅, y_∅` (attached to the empty subset `∅ ⊆ Σ₀`) to `x, y` and every other variable
to `0`.  Every defining relation then has a factor that dies: the coefficient relations only
involve `aᵢ, bᵢ, cᵢ, dᵢ`; `x_S aⱼ`, `cⱼ y_S`, … contain a base variable; and `x_S s`, `s y_S` with
`s ∈ S` have `S ≠ ∅`.  Since `dim 𝔽₂⟨x, y⟩ = ∞` (`ringClassicalKrullDim_freeAlgebra_zmod2`),
`dim R₁₆₃ = ∞`.
-/

namespace R_163

/-- The target `𝔽₂⟨x, y⟩`. -/
abbrev F : Type := FreeAlgebra (ZMod 2) (Fin 2)

/-- Value of a level-`n` variable: `x_∅ ↦ x`, `y_∅ ↦ y` (level `1`), everything else `↦ 0`. -/
noncomputable def valSig : ∀ n, Sig163 n → F
  | 0 => fun _ => 0
  | 1 => Sum.elim (fun _ => 0)
      (Sum.elim (fun S => if S = ∅ then FreeAlgebra.ι (ZMod 2) 0 else 0)
        (fun S => if S = ∅ then FreeAlgebra.ι (ZMod 2) 1 else 0))
  | n + 2 => Sum.elim (valSig (n + 1)) (fun _ => 0)

/-- Value of a variable of `Σ n, Σₙ`. -/
noncomputable def valVar : Var163 → F
  | ⟨n, v⟩ => valSig n v

theorem valVar_up (n : ℕ) (v : Sig163 n) : valVar ⟨n + 1, Sig163.up v⟩ = valVar ⟨n, v⟩ := by
  rcases n with _ | _ | n <;> rfl

@[simp] theorem valVar_va (i : ℕ) : valVar (va i) = 0 := rfl
@[simp] theorem valVar_vb (i : ℕ) : valVar (vb i) = 0 := rfl
@[simp] theorem valVar_vc (i : ℕ) : valVar (vc i) = 0 := rfl
@[simp] theorem valVar_vd (i : ℕ) : valVar (vd i) = 0 := rfl

theorem valVar_vx_of_ne {n : ℕ} (S : Finset (Sig163 n)) (hS : S.Nonempty) : valVar (vx S) = 0 := by
  rcases n with _ | n
  · change (if S = ∅ then _ else _) = _
    rw [ite_eq_right hS.ne_empty]
  · rfl

theorem valVar_vy_of_ne {n : ℕ} (S : Finset (Sig163 n)) (hS : S.Nonempty) : valVar (vy S) = 0 := by
  rcases n with _ | n
  · change (if S = ∅ then _ else _) = _
    rw [ite_eq_right hS.ne_empty]
  · rfl

/-- `R₁₆₃ ↠ 𝔽₂⟨x, y⟩`. -/
noncomputable def toFree : R_163 →ₐ[ZMod 2] F :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) valVar, by
    intro p q h
    induction h with
    | tower n v => simp only [g163, FreeAlgebra.lift_ι_apply]; exact (valVar_up n v).symm
    | ac n => simp [g163]
    | adbc n => simp [g163]
    | bd n => simp [g163]
    | xa S j => simp [g163]
    | xb S j => simp [g163]
    | cy S j => simp [g163]
    | dy S j => simp [g163]
    | xs S s hs => simp [g163, valVar_vx_of_ne S ⟨s, hs⟩]
    | sy S s hs => simp [g163, valVar_vy_of_ne S ⟨s, hs⟩]⟩

theorem toFree_mk (z : A163) : toFree (mk163 z) = FreeAlgebra.lift (ZMod 2) valVar z :=
  RingQuot.liftAlgHom_mkAlgHom_apply (ZMod 2) _ _ z

theorem toFree_surjective : Function.Surjective toFree := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← FreeAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · refine ⟨mk163 (g163 (vx (∅ : Finset (Sig163 0)))), ?_⟩
    change toFree (mk163 _) = _
    rw [toFree_mk, g163, FreeAlgebra.lift_ι_apply]
    simp [valVar, valSig, vx, Sig163.xv]
  · refine ⟨mk163 (g163 (vy (∅ : Finset (Sig163 0)))), ?_⟩
    change toFree (mk163 _) = _
    rw [toFree_mk, g163, FreeAlgebra.lift_ι_apply]
    simp [valVar, valSig, vy, Sig163.yv]

end R_163

/-- **`#R_163 = ℵ₀`** (DART `DIM_000003`): countable, and infinite since it surjects onto `𝔽₂[X]`. -/
@[dart_ring_fact]
theorem R_163_card_eq : Cardinal.mk R_163 = Cardinal.aleph0 := by
  have : Countable R_163 := P_149_R_163
  have : Infinite R_163 := Infinite.of_surjective _ toPoly163_surjective
  exact Cardinal.mk_eq_aleph0 R_163

section
open R_163 in
/-- **`DIM_000005` for `RING_000163`: weak global dimension `∞`.**  The right annihilator of each
`y_S` is the direct sum `⊕_{S' ∋ y_S} y_{S'} R` (read off from the word representation), so the
modules `y_S R` have syzygies that are sums of modules of the same kind, none flat. -/
@[dart_ring_fact]
theorem R_163_weakGlobalDim_eq : weakGlobalDim R_163 = ⊤ := by
  rw [← weakGlobalDim_op_eq_weakGlobalDim]
  exact AnnSumChain.weakGlobalDim_eq_top (g := gY) UpY (fun q ↦ ⟨up1 q, up1_mem q⟩) hkill hann
    (fun u _ s h b hinj hUp hsum ↦ hdirect u s h b hinj hUp hsum) hbase ⟨0, ∅⟩
end

section
/-- **`DIM_000004` (left) for `RING_000163`: global dimension `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_163_globalDimension_eq : globalDimension.{0} R_163 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_163_weakGlobalDim_eq
end

section
/-- **`DIM_000004` (right) for `RING_000163`: global dimension `∞`** (`w.gl.dim ≤ r.gl.dim`). -/
@[dart_ring_fact]
theorem R_163_globalDimension_op_eq : globalDimension.{0} R_163ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp (R_163_weakGlobalDim_eq.symm.le.trans
    (weakGlobalDim_le_globalDimension_op R_163))
end

section
/-- **`DIM_000001` for `RING_000163`: infinite classical Krull dimension**, since `R₁₆₃` maps onto
`𝔽₂⟨x, y⟩` (`x_∅ ↦ x`, `y_∅ ↦ y`, all other variables `↦ 0`). -/
@[dart_ring_fact]
theorem R_163_krullDim_eq : ringClassicalKrullDim R_163 = ⊤ := by
  have h := ringClassicalKrullDim_le_of_surjective
    (R_163.toFree : R_163 →+* R_163.F) R_163.toFree_surjective
  rw [ringClassicalKrullDim_freeAlgebra_zmod2] at h
  exact top_le_iff.mp h
end

section
@[dart_ring_fact]
theorem R_163_krullDim_op_eq : ringClassicalKrullDim R_163ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_163_krullDim_eq
end

end DartLean
