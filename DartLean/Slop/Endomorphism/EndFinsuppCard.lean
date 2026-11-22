module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Slop.Framework.CardinalityTools
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

open Cardinal

namespace DartLean

namespace EndFinsupp

/-! # Cardinality of the `ω × ω` matrix rings over `ℚ`

`Module.End ℚ (ℕ →₀ ℚ)` has cardinality `𝔠`, and so does every subring containing all the
diagonal maps `diagMap g`. -/

/-- The diagonal endomorphism `single j 1 ↦ single j (g j)` of `ℕ →₀ ℚ`. -/
noncomputable def diagMap (g : ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lift (ℕ →₀ ℚ) ℚ ℕ (fun j => Finsupp.single j (g j))

theorem diagMap_single (g : ℕ → ℚ) (j : ℕ) :
    diagMap g (Finsupp.single j 1) = Finsupp.single j (g j) := by
  simp [diagMap]

theorem entry_diagMap (g : ℕ → ℚ) (i j : ℕ) :
    entry (diagMap g) i j = Finsupp.single j (g j) i := by
  rw [entry_def, diagMap_single]

theorem diagMap_injective : Function.Injective diagMap := by
  intro g h hgh
  funext j
  have := entry_diagMap g j j
  rw [hgh, entry_diagMap] at this
  simpa using this.symm

/-- `#End_ℚ(ℕ →₀ ℚ) ≤ 𝔠`: an endomorphism is determined by the images of the basis vectors. -/
theorem mk_end_le : #(Module.End ℚ (ℕ →₀ ℚ)) ≤ 𝔠 := by
  have inj : Function.Injective
      (fun f : Module.End ℚ (ℕ →₀ ℚ) => fun j : ℕ => f (Finsupp.single j 1)) := by
    intro f g h
    refine Finsupp.lhom_ext fun a b => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    exact congrArg (b • ·) (congrFun h a)
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  have hV : #(ℕ →₀ ℚ) ≤ 𝔠 := by
    have : #(ℕ →₀ ℚ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
    exact this.trans Cardinal.aleph0_le_continuum
  exact (mk_arrow_eq_continuum hV).le

/-- A subring of `End_ℚ(ℕ →₀ ℚ)` containing every diagonal map has cardinality `𝔠`. -/
theorem mk_eq_continuum_of_diagMap {S : Type} (φ : S → Module.End ℚ (ℕ →₀ ℚ))
    (hφ : Function.Injective φ) (hS : ∀ g : ℕ → ℚ, diagMap g ∈ Set.range φ) :
    #S = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_le_of_injective hφ).trans mk_end_le) ?_
  choose s hs using hS
  have hinj : Function.Injective s := fun g h hgh => diagMap_injective (by rw [← hs g, ← hs h, hgh])
  have := Cardinal.mk_le_of_injective hinj
  rwa [(mk_arrow_eq_continuum (by simpa using Cardinal.aleph0_le_continuum) :
    #(ℕ → ℚ) = 𝔠)] at this

/-- The rank-at-most-one endomorphism `v ↦ (∑ⱼ vⱼ gⱼ) • e₀`. -/
noncomputable def rowMap (g : ℕ → ℚ) : Module.End ℚ (ℕ →₀ ℚ) :=
  Finsupp.lift (ℕ →₀ ℚ) ℚ ℕ (fun j => g j • Finsupp.single 0 (1 : ℚ))

theorem rowMap_single (g : ℕ → ℚ) (j : ℕ) :
    rowMap g (Finsupp.single j 1) = g j • Finsupp.single 0 (1 : ℚ) := by
  simp [rowMap]

theorem rowMap_injective : Function.Injective rowMap := by
  intro g h hgh
  funext j
  have := congrArg (fun f : Module.End ℚ (ℕ →₀ ℚ) => f (Finsupp.single j 1) 0) hgh
  simpa [rowMap_single] using this

theorem range_rowMap_fg (g : ℕ → ℚ) : (LinearMap.range (rowMap g)).FG := by
  have hle : LinearMap.range (rowMap g) ≤ Submodule.span ℚ {Finsupp.single 0 (1 : ℚ)} := by
    rintro _ ⟨v, rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single j c =>
      have h : Finsupp.single j c = c • Finsupp.single j (1 : ℚ) := by simp
      rw [h, map_smul, rowMap_single, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have : FiniteDimensional ℚ (Submodule.span ℚ {Finsupp.single 0 (1 : ℚ)}) :=
    FiniteDimensional.span_singleton ℚ _
  exact Submodule.fg_iff_finiteDimensional _ |>.mpr (Submodule.finiteDimensional_of_le hle)

/-- A subring of `End_ℚ(ℕ →₀ ℚ)` containing every `rowMap g` has cardinality `𝔠`. -/
theorem mk_eq_continuum_of_rowMap {S : Type} (φ : S → Module.End ℚ (ℕ →₀ ℚ))
    (hφ : Function.Injective φ) (hS : ∀ g : ℕ → ℚ, rowMap g ∈ Set.range φ) :
    #S = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_le_of_injective hφ).trans mk_end_le) ?_
  choose s hs using hS
  have hinj : Function.Injective s := fun g h hgh => rowMap_injective (by rw [← hs g, ← hs h, hgh])
  have := Cardinal.mk_le_of_injective hinj
  rwa [(mk_arrow_eq_continuum (by simpa using Cardinal.aleph0_le_continuum) :
    #(ℕ → ℚ) = 𝔠)] at this

end EndFinsupp

end DartLean
