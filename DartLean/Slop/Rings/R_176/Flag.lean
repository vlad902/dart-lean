module

public import DartLean.Slop.Rings.R_176.Def
public import DartLean.Slop.Modules.FlagAdaptedProjection

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # The flag of `T_ω(ℚ)` and flag-adapted idempotents

`T_ω(ℚ)` is exactly the set of endomorphisms of `V = ℚ^{(ω)}` preserving the flag
`V_{≤n} = ⟨e₀, …, eₙ⟩` (`mem_R_176Sub_iff`).  With `FlagAdaptedProjection.exists_proj_flag` this
gives, for **every** subspace `W ≤ V`, an idempotent `e ∈ T_ω(ℚ)` with image `W`
(`exists_idempotent_image`) — the "IMG" lemma.  The `Fin m → V` version (`Vleₘ`, flag
`(V_{≤n})ᵐ`) is used for the semihereditary argument. -/

namespace R_176

/-- `V_{≤n} = ⟨e₀, …, eₙ⟩`. -/
noncomputable def Vle (n : ℕ) : Submodule ℚ (ℕ →₀ ℚ) := Finsupp.supported ℚ ℚ {i | i ≤ n}

theorem Vle_mono : Monotone Vle := fun _ _ h =>
  Finsupp.supported_mono fun _ hi => le_trans hi h

theorem single_mem_Vle (j : ℕ) (c : ℚ) : Finsupp.single j c ∈ Vle j :=
  Finsupp.single_mem_supported ℚ c (le_refl j)

theorem apply_eq_zero_of_mem_Vle {v : ℕ →₀ ℚ} {n i : ℕ} (hv : v ∈ Vle n) (h : n < i) : v i = 0 := by
  by_contra hi
  have := (Finsupp.mem_supported ℚ v).mp hv (Finsupp.mem_support_iff.mpr hi)
  change i ≤ n at this
  omega

theorem exists_mem_Vle (v : ℕ →₀ ℚ) : ∃ n, v ∈ Vle n :=
  ⟨v.support.sup id, (Finsupp.mem_supported ℚ v).mpr fun _ hi =>
    Finset.le_sup (f := id) (Finset.mem_coe.mp hi)⟩

/-- **Upper triangular = flag preserving.** -/
theorem mem_R_176Sub_iff {f : Module.End ℚ (ℕ →₀ ℚ)} :
    f ∈ R_176Sub ↔ ∀ n, ∀ u ∈ Vle n, f u ∈ Vle n := by
  constructor
  · intro hf n u hu
    refine (Finsupp.mem_supported ℚ _).mpr fun i hi => ?_
    by_contra hin
    refine Finsupp.mem_support_iff.mp hi (apply_eq_zero_of_forall f u i fun m hm => ?_)
    have hmn : m ≤ n := (Finsupp.mem_supported ℚ u).mp hu hm
    exact hf i m (by change ¬ i ≤ n at hin; omega)
  · intro hf i j hji
    rw [entry_def]
    exact apply_eq_zero_of_mem_Vle (hf j _ (single_mem_Vle j 1)) hji

theorem toEnd_preserves (x : R_176) {n : ℕ} {u : ℕ →₀ ℚ} (hu : u ∈ Vle n) :
    toEnd x u ∈ Vle n :=
  mem_R_176Sub_iff.mp (toEnd_mem x) n u hu

/-- **IMG**: every subspace of `V` is the image of an idempotent of `T_ω(ℚ)`. -/
theorem exists_idempotent_image (W : Submodule ℚ (ℕ →₀ ℚ)) :
    ∃ e : R_176, (∀ v, toEnd e v ∈ W) ∧ ∀ w ∈ W, toEnd e w = w := by
  obtain ⟨e, h1, h2, h3⟩ :=
    FlagAdaptedProjection.exists_proj_flag W Vle Vle_mono exists_mem_Vle
  exact ⟨⟨e, mem_R_176Sub_iff.mpr h3⟩, h1, h2⟩

/-- The flag `(V_{≤n})ᵐ` of `Vᵐ`. -/
noncomputable def VleM (m n : ℕ) : Submodule ℚ (Fin m → ℕ →₀ ℚ) :=
  Submodule.pi Set.univ fun _ => Vle n

theorem mem_VleM {m n : ℕ} {x : Fin m → ℕ →₀ ℚ} : x ∈ VleM m n ↔ ∀ k, x k ∈ Vle n := by
  simp [VleM, Submodule.mem_pi]

theorem VleM_mono (m : ℕ) : Monotone (VleM m) := fun _ _ h _ hx =>
  mem_VleM.mpr fun k => Vle_mono h (mem_VleM.mp hx k)

theorem exists_mem_VleM {m : ℕ} (x : Fin m → ℕ →₀ ℚ) : ∃ n, x ∈ VleM m n := by
  choose N hN using fun k => exists_mem_Vle (x k)
  exact ⟨Finset.univ.sup N, mem_VleM.mpr fun k =>
    Vle_mono (Finset.le_sup (Finset.mem_univ k)) (hN k)⟩

/-- **IMG in `Vᵐ`**: a flag-preserving projection of `Vᵐ` onto any subspace. -/
theorem exists_proj_VleM {m : ℕ} (W : Submodule ℚ (Fin m → ℕ →₀ ℚ)) :
    ∃ e : (Fin m → ℕ →₀ ℚ) →ₗ[ℚ] (Fin m → ℕ →₀ ℚ), (∀ v, e v ∈ W) ∧ (∀ w ∈ W, e w = w) ∧
      ∀ n, ∀ u ∈ VleM m n, e u ∈ VleM m n :=
  FlagAdaptedProjection.exists_proj_flag W (VleM m) (VleM_mono m) exists_mem_VleM

end R_176

end DartLean
