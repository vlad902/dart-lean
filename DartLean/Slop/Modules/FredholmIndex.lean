module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Algebra.Module.LinearMap.FiniteRange

@[expose] public section

namespace DartLean

namespace FredholmIndex

/-! # The algebraic Fredholm index under finite-rank perturbations and restriction of scalars

Mathlib has `LinearMap.index` (`dim ker − dim coker`) and its additivity under composition
(`LinearMap.index_comp`), and it has the finite-rank equivalence relation
(`LinearMap.HasFiniteRange`), but not the two facts connecting them with each other and with a
field extension:

* `index_eq_of_eqOn` / `index_eq_of_hasFiniteRange_sub`: **a finite-rank perturbation of a map
  with finite-dimensional kernel and cokernel again has finite-dimensional kernel and cokernel,
  and the same index** (both maps agree on a finite-codimensional `N`, and `index (u ∘ ι_N) =
  index u − codim N`);
* `index_restrictScalars`: **for a `K`-linear map, the `k`-index is `[K : k]` times the
  `K`-index.**

Used for `RING_000083` (Šter's `S(C, F)` is not clean), where they show that `C^a ≅ C^b` forces
`a ≡ b (mod [F' : F])`.
-/

open LinearMap Submodule Module

variable {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- **Maps that agree on a finite-codimensional subspace have the same index**, and the
finiteness of kernel and cokernel transfers from one to the other. -/
theorem index_eq_of_eqOn (u v : X →ₗ[k] Y) (N : Submodule k X) [FiniteDimensional k (X ⧸ N)]
    (h : ∀ x ∈ N, u x = v x) [FiniteDimensional k (ker u)] [FiniteDimensional k (Y ⧸ range u)] :
    FiniteDimensional k (ker v) ∧ FiniteDimensional k (Y ⧸ range v) ∧ v.index = u.index := by
  have hw : u ∘ₗ N.subtype = v ∘ₗ N.subtype := LinearMap.ext fun x => h x x.property
  have hsub1 : FiniteDimensional k (ker N.subtype) := by
    rw [ker_subtype]
    infer_instance
  have hkw : FiniteDimensional k (ker (v ∘ₗ N.subtype)) := by
    rw [← hw, ker_comp]
    infer_instance
  have hkv : FiniteDimensional k (ker v) := by
    let N' : Submodule k (ker v) := comap (ker v).subtype N
    let j : N' →ₗ[k] ker (v ∘ₗ N.subtype) :=
      { toFun := fun x => ⟨⟨x.val.val, x.property⟩, by
          rw [mem_ker]
          exact x.val.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : FiniteDimensional k N' := Module.Finite.of_injective j fun x y hxy => by
      have := congrArg (fun z : ker (v ∘ₗ N.subtype) => ((z : N) : X)) hxy
      exact Subtype.ext (Subtype.ext this)
    have h2 : FiniteDimensional k (ker v ⧸ N') :=
      Module.Finite.of_injective (N'.mapQ N (ker v).subtype le_rfl) (by
        rw [← ker_eq_bot, ker_mapQ, mkQ_map_self])
    exact Module.Finite.of_submodule_quotient N'
  have hmapc : ∀ w : X →ₗ[k] Y, N.map w = range (w ∘ₗ N.subtype) := fun w => by
    rw [range_comp, range_subtype]
  have hmap : N.map v = N.map u := by
    rw [hmapc, hmapc, hw]
  have hcw : FiniteDimensional k (Y ⧸ N.map v) := by
    rw [hmap]
    infer_instance
  have hcv : FiniteDimensional k (Y ⧸ range v) :=
    Module.Finite.of_surjective (factor (map_le_range : N.map v ≤ range v))
      (factor_surjective _)
  refine ⟨hkv, hcv, ?_⟩
  have hsub2 : FiniteDimensional k (X ⧸ range N.subtype) := by
    rw [range_subtype]
    infer_instance
  have e1 := index_comp u N.subtype
  have e2 := index_comp v N.subtype
  rw [hw] at e1
  omega

/-- **The index is invariant under finite-rank perturbation.** -/
theorem index_eq_of_hasFiniteRange_sub (u v : X →ₗ[k] Y) (h : (u - v).HasFiniteRange)
    [FiniteDimensional k (ker u)] [FiniteDimensional k (Y ⧸ range u)] :
    FiniteDimensional k (ker v) ∧ FiniteDimensional k (Y ⧸ range v) ∧ v.index = u.index := by
  have hr : FiniteDimensional k (range (u - v)) :=
    Module.Finite.iff_fg.2 (hasFiniteRange_iff_range.1 h)
  have : FiniteDimensional k (X ⧸ ker (u - v)) :=
    Module.Finite.equiv (u - v).quotKerEquivRange.symm
  refine index_eq_of_eqOn u v (ker (u - v)) fun x hx => ?_
  rw [mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
  exact hx

/-- **Restriction of scalars multiplies the index by the degree.**  (No finiteness is needed: when
the kernel or cokernel is infinite-dimensional both sides use the junk value `0` for it.) -/
theorem index_restrictScalars {K : Type*} [Field K] [Algebra k K] [Module K X] [Module K Y]
    [IsScalarTower k K X] [IsScalarTower k K Y] (f : X →ₗ[K] Y) :
    (f.restrictScalars k).index = (finrank k K : ℤ) * f.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, ker_restrictScalars, range_restrictScalars,
    (Submodule.Quotient.restrictScalarsEquiv k (range f)).finrank_eq]
  have h1 : finrank k ((ker f).restrictScalars k) = finrank k (ker f) := rfl
  rw [h1, ← finrank_mul_finrank k K (ker f), ← finrank_mul_finrank k K (Y ⧸ range f)]
  push_cast
  ring

end FredholmIndex

end DartLean
