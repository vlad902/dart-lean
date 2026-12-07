module

public import DartLean.Slop.Injectivity.PCI
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

/-! # Free form: countable max rings have IBN and are Ore domains on the same side

**Lemma** (`MaxRingIND.false_of_P_148_left_of_injective_endo`).  Let `R` be a countable nontrivial
left max ring and `F` a finitely generated left `R`-module with an injective endomorphism `σ` and an
element `y` with zero annihilator (`R ∙ y ≅ R`) such that `R ∙ y ∩ σ F = 0`.  This is impossible.

*Proof.*  `y, σ y, σ² y, …` span independent free cyclic submodules
(`iSupIndep_of_disjoint_range`), so they are linearly independent and
`L : R^(ℕ) → F, eᵢ ↦ σⁱ y` is injective.  Embed `R` in an injective module `E`; left max gives a
maximal submodule `N` of `E`, and `S = E ⧸ N` is simple, hence cyclic, hence countable.  Fix
`s ≠ 0` in `S` with a lift `n₀ ∈ E`.  For every `T ⊆ ℕ`, the map `R^(ℕ) → E`, `eᵢ ↦ [i ∈ T] n₀`
extends along `L` to `G_T : F → E` (injectivity of `E`).  Then `π G_T (σⁱ y) = [i ∈ T] s`, so
`T ↦ π ∘ G_T` is injective; but a map `F → S` is determined by its values on the finitely many
generators of `F`, so `Set ℕ ↪ S^k`, which is countable.  Contradiction (Cantor).

This is the argument of `MaxRingOrthogonalIdempotents` with the idempotents replaced by free summands: since every
`σⁱ y` generates a *free* cyclic module, arbitrary values in `S` can be prescribed, and no
faithfulness of `S` (hence no passage to a simple quotient ring) is needed.

**Applications.**
* `invariantBasisNumber_of_countable_of_P_148_left`: if `R^m ≅ R^n` with `n < m`, take
  `F = R^m`, `σ = (R^n ↪ R^m) ∘ (R^m ≅ R^n)` and `y` the last basis vector.
* `nonempty_oreSet_of_countable_of_P_148_left`: in a domain with `R a ∩ R b = 0`, take `F = R`,
  `σ = (· * b)` and `y = a`.
-/

namespace MaxRingIND

variable {R : Type u} [Ring R]

/-- **Free form.**  A countable nontrivial left max ring admits no finitely generated
module `F` with an injective endomorphism `σ` and a torsion-free element `y` with
`R ∙ y ∩ σ F = 0`. -/
theorem false_of_P_148_left_of_injective_endo [Countable R] [Nontrivial R] (h : P_148.left R)
    {F : Type u} [AddCommGroup F] [Module R F] [Module.Finite R F]
    (σ : F →ₗ[R] F) (hσ : Function.Injective σ) (y : F) (hy : ∀ r : R, r • y = 0 → r = 0)
    (hd : Disjoint (Submodule.span R {y}) (LinearMap.range σ)) : False := by
  classical
  have h' : ∀ (M : Type u) [AddCommGroup M] [Module R M], Nontrivial M →
      ∃ N : Submodule R M, IsCoatom N := h
  obtain ⟨E, _, _, j, hj, hEinj⟩ := exists_injective_embedding (R := R) R
  have : Nontrivial E := hj.nontrivial
  obtain ⟨N, hN⟩ := h' E inferInstance
  have : IsSimpleModule R (E ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have : Nontrivial (E ⧸ N) := IsSimpleModule.nontrivial R _
  obtain ⟨s, hs⟩ := exists_ne (0 : E ⧸ N)
  have htop : Submodule.span R {s} = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span R {s})).resolve_left (by simpa using hs)
  have hSc : Countable (E ⧸ N) := by
    refine Function.Surjective.countable (f := fun r : R => r • s) fun z => ?_
    have : z ∈ Submodule.span R {s} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨r, hr⟩
  obtain ⟨n₀, hn₀⟩ := N.mkQ_surjective s
  -- the independent family `R ∙ σⁱ y`
  let v : ℕ → F := fun i => (σ ^ i) y
  have hσi : ∀ i : ℕ, Function.Injective (σ ^ i) := fun i => by
    rw [FunLike.coe_pow_eq_iterate]; exact hσ.iterate i
  let Y : ℕ → Submodule R F := fun i => Submodule.span R {v i}
  have hY : iSupIndep Y := by
    refine iSupIndep_of_disjoint_range σ hσ hd Y (by simp [Y, v]) fun i => ?_
    simp only [Y, Submodule.map_span, Set.image_singleton, v]
    rw [pow_succ', mul_apply_eq_comp]
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro t g hg i hi
    have h0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Y).mp hY t (fun i => g i • v i)
      (fun i _ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hg i hi
    refine hy (g i) (hσi i ?_)
    rw [map_smul, map_zero]
    exact h0
  let L : (ℕ →₀ R) →ₗ[R] F := Finsupp.linearCombination R v
  have hL : Function.Injective L := hli
  let g : Set ℕ → ((ℕ →₀ R) →ₗ[R] E) := fun T =>
    Finsupp.linearCombination R (fun i => if i ∈ T then n₀ else 0)
  have hB := Module.Baer.of_injective hEinj
  choose G hG using fun T => hB.extension_property L hL (g T)
  have hval : ∀ T i, N.mkQ (G T (v i)) = if i ∈ T then s else 0 := by
    intro T i
    have h1 : G T (L (Finsupp.single i 1)) = g T (Finsupp.single i 1) :=
      LinearMap.congr_fun (hG T) _
    simp only [L, g, Finsupp.linearCombination_single, one_smul] at h1
    rw [h1]
    split_ifs <;> simp [hn₀]
  obtain ⟨k, gen, hgen⟩ := Module.Finite.exists_fin (R := R) (M := F)
  let Φ : Set ℕ → (Fin k → E ⧸ N) := fun T j => N.mkQ (G T (gen j))
  have hΦ : Function.Injective Φ := by
    intro T T' hTT'
    have hext : N.mkQ ∘ₗ G T = N.mkQ ∘ₗ G T' :=
      LinearMap.ext_on_range hgen fun j => congrFun hTT' j
    ext i
    have h1 := LinearMap.congr_fun hext (v i)
    simp only [LinearMap.comp_apply, hval] at h1
    by_cases hi : i ∈ T <;> by_cases hi' : i ∈ T' <;> simp [hi, hi', hs, Ne.symm hs] at h1 ⊢
  have hcs : Countable (Set ℕ) := hΦ.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

/-- `R^m ≇ R^n` for `n < m` over a countable nontrivial left max ring. -/
theorem false_of_linearEquiv_of_P_148_left [Countable R] [Nontrivial R] (h : P_148.left R)
    {n m : ℕ} (hlt : n < m) (e : (Fin m → R) ≃ₗ[R] (Fin n → R)) : False := by
  classical
  let ι : (Fin n → R) →ₗ[R] (Fin m → R) :=
    { toFun := fun x j => if hj : (j : ℕ) < n then x ⟨j, hj⟩ else 0
      map_add' := fun x z => by
        funext j
        by_cases hj : (j : ℕ) < n <;> simp [hj]
      map_smul' := fun r x => by
        funext j
        by_cases hj : (j : ℕ) < n <;> simp [hj] }
  have hι : Function.Injective ι := by
    intro x z hxz
    funext i
    have := congrFun hxz ⟨i, i.isLt.trans hlt⟩
    simpa [ι] using this
  let last : Fin m := ⟨n, hlt⟩
  refine false_of_P_148_left_of_injective_endo h (ι ∘ₗ e.toLinearMap) (hι.comp e.injective)
    (Pi.single last 1) (fun r hr => by simpa using congrFun hr last) ?_
  rw [Submodule.disjoint_def]
  rintro x hx ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  have hlast : (ι (e z)) last = 0 := by simp [ι, last]
  have hr0 : r = 0 := by
    have := congrFun hr last
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hlast] at this
    simpa using this
  rw [← hr, hr0, zero_smul]

/-- **A countable nontrivial left max ring has IBN.** -/
theorem invariantBasisNumber_of_countable_of_P_148_left [Countable R] [Nontrivial R]
    (h : P_148.left R) : InvariantBasisNumber R := by
  refine ⟨fun {n m} e => ?_⟩
  by_contra hnm
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · exact false_of_linearEquiv_of_P_148_left h hlt e.symm
  · exact false_of_linearEquiv_of_P_148_left h hlt e

/-- Right-handed mirror of `invariantBasisNumber_of_countable_of_P_148_left`. -/
theorem invariantBasisNumber_of_countable_of_P_148_right [Countable R] [Nontrivial R]
    (h : P_148.right R) : InvariantBasisNumber R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact MulOpposite.invariantBasisNumber_iff.mp
    (invariantBasisNumber_of_countable_of_P_148_left (R := Rᵐᵒᵖ) h)

/-- **A countable left max domain is left Ore**. -/
theorem nonempty_oreSet_of_countable_of_P_148_left [Countable R] [IsDomain R]
    (h : P_148.left R) : Nonempty (OreLocalization.OreSet (nonZeroDivisors R)) := by
  rw [OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors]
  intro r s
  by_cases hr : r = 0
  · exact ⟨0, 1, by simp [hr]⟩
  by_contra hcon
  push Not at hcon
  have hs : (s : R) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  refine false_of_P_148_left_of_injective_endo h (LinearMap.toSpanSingleton R R (s : R))
    (fun a b hab => mul_right_cancel₀ hs (by simpa using hab)) r
    (fun c hc => (mul_eq_zero.mp hc).resolve_right hr) ?_
  rw [Submodule.disjoint_def]
  rintro x hx ⟨z, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hc ⊢
  by_contra hz
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hc
    exact hz hc.symm
  exact hcon z ⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩ hc

/-- Right-handed mirror of `nonempty_oreSet_of_countable_of_P_148_left`. -/
theorem nonempty_oreSet_op_of_countable_of_P_148_right [Countable R] [IsDomain R]
    (h : P_148.right R) : Nonempty (OreLocalization.OreSet (nonZeroDivisors Rᵐᵒᵖ)) := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact nonempty_oreSet_of_countable_of_P_148_left (R := Rᵐᵒᵖ) h

end MaxRingIND

end DartLean
