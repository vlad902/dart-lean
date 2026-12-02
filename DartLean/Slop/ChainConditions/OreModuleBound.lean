module

public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Ore localization of modules with a uniform generator bound

A uniform bound on the number of generators of finitely generated left
submodules bounds the dimension after localization. A surjective
endomorphism therefore has left torsion kernel.
-/

namespace DartLean.OreModuleBound

open OreLocalization

variable {F M : Type*} [Ring F] [IsDomain F] [OreSet (nonZeroDivisors F)]
  [AddCommGroup M] [Module F M]

local notation "S" => nonZeroDivisors F
local notation "D" => OreLocalization S F
local notation "V" => OreLocalization S M

omit [IsDomain F] in
/-- Extend a left-linear endomorphism to fractions by acting on numerators. -/
def extendEnd (f : M →ₗ[F] M) : V →ₗ[D] V where
  toFun := liftExpand (fun x s : _ => f x /ₒ s) fun x t s ht => by
    rw [map_smul]
    exact OreLocalization.expand (f x) s t ht
  map_add' x y := by
    induction x with | _ x s
    induction y with | _ y t
    rw [oreDiv_add_oreDiv]
    simp only [liftExpand_of, map_add, Submonoid.smul_def, map_smul]
    exact (oreDiv_add_oreDiv (r := f x) (r' := f y) (s := s) (s' := t)).symm
  map_smul' a x := by
    induction a with | _ a s
    induction x with | _ x t
    rw [RingHom.id_apply, oreDiv_smul_oreDiv]
    simp only [liftExpand_of, map_smul]
    exact (oreDiv_smul_oreDiv (r₁ := a) (r₂ := f x) (s₁ := s) (s₂ := t)).symm

omit [IsDomain F] in
@[simp] theorem extendEnd_apply (f : M →ₗ[F] M) (x : M) (s : S) :
    extendEnd f (x /ₒ s) = f x /ₒ s := rfl

/-- A spanning family with a uniform bound stays a spanning family after
passing to fractions. -/
theorem finite_of_uniform_span {n : ℕ}
    (hgen : ∀ L : Submodule F M, L.FG → ∃ w : Fin n → M,
      Submodule.span F (Set.range w) = L) : Module.Finite D V := by
  classical
  by_contra hn
  let b := Module.Free.chooseBasis D V
  have : Infinite (Module.Free.ChooseBasisIndex D V) :=
    not_finite_iff_infinite.mp fun h => hn (Module.Finite.of_basis b)
  let e := (Fin.valEmbedding : Fin (n + 1) ↪ ℕ).trans (Infinite.natEmbedding (Module.Free.ChooseBasisIndex D V))
  let v : Fin (n + 1) → V := b ∘ e
  have hv : LinearIndependent D v := b.linearIndependent.comp e e.injective
  have hfrac (i : Fin (n + 1)) : ∃ (x : M) (s : S), v i = x /ₒ s := by
    induction v i with | _ x s => exact ⟨x, s, rfl⟩
  choose x s hxs using hfrac
  let L : Submodule F M := Submodule.span F (Set.range x)
  obtain ⟨w, hw⟩ := hgen L (Submodule.fg_span (Set.finite_range x))
  let W : Submodule D V := Submodule.span D (Set.range fun j => w j /ₒ (1 : S))
  have hW (y : M) (hy : y ∈ L) : y /ₒ (1 : S) ∈ W := by
    rw [← hw] at hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨j, rfl⟩
    | zero => rw [zero_oreDiv]; exact W.zero_mem
    | add y z _ _ hy hz => rw [← add_oreDiv]; exact W.add_mem hy hz
    | smul a y _ hy =>
      rw [← smul_oreDiv_one, ← smul_one_oreDiv_one_smul]
      exact W.smul_mem _ hy
  have hmem (i : Fin (n + 1)) : v i ∈ W := by
    have hh := W.smul_mem ((1 : F) /ₒ s i) (hW (x i) (Submodule.subset_span ⟨i, rfl⟩))
    rw [oreDiv_smul_char 1 (x i) (s i) 1 1 1 (by simp), one_smul, one_mul] at hh
    exact hxs i ▸ hh
  let v' : Fin (n + 1) → W := fun i => ⟨v i, hmem i⟩
  have hv' : LinearIndependent D v' := LinearIndependent.of_comp W.subtype hv
  have : Module.Finite D W := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
  have hlo : n + 1 ≤ Module.finrank D W := by simpa using hv'.fintype_card_le_finrank
  have hhi : Module.finrank D W ≤ n := by
    have hh := finrank_range_le_card (R := D) (fun j => w j /ₒ (1 : S))
    change Module.finrank D W ≤ Fintype.card (Fin n) at hh
    simpa using hh
  exact (Nat.not_succ_le_self n) (hlo.trans hhi)

/-- An element killed by a surjective left-linear endomorphism is left
torsion when the finitely generated submodules have a uniform generator bound. -/
theorem torsion_of_surjective_end {n : ℕ}
    (hgen : ∀ L : Submodule F M, L.FG → ∃ w : Fin n → M,
      Submodule.span F (Set.range w) = L)
    (f : M →ₗ[F] M) (hf : Function.Surjective f) {x : M} (hx : f x = 0) :
    ∃ a : F, a ≠ 0 ∧ a • x = 0 := by
  have : Module.Finite D V := finite_of_uniform_span hgen
  have hsurj : Function.Surjective (extendEnd f) := by
    intro y
    induction y with
    | _ y s =>
      obtain ⟨z, rfl⟩ := hf y
      exact ⟨z /ₒ s, rfl⟩
  have hinj := LinearMap.injective_iff_surjective.mpr hsurj
  have hzero : (x /ₒ (1 : S) : V) = 0 :=
    hinj (by rw [extendEnd_apply, hx, zero_oreDiv, map_zero])
  rw [← zero_oreDiv (1 : S), oreDiv_eq_iff] at hzero
  obtain ⟨u, a, hu, ha⟩ := hzero
  simp only [Submonoid.coe_one, mul_one] at ha
  exact ⟨a, ha ▸ (mem_nonZeroDivisors_iff_ne_zero.mp u.property), by simpa using hu.symm⟩

end DartLean.OreModuleBound
