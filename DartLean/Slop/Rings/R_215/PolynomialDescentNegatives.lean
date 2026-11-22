module

public import DartLean.Slop.Excellence.PolynomialRegularLocus
public import DartLean.Slop.Socle.IdempotentSplitting
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import Mathlib.RingTheory.Spectrum.Prime.IsOpenComapC

@[expose] public section

namespace DartLean

open Polynomial nonZeroDivisors

/-! # Negative cells that pass from `A` to `A[X]`

* `R_215.not_P_85_left`: an infinite independent family of nonzero ideals `I_n` of `A`
  extends to the independent family `I_n[X]` (coefficientwise), so infinite uniform dimension
  passes to `A[X]`.
* `R_215.P_155_of_injective`: Armendariz passes to subrings (apply the injective hom
  coefficientwise); in particular `¬ P_155 A → ¬ P_155 A[X]`.
* `R_215.socle_eq_bot`: for nontrivial commutative `A`, `soc(A[X]) = 0`: `f ≠ 0` and `Xf`
  generate different ideals, since `f = gXf` would give `f(1 - gX) = 0` with `1 - gX` a
  nonzerodivisor (McCoy: its constant coefficient is `1`).
* `R_215.isOpen_regularLocus`, `R_215.exists_open_regular`: J-1 and J-0 descend from
  `A[X]` to `A`, because `Reg(A[X])` is the preimage of `Reg(A)`
  (`regularLocus_polynomial`) and `Spec A[X] → Spec A` is open and surjective. -/

namespace R_215

universe u

variable {A : Type u} [CommRing A]

/-- **Infinite uniform dimension passes from `A` to `A[X]`.** -/
theorem not_P_85_left (h : ¬ P_85.left A) : ¬ P_85.left A[X] := by
  intro hX
  apply h
  intro ⟨f, hne, hind⟩
  apply hX
  refine ⟨fun n => Ideal.map (C : A →+* A[X]) (f n), fun n hbot => hne n ?_, ?_⟩
  · simp only at hbot
    rw [eq_bot_iff]
    intro a ha
    have hC : (C a : A[X]) ∈ Ideal.map (C : A →+* A[X]) (f n) := Ideal.mem_map_of_mem _ ha
    rw [hbot, Submodule.mem_bot, C_eq_zero] at hC
    rw [Submodule.mem_bot]
    exact hC
  · rw [iSupIndep_def]
    intro i
    have hle : (⨆ (j : ℕ) (_ : j ≠ i), Ideal.map (C : A →+* A[X]) (f j))
        ≤ Ideal.map (C : A →+* A[X]) (⨆ (j : ℕ) (_ : j ≠ i), f j) :=
      iSup₂_le fun j hj => Ideal.map_mono (le_iSup₂ (f := fun j (_ : j ≠ i) => f j) j hj)
    refine Disjoint.mono_right hle ?_
    rw [Submodule.disjoint_def]
    intro p hp hp'
    rw [Ideal.mem_map_C_iff] at hp hp'
    ext n
    rw [coeff_zero]
    have hd := (iSupIndep_def.mp hind) i
    exact (Submodule.disjoint_def.mp hd) _ (hp n) (hp' n)

/-- **Armendariz passes to subrings.** -/
theorem P_155_of_injective {B : Type*} [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ)
    (h : P_155 B) : P_155 A := by
  intro f g hfg i j
  have hmap : f.map φ * g.map φ = 0 := by rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have := h _ _ hmap i j
  rw [coeff_map, coeff_map, ← map_mul] at this
  exact hφ (this.trans (map_zero φ).symm)

/-- **Non-Armendariz passes from `A` to `A[X]`.** -/
theorem not_P_155 (h : ¬ P_155 A) : ¬ P_155 A[X] := fun hX =>
  h (P_155_of_injective C C_injective hX)

/-- `1 - gX` is a nonzerodivisor of `A[X]` (McCoy). -/
theorem one_sub_mul_X_mem_nonZeroDivisors (g : A[X]) : (1 - g * X) ∈ A[X]⁰ := by
  by_contra hmem
  obtain ⟨a, ha, h0⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hmem
  have := congrArg (fun p => p.coeff 0) h0
  simp only [AddMonoidAlgebra.coeff_smul_apply, coeff_sub, AddMonoidAlgebra.coeff_one_zero, mul_coeff_zero, coeff_X_zero, mul_zero,
    sub_zero, smul_eq_mul, mul_one, coeff_zero] at this
  exact ha this

/-- **`A[X]` has zero socle** for nontrivial commutative `A`. -/
theorem socle_eq_bot [Nontrivial A] : Ring.socle A[X] = ⊥ := by
  refine socle_eq_bot_of_exists_lt fun f hf => ⟨X * f, ⟨X, rfl⟩, fun h0 => hf ?_, fun r hr => ?_⟩
  · ext n
    have := congrArg (fun p => p.coeff (n + 1)) h0
    simpa [coeff_X_mul] using this
  · have h1 : f * (1 - r * X) = 0 := by
      rw [mul_sub, mul_one]
      nth_rewrite 1 [hr]
      ring
    exact hf ((mem_nonZeroDivisors_iff_right.mp (one_sub_mul_X_mem_nonZeroDivisors r)) f h1)

/-- **J-1 descends from `A[X]` to `A`.** -/
theorem isOpen_regularLocus (h : IsOpen (regularLocus A[X])) : IsOpen (regularLocus A) := by
  have := AlgebraicGeometry.Polynomial.isOpenMap_comap_C (R := A) _ h
  rwa [regularLocus_polynomial, Set.image_preimage_eq _ (comap_C_surjective A)] at this

/-- **J-0 descends from `A[X]` to `A`.** -/
theorem exists_open_regular
    (h : ∃ U : Set (PrimeSpectrum A[X]), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus A[X]) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus A := by
  obtain ⟨U, hU, hne, hsub⟩ := h
  refine ⟨PrimeSpectrum.comap (C : A →+* A[X]) '' U, AlgebraicGeometry.Polynomial.isOpenMap_comap_C _ hU,
    hne.image _, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have := hsub hp
  rw [regularLocus_polynomial] at this
  exact this

end R_215

end DartLean
