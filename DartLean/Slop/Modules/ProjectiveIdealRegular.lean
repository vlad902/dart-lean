module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific

@[expose] public section

universe u

namespace DartLean

/-! # A projective ideal containing a regular element is finitely generated

This is the classical "a projective ideal with a non-zero-divisor is invertible, hence finitely
generated" (Cartan–Eilenberg; see e.g. Kaplansky, *Commutative Rings*, Theorem 62), but the proof
below never leaves `R` — no total quotient ring is needed.

Let `s : I →ₗ[R] (I →₀ R)` split the tautological surjection `(I →₀ R) ↠ I` and let `c ∈ I` be a
non-zero-divisor.  For `y ∈ I` the two scalar actions agree, `y • c = c • y` inside `I`, so
`y * (s c)ᵢ = c * (s y)ᵢ` for every `i`.  Summing `c = Σ_{i ∈ supp (s c)} (s c)ᵢ · i` against `y`
turns `y * c` into `c * Σ_{i ∈ supp (s c)} (s y)ᵢ · i`, and cancelling the regular element `c`
exhibits `y` in the span of the **finite** set `supp (s c)`.

Used to refute `PROP_000070` (hereditary) for `RING_000105 = ∏_p ℤ_p`: an infinite product of
discrete valuation rings has a non-finitely-generated ideal that contains a non-zero-divisor. -/

variable {R : Type u} [CommRing R]

/-- **A projective ideal containing a left-regular element is finitely generated.** -/
theorem fg_of_projective_of_regular_mem (I : Ideal R) (hproj : Module.Projective R I) {c : R}
    (hcI : c ∈ I) (hc : ∀ y : R, y * c = 0 → y = 0) : I.FG := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.mp hproj
  set ĉ : I := ⟨c, hcI⟩ with hcdef
  set F : Finset I := (s ĉ).support with hF
  refine ⟨F.image (fun i : I => (i : R)), ?_⟩
  apply le_antisymm
  · -- the span is contained in `I`
    rw [Ideal.span_le]
    rintro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact i.property
  · intro y hy
    set ŷ : I := ⟨y, hy⟩ with hydef
    -- the two scalar actions on `c` and `y` agree
    have hcomm : y • ĉ = c • ŷ := by
      apply Subtype.ext
      simp [hcdef, hydef, smul_eq_mul, mul_comm]
    have hcoeff : ∀ i : I, y * (s ĉ) i = c * (s ŷ) i := by
      intro i
      have h1 : s (y • ĉ) = s (c • ŷ) := congrArg s hcomm
      rw [map_smul, map_smul] at h1
      have := congrArg (fun f : I →₀ R => f i) h1
      simpa [smul_eq_mul] using this
    -- `c` and `y` expand along their supports
    have hcsum : ∑ i ∈ F, (s ĉ) i * (i : R) = c := by
      have := hs ĉ
      have h2 : (Finsupp.linearCombination R (id : I → I) (s ĉ) : I) = ĉ := by rw [this]
      have h3 : Finsupp.linearCombination R (id : I → I) (s ĉ)
          = ∑ i ∈ F, (s ĉ) i • (i : I) := by
        rw [Finsupp.linearCombination_apply]
        simp [hF, Finsupp.sum]
      rw [h3] at h2
      have h4 := congrArg (fun z : I => (z : R)) h2
      simpa [Submodule.coe_sum, smul_eq_mul] using h4
    have hysum : ∀ (G : Finset I), (s ŷ).support ⊆ G →
        ∑ i ∈ G, (s ŷ) i * (i : R) = y := by
      intro G hG
      have := hs ŷ
      have h2 : (Finsupp.linearCombination R (id : I → I) (s ŷ) : I) = ŷ := by rw [this]
      have h3 : Finsupp.linearCombination R (id : I → I) (s ŷ)
          = ∑ i ∈ G, (s ŷ) i • (i : I) := by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_of_support_subset _ hG _ (by intro i _; simp)
      rw [h3] at h2
      have h4 := congrArg (fun z : I => (z : R)) h2
      simpa [Submodule.coe_sum, smul_eq_mul] using h4
    -- multiply the expansion of `c` by `y`, then swap using `hcoeff`
    have key : c * (∑ i ∈ F, (s ŷ) i * (i : R)) = c * y := by
      calc c * (∑ i ∈ F, (s ŷ) i * (i : R))
          = ∑ i ∈ F, (c * (s ŷ) i) * (i : R) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i ∈ F, (y * (s ĉ) i) * (i : R) := by
            exact Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
        _ = y * (∑ i ∈ F, (s ĉ) i * (i : R)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = y * c := by rw [hcsum]
        _ = c * y := mul_comm _ _
    have hcancel : (∑ i ∈ F, (s ŷ) i * (i : R)) = y := by
      have h5 : ((∑ i ∈ F, (s ŷ) i * (i : R)) - y) * c = 0 := by
        rw [sub_mul]
        have : (∑ i ∈ F, (s ŷ) i * (i : R)) * c = y * c := by
          rw [mul_comm _ c, key, mul_comm]
        rw [this, sub_self]
      exact sub_eq_zero.mp (hc _ h5)
    rw [← hcancel]
    refine Submodule.sum_mem _ fun i hi => ?_
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨i, hi, rfl⟩))

end DartLean
