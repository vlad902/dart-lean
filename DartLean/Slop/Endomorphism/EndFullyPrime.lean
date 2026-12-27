module

public import DartLean.Slop.Endomorphism.EndFiniteRank
public import DartLean.Slop.RingProperties.P_17.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DartLean

/-! # A full linear ring of countable dimension is fully prime

DART's `PROP_000017` ("every proper two-sided ideal is prime") for `RING_000015`, with DART's own
reason *"Both proper ideals are prime"* — the two proper ideals of `End_K(V)`, `dim V = ℵ₀`, being
`0` and the finite-rank ideal `F`.

We do not need the classification of the ideal lattice, only the two facts that drive it:

* **`finiteRankIdeal_le_of_exists_ne_zero`** — a two-sided ideal containing one nonzero map
  contains *every* finite-rank map.  (A nonzero `f` produces every rank-one map as `g f h`, and a
  finite-rank map is a finite sum of rank-one maps, by taking a basis of its range.)
* **`exists_mul_mul_eq_one_of_not_fg_range`** — a map of infinite rank generates the
  unit ideal.

Given a proper `I` and `a, b ∉ I`: if `I = 0` then `a, b ≠ 0` and a pointwise choice gives `r`
with `a r b ≠ 0`; otherwise `F ≤ I`, so `a` and `b` both have non-f.g. range, `g a h = 1` and
`g' b h' = 1`, and `r = h g'` makes `g (a r b) h' = 1`, so `a r b ∉ I`. -/

namespace EndFullyPrime

universe u

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

/-- A rank-one map `v ↦ ψ v • w` lies in every two-sided ideal that contains a nonzero map. -/
theorem smulRight_mem {I : TwoSidedIdeal (Module.End K V)} {f : Module.End K V}
    (hfI : f ∈ I) (hf0 : f ≠ 0) (ψ : V →ₗ[K] K) (w : V) :
    LinearMap.smulRight ψ w ∈ I := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (LinearMap.ext hc)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
  have hfac : LinearMap.smulRight ψ w
      = (LinearMap.smulRight φ w) * f * (LinearMap.smulRight ψ x) := by
    refine LinearMap.ext fun v => ?_
    change ψ v • w = (LinearMap.smulRight φ w) (f ((LinearMap.smulRight ψ x) v))
    rw [LinearMap.smulRight_apply, LinearMap.smulRight_apply, map_smul, map_smul, smul_eq_mul,
      hφ, mul_one]
  rw [hfac]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hfI)

/-- A finite-rank endomorphism is a finite sum of rank-one maps. -/
theorem exists_sum_smulRight_of_fg {a : Module.End K V} (h : (LinearMap.range a).FG) :
    ∃ (n : ℕ) (ψ : Fin n → (V →ₗ[K] K)) (w : Fin n → V),
      a = ∑ i, LinearMap.smulRight (ψ i) (w i) := by
  have : Module.Finite K (LinearMap.range a) := Module.Finite.iff_fg.mpr h
  set B := Module.finBasis K (LinearMap.range a) with hB
  refine ⟨Module.finrank K (LinearMap.range a),
    fun i => (FunLike.evalLinearMap K (Fin (Module.finrank K (LinearMap.range a)) →₀ K) i).comp
      ((B.repr : _ ≃ₗ[K] _).toLinearMap.comp a.rangeRestrict),
    fun i => ((B i : LinearMap.range a) : V), ?_⟩
  refine LinearMap.ext fun v => ?_
  have hrep := B.sum_repr (a.rangeRestrict v)
  have hcoe := congrArg (fun z : LinearMap.range a => (z : V)) hrep
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hcoe
  rw [LinearMap.sum_apply]
  refine Eq.trans ?_ hcoe.symm
  rfl

/-- **Every two-sided ideal with a nonzero element contains all finite-rank maps.** -/
theorem finiteRankIdeal_le_of_exists_ne_zero {I : TwoSidedIdeal (Module.End K V)}
    {f : Module.End K V} (hfI : f ∈ I) (hf0 : f ≠ 0) {a : Module.End K V}
    (ha : (LinearMap.range a).FG) : a ∈ I := by
  obtain ⟨n, ψ, w, hsum⟩ := exists_sum_smulRight_of_fg ha
  rw [hsum]
  exact sum_mem fun i _ => smulRight_mem hfI hf0 (ψ i) (w i)

/-- **`End_K(V)` is fully prime when `dim V = ℵ₀`** (`PROP_000017`). -/
theorem P_17_moduleEnd (hV : Module.rank K V = Cardinal.aleph0) : P_17 (Module.End K V) := by
  intro I hI
  rw [prime_quotient_iff]
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  by_cases hI0 : ∀ f ∈ I, f = 0
  · -- `I = 0`: separate `a` and `b` pointwise
    have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem I)
    have hb0 : b ≠ 0 := fun h => hb (h ▸ zero_mem I)
    obtain ⟨v, hv⟩ : ∃ v, b v ≠ 0 := by
      by_contra hc; push Not at hc; exact hb0 (LinearMap.ext hc)
    obtain ⟨u, hu⟩ : ∃ u, a u ≠ 0 := by
      by_contra hc; push Not at hc; exact ha0 (LinearMap.ext hc)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
    have hmem := hab (LinearMap.smulRight φ u)
    have hne : a * (LinearMap.smulRight φ u) * b ≠ 0 := by
      intro hz
      have hzv : (a * (LinearMap.smulRight φ u) * b) v = 0 := by rw [hz]; rfl
      have hz2 : a ((LinearMap.smulRight φ u) (b v)) = 0 := hzv
      rw [LinearMap.smulRight_apply, hφ, one_smul] at hz2
      exact hu hz2
    exact hne (hI0 _ hmem)
  · -- `I ≠ 0`: both `a` and `b` have infinite rank
    push Not at hI0
    obtain ⟨f, hfI, hf0⟩ := hI0
    have hane : ¬ (LinearMap.range a).FG := fun h =>
      ha (finiteRankIdeal_le_of_exists_ne_zero hfI hf0 h)
    have hbne : ¬ (LinearMap.range b).FG := fun h =>
      hb (finiteRankIdeal_le_of_exists_ne_zero hfI hf0 h)
    obtain ⟨g, h, hgh⟩ := exists_mul_mul_eq_one_of_not_fg_range hV a hane
    obtain ⟨g', h', hgh'⟩ := exists_mul_mul_eq_one_of_not_fg_range hV b hbne
    have hmem := hab (h * g')
    have hone : g * (a * (h * g') * b) * h' = 1 := by
      have : g * (a * (h * g') * b) * h' = (g * a * h) * (g' * b * h') := by
        simp only [mul_assoc]
      rw [this, hgh, hgh', mul_one]
    exact hI (TwoSidedIdeal.eq_top I (hone ▸ I.mul_mem_right _ _ (I.mul_mem_left _ _ hmem)))

end EndFullyPrime

end DartLean
