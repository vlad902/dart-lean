module

public import DartLean.Slop.OreExtension.OrePolyDegree
public import DartLean.Slop.TauCetiBridge.OreExtension
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.SimpleRing.Basic
public import DartLean.Slop.Divisibility.PrincipalIdealOfLeftDiv

@[expose] public section

namespace DartLean

/-! # Left division in the Ore extension `k[t; σ, δ]`

General Ore-extension theory.  Every declaration here is stated for an arbitrary Ore extension
`OrePoly δ`; the `RING_000118` corollaries are in `DartLean/Slop/Rings/R_118/LeftDivision.lean`.
Division and principality are proved via the TauCeti Ore-extension API through
`OrePoly.equivOreExtension`. -/

namespace OrePoly

variable {K : Type u} [DivisionRing K] {σ : K →+* K} (δ : OreDerivation K σ)

/-- **Left division with remainder in `K[t; σ, δ]`** (Rowen, *Ring Theory I*, Prop. 1.6.21).

For `g ≠ 0` and any `f` there are `q, r` with `f = q * g + r` and either `r = 0` or
`deg r < deg g`.  Note the quotient stands on the **left**, which is the side that works: the
mirror statement `f = g * q + r` requires `σ` to be surjective. -/
theorem exists_leftDiv {g : OrePoly δ} (hg : g ≠ 0) (f : OrePoly δ) :
    ∃ q r : OrePoly δ, f = q * g + r ∧ (r = 0 ∨ natDegree δ r < natDegree δ g) := by
  let e := equivOreExtension δ
  have hg' : IsUnit (e g).leadingCoeff := by
    rw [leadingCoeff_equivOreExtension]
    exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero δ hg)
  obtain ⟨⟨q, r⟩, hqr, -⟩ :=
    TauCeti.OreExtension.existsUnique_eq_mul_left_add_of_isUnit_leadingCoeff
      (σ := σ.toIntAlgHom) (δ := δ.toSigmaDerivation) hg' (e f)
  refine ⟨e.symm q, e.symm r, ?_, ?_⟩
  · apply e.injective
    rw [map_add, map_mul, e.apply_symm_apply, e.apply_symm_apply, hqr.1]
  · rcases hqr.2 with hr | hr
    · exact Or.inl (by simpa using congrArg e.symm hr)
    · refine Or.inr ?_
      rw [← natDegree_equivOreExtension δ (e.symm r),
        ← natDegree_equivOreExtension δ g, e.apply_symm_apply]
      exact hr

/-- **One step of the left division algorithm** (Proposition 3).

If `deg g ≤ deg f` with `f, g ≠ 0`, there is a monomial `q` — explicitly
`q = (lc f · σ^{deg f - deg g}(lc g)⁻¹) · t^{deg f - deg g}` — for which `q * g` has the same
degree *and* the same leading coefficient as `f`, so that `f - q * g` has strictly smaller degree
(or vanishes).

The only property of `K` used is that `σ^{deg f - deg g}(lc g)` is **invertible**; `σ` is not
assumed surjective, and `δ` is arbitrary — it contributes nothing to either the degree or the
leading coefficient of a product (`OrePoly.leadingCoeff_mul`). -/
theorem exists_leftDiv_step {f g : OrePoly δ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hle : natDegree δ g ≤ natDegree δ f) :
    ∃ q : OrePoly δ, f - q * g = 0 ∨ natDegree δ (f - q * g) < natDegree δ f := by
  have _ := hf
  obtain ⟨q, r, hqr, hr⟩ := exists_leftDiv δ hg f
  refine ⟨q, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl (by rw [hqr, hr0, add_zero, sub_self])
  · refine Or.inr ?_
    rw [show f - q * g = r by rw [hqr]; abel]
    exact lt_of_lt_of_le (hr.resolve_left hr0) hle

/-- **`K[t; σ, δ]` is a left principal ideal ring** for any division ring `K`, any endomorphism
`σ` and any `σ`-derivation `δ`.

Mathlib's `Ideal R` is `Submodule R R`, i.e. the lattice of *left* ideals, so
`IsPrincipalIdealRing` is the left-handed statement.  It follows from TauCeti's instance for
`OreExtension` along `OrePoly.equivOreExtension`. -/
theorem isPrincipalIdealRing : IsPrincipalIdealRing (OrePoly δ) :=
  IsPrincipalIdealRing.of_surjective (equivOreExtension δ).symm
    (equivOreExtension δ).symm.surjective

end OrePoly

end DartLean
