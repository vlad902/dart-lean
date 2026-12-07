module

public import DartLean.Slop.CSContinuous.CSHalving
public import DartLean.Slop.ChainConditions.GoldieDimension
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.CategoryTheory.Category.Init

@[expose] public section

namespace DartLean

/-! # Uniform dimension from a decomposition into orthogonal idempotents

If `1 = e₁ + ⋯ + eₙ` in a ring `R` with the `eᵢ` orthogonal idempotents whose left ideals `Reᵢ`
are **uniform**, then `udim R R = n`.  This is the shape in which `DIM_000006` is computed for
the semisimple rings of the DART table (for `RING_000152`, `M₂(ℝ) × M₂(ℝ)`, the four `eᵢ` are
the diagonal matrix units of the two factors).

* `DartLean.MinInjKasch.isUniformSubmodule_of_isAtom` — a minimal left ideal is uniform (the `IsAtom` form of
  `isUniformSubmodule_of_isSimpleModule` of `Slop/RingTheorems/T_545.lean`);
* `isUniformSum_span_add` — the **peeling step**: `e` orthogonal to `f`, `Re` uniform and `Rf` an
  internal sum of `k` uniforms give `R(e+f)` as an internal sum of `k+1` uniforms.

The lattice facts about `Ideal.span {e}` for an idempotent `e` (`TauCeti.mem_span_singleton_iff_mul_eq_self`,
`span_singleton_le_of_mul_eq`, `disjoint_span_of_mul_eq_zero`) come from `DartLean/Slop/CSContinuous/CSHalving.lean`,
and the minimality criterion `isAtom_span_singleton` from `DartLean/Slop/Triangular/TriangularSocle.lean`.
Iterating `isUniformSum_span_add` along `1 = e₁ + (e₂ + ⋯)` and finishing with
`Ideal.span_singleton_one : Ideal.span {1} = ⊤` gives `IsUniformSum n ⊤`, hence `udim R R = n`
by `udim_eq_of_isUniformSum`.
-/

variable {R : Type*} [Ring R]

/-- **The peeling step.**  If `e, f` are orthogonal idempotents, `Re` is uniform and `Rf` is an
internal sum of `k` uniform left ideals, then `R(e+f)` is an internal sum of `k+1` of them. -/
theorem isUniformSum_span_add {e f : R} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : e * f = 0) (hfe : f * e = 0) {k : ℕ}
    (hue : IsUniformSubmodule (Ideal.span ({e} : Set R)))
    (hsf : IsUniformSum k (Ideal.span ({f} : Set R))) :
    IsUniformSum (k + 1) (Ideal.span ({e + f} : Set R)) := by
  have hs : IsIdempotentElem (e + f) := by
    unfold IsIdempotentElem
    rw [add_mul, mul_add, mul_add, he.eq, hf.eq, hef, hfe, add_zero, zero_add]
  refine ⟨Ideal.span {e}, Ideal.span {f}, hue, hsf,
    disjoint_span_of_mul_eq_zero he hf hfe, ?_⟩
  refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
  · rw [TauCeti.mem_span_singleton_iff_mul_eq_self hs] at hz
    have hze : z * e ∈ (Ideal.span ({e} : Set R)) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, he.eq])
    have hzf : z * f ∈ (Ideal.span ({f} : Set R)) :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (by rw [mul_assoc, hf.eq])
    have hsplit : z = z * e + z * f := by rw [← mul_add, hz]
    rw [hsplit]
    exact Submodule.add_mem_sup hze hzf
  · exact DartLean.BezoutKasch.span_le_span_of_mul_eq (by rw [mul_add, he.eq, hef, add_zero])
  · exact DartLean.BezoutKasch.span_le_span_of_mul_eq (by rw [mul_add, hf.eq, hfe, zero_add])

end DartLean
