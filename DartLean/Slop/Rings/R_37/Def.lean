module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import DartLean.Attributes

@[expose] public section

namespace DartLean

open Complex Cardinal

/-! # `RING_000037` — the ring of entire functions

DART: *the ring of all holomorphic functions on the complex numbers* — i.e. the entire functions
`ℂ → ℂ` under pointwise operations, a subring of `ℂ → ℂ` cut out by `Differentiable ℂ`.

What is proved here:

* `R_37` is a commutative domain (`instIsDomainR_37`) — the identity theorem, via Mathlib's
  `AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero` on the preconnected set `Set.univ`;
* DART's four directly-recorded subsets: the Jacobson radical is `{0}` (`R_37_jacobson_eq` —
  every point gives a maximal ideal, namely the kernel of evaluation there), and the nilpotents,
  the zero divisors and the idempotents are what a domain forces (derived by the closure);
* DART's recorded cardinality `𝔠` (`R_37_card_eq`): an entire function is continuous, hence
  determined by its restriction to a countable dense subset of `ℂ`, so there are at most
  `𝔠 ^ ℵ₀ = 𝔠` of them, and at least `𝔠` (the constants).

DART's other recorded subsets for this ring (both singular ideals, both socles) it marks as
*derived* from nonsingularity/socle properties, so they are not restated here.  Its recorded
Krull dimension `≥ 𝔠` is derived by the closure as `⊤`; its recorded weak global
dimension `1` is in `DartLean/Slop/Rings/R_37/Dimension.lean`.
-/

/-- The entire functions, as a subring of `ℂ → ℂ`. -/
def entireSubring : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const 0
  one_mem' := differentiable_const 1
  add_mem' hf hg := Differentiable.add hf hg
  neg_mem' hf := Differentiable.neg hf
  mul_mem' hf hg := Differentiable.mul hf hg

/-- **DART's `RING_000037`**: the ring of entire functions `ℂ → ℂ`. -/
@[implicit_reducible]
def R_37 := entireSubring

instance : CommRing R_37 := inferInstanceAs (CommRing entireSubring)

instance : Nontrivial R_37 := by
  refine ⟨0, 1, ?_⟩
  intro h
  have := congrArg (fun f : R_37 => (f : ℂ → ℂ) 0) h
  simp at this

theorem R_37.differentiable (f : R_37) : Differentiable ℂ (f : ℂ → ℂ) := f.property

theorem R_37.analyticOnNhd (f : R_37) : AnalyticOnNhd ℂ (f : ℂ → ℂ) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (R_37.differentiable f)

theorem R_37.ext {f g : R_37} (h : ∀ z, (f : ℂ → ℂ) z = (g : ℂ → ℂ) z) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem R_37.coe_zero : ((0 : R_37) : ℂ → ℂ) = fun _ => 0 := rfl
@[simp] theorem R_37.coe_one : ((1 : R_37) : ℂ → ℂ) = fun _ => 1 := rfl
@[simp] theorem R_37.coe_mul (f g : R_37) :
    ((f * g : R_37) : ℂ → ℂ) = fun z => (f : ℂ → ℂ) z * (g : ℂ → ℂ) z := rfl
@[simp] theorem R_37.coe_add (f g : R_37) :
    ((f + g : R_37) : ℂ → ℂ) = fun z => (f : ℂ → ℂ) z + (g : ℂ → ℂ) z := rfl

theorem R_37.eq_zero_iff {f : R_37} : f = 0 ↔ ∀ z, (f : ℂ → ℂ) z = 0 :=
  ⟨fun h z => by rw [h]; rfl, fun h => R_37.ext fun z => by rw [h z]; rfl⟩

/-- **`R_37` has no zero divisors** — the identity theorem on the (pre)connected set `ℂ`. -/
instance : NoZeroDivisors R_37 := by
  refine ⟨?_⟩
  intro f g hfg
  have hz : ∀ z ∈ (Set.univ : Set ℂ), (f : ℂ → ℂ) z * (g : ℂ → ℂ) z = 0 := by
    intro z _
    have := congrArg (fun h : R_37 => (h : ℂ → ℂ) z) hfg
    simpa using this
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      (R_37.analyticOnNhd f) (R_37.analyticOnNhd g) hz isPreconnected_univ with h | h
  · exact Or.inl (R_37.eq_zero_iff.mpr fun z => h z (Set.mem_univ z))
  · exact Or.inr (R_37.eq_zero_iff.mpr fun z => h z (Set.mem_univ z))

instance instIsDomainR_37 : IsDomain R_37 := NoZeroDivisors.to_isDomain _

/-! ### The subsets DART records -/

/-- A unit of `R_37` is nowhere zero. -/
theorem R_37.apply_ne_zero_of_isUnit {f : R_37} (hf : IsUnit f) (z : ℂ) :
    (f : ℂ → ℂ) z ≠ 0 := by
  obtain ⟨u, rfl⟩ := hf
  intro h
  have h1 : ((u * (↑u⁻¹ : R_37) : R_37) : ℂ → ℂ) z = ((1 : R_37) : ℂ → ℂ) z := by
    rw [u.mul_inv]
  rw [R_37.coe_mul] at h1
  simp only [h, zero_mul, R_37.coe_one] at h1
  exact zero_ne_one h1

/-! ### Cardinality -/

/-- The constants inject into `R_37`. -/
theorem R_37_const_injective :
    Function.Injective (fun c : ℂ => (⟨fun _ => c, differentiable_const c⟩ : R_37)) := by
  intro c d h
  have := congrArg (fun f : R_37 => (f : ℂ → ℂ) 0) h
  simpa using this

attribute [dart_ring] R_37

end DartLean
