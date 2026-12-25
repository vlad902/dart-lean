module

public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation
public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Rings.R_37.WeierstrassProduct
public import DartLean.Slop.Rings.R_37.EntireFunctions

@[expose] public section

namespace DartLean

open Filter

/-!
# Vanishing-order profiles of entire functions

For the ring `R_37` of entire functions `ℂ → ℂ`, the vanishing orders at the sample points `n + 1`
give an `ℕ`-indexed family of valuations `entireOrder f n = analyticOrderAt f (n + 1)`.  Every
growth profile `n ↦ n ^ k` is realized (`exists_entireOrder_pow`), by Weierstrass' factorization
theorem in the form `exists_entire_prescribed_orders`
(`DartLean/Slop/Rings/R_37/WeierstrassProduct.lean`): the sample points are distinct and escape to
infinity.

These are the inputs to the growth-rate primes `orderIdeal`
(`DartLean/Slop/Dimension/KrullDimTopOfOrderValuation.lean`), an infinite strictly decreasing chain
of primes of `R_37`, which `DartLean/Slop/Rings/R_37/Properties.lean` uses.  The construction is
Henriksen's: *On the prime ideals of the ring of entire functions*, Pacific J. Math. **3** (1953),
711–720, and *On the ideal structure of the ring of entire functions*, Pacific J. Math. **2**
(1952), 179–184.
-/

/-- The order profile of an entire function, sampled at the points `1, 2, 3, …`:
`entireOrder f n` is the vanishing order of `f` at `n + 1`. -/
noncomputable def entireOrder (f : R_37) (n : ℕ) : ℕ∞ :=
  analyticOrderAt (f : ℂ → ℂ) ((n : ℂ) + 1)

theorem entireOrder_one (n : ℕ) : entireOrder 1 n = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr (by simp))

theorem entireOrder_zero (n : ℕ) : entireOrder 0 n = ⊤ :=
  analyticOrderAt_eq_top.mpr (by filter_upwards with z using by simp)

theorem entireOrder_mul (f g : R_37) (n : ℕ) :
    entireOrder (f * g) n = entireOrder f n + entireOrder g n := by
  have h : ((f * g : R_37) : ℂ → ℂ) = (f : ℂ → ℂ) * (g : ℂ → ℂ) := rfl
  simp only [entireOrder, h]
  exact R_37.analyticOrderAt_mul (R_37.differentiable f) (R_37.differentiable g) _

theorem le_entireOrder_add (f g : R_37) (n : ℕ) :
    min (entireOrder f n) (entireOrder g n) ≤ entireOrder (f + g) n := by
  have h : ((f + g : R_37) : ℂ → ℂ) = (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
  simp only [entireOrder, h]
  exact R_37.le_analyticOrderAt_add_entire _ _ _

/-- The sample points `zₙ = n + 1` are pairwise distinct. -/
theorem entireSample_injective : Function.Injective (fun n : ℕ => (n : ℂ) + 1) := by
  intro a b h
  simpa using h

/-- The sample points `zₙ = n + 1` escape to infinity. -/
theorem entireSample_tendsto :
    Tendsto (fun n : ℕ => ‖(n : ℂ) + 1‖) atTop atTop := by
  have hnorm : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    intro n
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
    push_cast
    ring
  simp only [hnorm]
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- **Weierstrass input.**  Every polynomial growth profile `n ↦ n ^ k` is the order profile of
an entire function: prescribe a zero of multiplicity `n ^ k` at each sample point `n + 1`. -/
theorem exists_entireOrder_pow (k : ℕ) :
    ∃ f : R_37, ∀ n, entireOrder f n = ((n ^ k : ℕ) : ℕ∞) := by
  obtain ⟨f, hf, -, hord⟩ := exists_entire_prescribed_orders (fun n : ℕ => (n : ℂ) + 1)
    entireSample_injective entireSample_tendsto (fun n => n ^ k)
  exact ⟨⟨f, hf⟩, fun n => hord n⟩

end DartLean
