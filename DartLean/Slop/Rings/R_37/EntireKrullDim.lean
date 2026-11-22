module

public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation
public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Rings.R_37.WeierstrassProduct
public import DartLean.Slop.Rings.R_37.EntireFunctions

@[expose] public section

namespace DartLean

open Filter

/-!
# The ring of entire functions has infinite Krull dimension

`R_37` (`DartLean/Slop/Rings/R_37/Def.lean`) is the ring of entire functions `ℂ → ℂ`.  DART
records its Krull dimension (`DIM_000001`) as `≥ 𝔠`; in this repo such a cell is stated as
`ringKrullDim R = ⊤`.  That the dimension is infinite is classical — Henriksen, *On the prime
ideals of the ring of entire functions*, Pacific J. Math. **3** (1953), 711–720, and *On the
ideal structure of the ring of entire functions*, Pacific J. Math. **2** (1952), 179–184; the
true value is in fact at least `2 ^ 𝔠`.

The proof here is the standard one, packaged through the abstract criterion
`ringKrullDim_eq_top_of_orderValuation` (`DartLean/Slop/Dimension/KrullDimTopOfOrderValuation.lean`):

* the family of vanishing orders at the sample points `zₙ = n + 1` gives an `ℕ`-indexed family
  of valuations `entireOrder f n = analyticOrderAt f (n + 1)` on `R_37`;
* a free ultrafilter on `ℕ` (the `Filter.hyperfilter`) turns the growth-rate comparison of these
  order profiles into a strictly decreasing chain of prime ideals — this is all done inside the
  criterion;
* the only analytic input is that *every* order profile is realized, which is Weierstrass'
  factorization theorem in the form `exists_entire_prescribed_orders`
  (`DartLean/Slop/Rings/R_37/WeierstrassProduct.lean`): the sample points `n + 1` are distinct and escape
  to infinity, so any prescription of multiplicities at them — here `n ↦ n ^ k` — is the divisor
  of some entire function.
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

/-- **The ring of entire functions has infinite Krull dimension.**  Classical (Henriksen 1952,
1953); proved here from the order valuations at the integers `1, 2, 3, …`, a free ultrafilter on
`ℕ`, and Weierstrass factorization. -/
theorem ringKrullDim_R_37_eq_top : ringKrullDim R_37 = ⊤ :=
  ringKrullDim_eq_top_of_orderValuation entireOrder entireOrder_one entireOrder_zero
    entireOrder_mul le_entireOrder_add exists_entireOrder_pow

end DartLean
