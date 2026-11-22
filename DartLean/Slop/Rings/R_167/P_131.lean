module

public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Rings.R_167.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000167` (`ℤ[x₀, x₁, x₂, …]`) is **not** catenary (`PROP_000131`)

DART records `PROP_000131` **false** for `RING_000167` (the informal reason is a non-catenary
homomorphic image, e.g. a countable valuation ring with no saturated chain from `0`).
In the *pair-local* reading that `P_131` formalizes (see the erratum in
`DartLean/Slop/RingProperties/P_131/Def.lean`) the failure is much more elementary and needs no
homomorphic image at all: catenarity bounds the length of every chain between a fixed pair of
primes by the length of the saturated chain between them
(`IsCatenaryOrder.length_le_of_isSaturatedChain`, `DartLean/Slop/Dimension/CatenaryChainBound.lean`), and
between `p₀ = ker(x_i ↦ x_i) = (0)` and `𝔪 = (x₀, x₁, x₂, …)` there are chains of every length:

```
ker τ₀ ⊊ ker τ₁ ⊊ ker τ₂ ⊊ ⋯ ⊊ ker τₙ ⊊ 𝔪,     τₖ : xᵢ ↦ (if i < k then 0 else xᵢ).
```

Each `ker τₖ` is prime because `τₖ` lands in a domain; the inclusions are strict because
`x_k ∈ ker τ_{k+1} ∖ ker τₖ`, and `ker τₖ ⊆ 𝔪` because evaluation at `0` factors through `τₖ`.

(Only *ordinary* chains are needed — no covering relations, which is what makes this cheap.
The infinite chain of *covers* `(0) ⋖ (x₁) ⋖ (x₁,x₂) ⋖ ⋯` says the
same thing but would require height computations in a non-Noetherian ring.) -/

/-- `τₖ : ℤ[x₁, x₂, …] → ℤ[x₁, x₂, …]` sends the first `k` variables to `0` and fixes the rest. -/
noncomputable def trunc167 (k : ℕ) : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
  eval₂Hom C fun i => if i < k then 0 else X i

@[simp] theorem trunc167_C (k : ℕ) (r : ℤ) : trunc167 k (C r) = C r := by simp [trunc167]

@[simp] theorem trunc167_X (k i : ℕ) : trunc167 k (X i) = if i < k then 0 else X i := by
  simp [trunc167]

/-- `κₖ` sends the single variable `x_k` to `0` and fixes the rest. -/
noncomputable def kill167 (k : ℕ) : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
  eval₂Hom C fun i => if i = k then 0 else X i

@[simp] theorem kill167_C (k : ℕ) (r : ℤ) : kill167 k (C r) = C r := by simp [kill167]

@[simp] theorem kill167_X (k i : ℕ) : kill167 k (X i) = if i = k then 0 else X i := by
  simp [kill167]

theorem kill167_comp_trunc167 (k : ℕ) : (kill167 k).comp (trunc167 k) = trunc167 (k + 1) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [RingHom.comp_apply, trunc167_X]
    by_cases h1 : i < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = k
      · simp [h2]
      · simp [h1, h2, show ¬ (i < k + 1) by omega]

/-- Evaluation at `0` factors through every `τₖ`. -/
theorem eval167_comp_trunc167 (k : ℕ) :
    (eval fun _ : ℕ => (0 : ℤ)).comp (trunc167 k) = eval fun _ : ℕ => (0 : ℤ) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [RingHom.comp_apply, trunc167_X, eval_X]
    split_ifs <;> simp

/-- The prime `ker τₖ` of `ℤ[x₁, x₂, …]`. -/
noncomputable def spec167 (k : ℕ) : PrimeSpectrum (MvPolynomial ℕ ℤ) :=
  ⟨RingHom.ker (trunc167 k), RingHom.ker_isPrime _⟩

/-- The maximal ideal `𝔪 = (x₁, x₂, …)`, as the kernel of evaluation at `0`. -/
noncomputable def specM167 : PrimeSpectrum (MvPolynomial ℕ ℤ) :=
  ⟨RingHom.ker (eval fun _ : ℕ => (0 : ℤ)), RingHom.ker_isPrime _⟩

theorem X_notMem_spec167 (k : ℕ) : X k ∉ (spec167 k).asIdeal := by
  have hX : trunc167 k (X k) = X k := by simp
  simp only [spec167, RingHom.mem_ker, hX]
  exact X_ne_zero k

theorem spec167_lt_succ (k : ℕ) : spec167 k < spec167 (k + 1) := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec167, RingHom.mem_ker] at hf ⊢
    rw [← kill167_comp_trunc167, RingHom.comp_apply, hf, map_zero]
  · refine X_notMem_spec167 k ?_
    rw [hcon]
    simp [spec167, RingHom.mem_ker]

theorem spec167_lt_specM167 (k : ℕ) : spec167 k < specM167 := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec167, specM167, RingHom.mem_ker] at hf ⊢
    rw [← eval167_comp_trunc167 k, RingHom.comp_apply, hf, map_zero]
  · refine X_notMem_spec167 k ?_
    rw [hcon]
    simp [specM167, RingHom.mem_ker]

/-- The chain `ker τ₀ ⊊ ⋯ ⊊ ker τₙ ⊊ 𝔪`, of length `n + 1`, from the *fixed* pair
`(ker τ₀, 𝔪)`. -/
noncomputable def chain167 (n : ℕ) : LTSeries (PrimeSpectrum (MvPolynomial ℕ ℤ)) where
  length := n + 1
  toFun i := if (i : ℕ) ≤ n then spec167 i else specM167
  step i := by
    have hc : ((i.castSucc : Fin (n + 2)) : ℕ) = (i : ℕ) := rfl
    have hs : ((i.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := rfl
    have hle : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [hc, hs, hle, ite_true]
    by_cases h : (i : ℕ) + 1 ≤ n
    · simpa [h] using spec167_lt_succ (i : ℕ)
    · simpa [h] using spec167_lt_specM167 (i : ℕ)

/-- **`Spec ℤ[x₁, x₂, …]` is not catenary.** -/
theorem not_isCatenaryOrder_R_167 : ¬ IsCatenaryOrder (PrimeSpectrum R_167) := by
  refine not_isCatenaryOrder_of_unbounded_chains (p := spec167 0) (q := specM167) fun n => ?_
  refine ⟨chain167 n, ?_, ?_, Nat.le_succ n⟩
  · change (if ((0 : Fin (n + 2)) : ℕ) ≤ n then spec167 ((0 : Fin (n + 2)) : ℕ) else specM167)
      = spec167 0
    simp
  · change (if ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) ≤ n then
      spec167 ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) else specM167) = specM167
    simp

/-- DART records `PROP_000131` (catenary) as **false** for `RING_000167`. -/
@[dart_ring_property]
theorem not_P_131_R_167 : ¬ P_131 R_167 := by
  rintro ⟨hc, hcat⟩
  exact not_isCatenaryOrder_R_167 hcat

end DartLean
