module

public import DartLean.Slop.Dimension.CatenaryChainBound
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # `RING_000088` (`ℝ[x₁, x₂, x₃, …]`) is **not** catenary (`PROP_000131`)

DART records `PROP_000131` **false** for `RING_000088`, with the reason *"there is a homomorphic
image of this ring that is noncatenary"* (the Nagata-style construction).  In the *pair-local*
reading that `P_131` formalizes (see the erratum in
`DartLean/Slop/RingProperties/P_131/Def.lean`) the failure is much more elementary and needs no
homomorphic image at all: catenarity bounds the length of every chain between a fixed pair of
primes by the length of the saturated chain between them
(`IsCatenaryOrder.length_le_of_isSaturatedChain`, `DartLean/Slop/Dimension/CatenaryChainBound.lean`), and
between `p₀ = ker(x_i ↦ x_i) = (0)` and `𝔪 = (x₁, x₂, x₃, …)` there are chains of every length:

```
ker τ₀ ⊊ ker τ₁ ⊊ ker τ₂ ⊊ ⋯ ⊊ ker τₙ ⊊ 𝔪,     τₖ : xᵢ ↦ (if i < k then 0 else xᵢ).
```

Each `ker τₖ` is prime because `τₖ` lands in a domain; the inclusions are strict because
`x_k ∈ ker τ_{k+1} ∖ ker τₖ`, and `ker τₖ ⊆ 𝔪` because evaluation at `0` factors through `τₖ`.

(Only *ordinary* chains are needed — no covering relations, which is what makes this cheap.
The infinite chain of *covers* `(0) ⋖ (x₁) ⋖ (x₁,x₂) ⋖ ⋯` says the
same thing but would require height computations in a non-Noetherian ring.) -/

/-- `τₖ : ℝ[x₁, x₂, …] → ℝ[x₁, x₂, …]` sends the first `k` variables to `0` and fixes the rest. -/
noncomputable def trunc88 (k : ℕ) : MvPolynomial ℕ ℝ →+* MvPolynomial ℕ ℝ :=
  eval₂Hom C fun i => if i < k then 0 else X i

@[simp] theorem trunc88_C (k : ℕ) (r : ℝ) : trunc88 k (C r) = C r := by simp [trunc88]

@[simp] theorem trunc88_X (k i : ℕ) : trunc88 k (X i) = if i < k then 0 else X i := by
  simp [trunc88]

/-- `κₖ` sends the single variable `x_k` to `0` and fixes the rest. -/
noncomputable def kill88 (k : ℕ) : MvPolynomial ℕ ℝ →+* MvPolynomial ℕ ℝ :=
  eval₂Hom C fun i => if i = k then 0 else X i

@[simp] theorem kill88_C (k : ℕ) (r : ℝ) : kill88 k (C r) = C r := by simp [kill88]

@[simp] theorem kill88_X (k i : ℕ) : kill88 k (X i) = if i = k then 0 else X i := by
  simp [kill88]

theorem kill88_comp_trunc88 (k : ℕ) : (kill88 k).comp (trunc88 k) = trunc88 (k + 1) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [RingHom.comp_apply, trunc88_X]
    by_cases h1 : i < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = k
      · simp [h2]
      · simp [h1, h2, show ¬ (i < k + 1) by omega]

/-- Evaluation at `0` factors through every `τₖ`. -/
theorem eval88_comp_trunc88 (k : ℕ) :
    (eval fun _ : ℕ => (0 : ℝ)).comp (trunc88 k) = eval fun _ : ℕ => (0 : ℝ) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp
  · simp only [RingHom.comp_apply, trunc88_X, eval_X]
    split_ifs <;> simp

/-- The prime `ker τₖ` of `ℝ[x₁, x₂, …]`. -/
noncomputable def spec88 (k : ℕ) : PrimeSpectrum (MvPolynomial ℕ ℝ) :=
  ⟨RingHom.ker (trunc88 k), RingHom.ker_isPrime _⟩

/-- The maximal ideal `𝔪 = (x₁, x₂, …)`, as the kernel of evaluation at `0`. -/
noncomputable def specM88 : PrimeSpectrum (MvPolynomial ℕ ℝ) :=
  ⟨RingHom.ker (eval fun _ : ℕ => (0 : ℝ)), RingHom.ker_isPrime _⟩

theorem X_notMem_spec88 (k : ℕ) : X k ∉ (spec88 k).asIdeal := by
  have hX : trunc88 k (X k) = X k := by simp
  simp only [spec88, RingHom.mem_ker, hX]
  exact X_ne_zero k

theorem spec88_lt_succ (k : ℕ) : spec88 k < spec88 (k + 1) := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec88, RingHom.mem_ker] at hf ⊢
    rw [← kill88_comp_trunc88, RingHom.comp_apply, hf, map_zero]
  · refine X_notMem_spec88 k ?_
    rw [hcon]
    simp [spec88, RingHom.mem_ker]

theorem spec88_lt_specM88 (k : ℕ) : spec88 k < specM88 := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec88, specM88, RingHom.mem_ker] at hf ⊢
    rw [← eval88_comp_trunc88 k, RingHom.comp_apply, hf, map_zero]
  · refine X_notMem_spec88 k ?_
    rw [hcon]
    simp [specM88, RingHom.mem_ker]

/-- The chain `ker τ₀ ⊊ ⋯ ⊊ ker τₙ ⊊ 𝔪`, of length `n + 1`, from the *fixed* pair
`(ker τ₀, 𝔪)`. -/
noncomputable def chain88 (n : ℕ) : LTSeries (PrimeSpectrum (MvPolynomial ℕ ℝ)) where
  length := n + 1
  toFun i := if (i : ℕ) ≤ n then spec88 i else specM88
  step i := by
    have hc : ((i.castSucc : Fin (n + 2)) : ℕ) = (i : ℕ) := rfl
    have hs : ((i.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := rfl
    have hle : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [hc, hs, hle, ite_true]
    by_cases h : (i : ℕ) + 1 ≤ n
    · simpa [h] using spec88_lt_succ (i : ℕ)
    · simpa [h] using spec88_lt_specM88 (i : ℕ)

/-- **`Spec ℝ[x₁, x₂, …]` is not catenary.** -/
theorem not_isCatenaryOrder_R_88 : ¬ IsCatenaryOrder (PrimeSpectrum R_88) := by
  refine not_isCatenaryOrder_of_unbounded_chains (p := spec88 0) (q := specM88) fun n => ?_
  refine ⟨chain88 n, ?_, ?_, Nat.le_succ n⟩
  · change (if ((0 : Fin (n + 2)) : ℕ) ≤ n then spec88 ((0 : Fin (n + 2)) : ℕ) else specM88)
      = spec88 0
    simp
  · change (if ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) ≤ n then
      spec88 ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) else specM88) = specM88
    simp

/-- DART records `PROP_000131` (catenary) as **false** for `RING_000088`. -/
@[dart_ring_property]
theorem not_P_131_R_88 : ¬ P_131 R_88 := by
  rintro ⟨hc, hcat⟩
  exact not_isCatenaryOrder_R_88 hcat

end DartLean
