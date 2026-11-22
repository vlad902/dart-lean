module

public import DartLean.Slop.Rings.R_169.P_64
public import DartLean.Slop.Dimension.CatenaryChainBound

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # `RING_000169` is **not** catenary (`PROP_000131`)

As for `RING_000088` (`DartLean/Slop/Rings/R_88/P_131.lean`): pull back along
`Φ_169 : R_169 ↠ ℚ[x₀, x₁, …]` the chain

`ker τ₀ ⊊ ker τ₁ ⊊ ⋯ ⊊ ker τₙ ⊊ 𝔪`, `τₖ : xᵢ ↦ (if i < k then 0 else xᵢ)`, `𝔪 = ker(eval 0)`,

of primes between the *fixed* pair `(ker (τ₀ Φ), ker (eval₀ Φ))`.  Chains of every length between
one pair of primes contradict catenarity (`not_isCatenaryOrder_of_unbounded_chains`).  Strictness
is witnessed by `b_k ↦ x_k`. -/

/-- `τₖ` kills the first `k` variables. -/
noncomputable def trunc (k : ℕ) : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ :=
  eval₂Hom C fun i => if i < k then 0 else X i

@[simp] theorem trunc_X (k i : ℕ) : trunc k (X i) = if i < k then 0 else X i := by simp [trunc]

/-- `κₖ` kills the single variable `x_k`. -/
noncomputable def kill (k : ℕ) : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ :=
  eval₂Hom C fun i => if i = k then 0 else X i

@[simp] theorem kill_X (k i : ℕ) : kill k (X i) = if i = k then 0 else X i := by simp [kill]

theorem kill_comp_trunc (k : ℕ) : (kill k).comp (trunc k) = trunc (k + 1) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [kill, trunc]
  · simp only [RingHom.comp_apply, trunc_X]
    by_cases h1 : i < k
    · simp [h1, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = k
      · simp [h2]
      · simp [h1, h2, show ¬ (i < k + 1) by omega]

theorem eval_comp_trunc (k : ℕ) :
    (eval fun _ : ℕ => (0 : ℚ)).comp (trunc k) = eval fun _ : ℕ => (0 : ℚ) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [trunc]
  · simp only [RingHom.comp_apply, trunc_X, eval_X]
    split_ifs <;> simp

/-- The prime `ker (τₖ ∘ Φ)` of `R_169`. -/
noncomputable def spec (k : ℕ) : PrimeSpectrum R_169 :=
  ⟨RingHom.ker ((trunc k).comp Φ_169), RingHom.ker_isPrime _⟩

/-- The maximal ideal `ker (eval₀ ∘ Φ)`. -/
noncomputable def specM : PrimeSpectrum R_169 :=
  ⟨RingHom.ker ((eval fun _ : ℕ => (0 : ℚ)).comp Φ_169), RingHom.ker_isPrime _⟩

theorem b_notMem_spec (k : ℕ) : π_169 (X (.b k)) ∉ (spec k).asIdeal := by
  simp only [spec, RingHom.mem_ker, RingHom.comp_apply, Φ_169_π, ψ_169_b, trunc_X,
    lt_irrefl, ite_false]
  exact X_ne_zero k

theorem spec_lt_succ (k : ℕ) : spec k < spec (k + 1) := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec, RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
    rw [← kill_comp_trunc, RingHom.comp_apply, hf, map_zero]
  · refine b_notMem_spec k ?_
    rw [hcon]
    simp [spec, RingHom.mem_ker]

theorem spec_lt_specM (k : ℕ) : spec k < specM := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hcon => ?_)
  · simp only [spec, specM, RingHom.mem_ker, RingHom.comp_apply] at hf ⊢
    rw [← eval_comp_trunc k, RingHom.comp_apply, hf, map_zero]
  · refine b_notMem_spec k ?_
    rw [hcon]
    simp [specM, RingHom.mem_ker]

/-- The chain `ker τ₀Φ ⊊ ⋯ ⊊ ker τₙΦ ⊊ 𝔪`, of length `n + 1`. -/
noncomputable def chain (n : ℕ) : LTSeries (PrimeSpectrum R_169) where
  length := n + 1
  toFun i := if (i : ℕ) ≤ n then spec i else specM
  step i := by
    have hc : ((i.castSucc : Fin (n + 2)) : ℕ) = (i : ℕ) := rfl
    have hs : ((i.succ : Fin (n + 2)) : ℕ) = (i : ℕ) + 1 := rfl
    have hle : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [hc, hs, hle, ite_true]
    by_cases h : (i : ℕ) + 1 ≤ n
    · simpa [h] using spec_lt_succ (i : ℕ)
    · simpa [h] using spec_lt_specM (i : ℕ)

theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum R_169) := by
  refine not_isCatenaryOrder_of_unbounded_chains (p := spec 0) (q := specM) fun n => ?_
  refine ⟨chain n, ?_, ?_, Nat.le_succ n⟩
  · change (if ((0 : Fin (n + 2)) : ℕ) ≤ n then spec ((0 : Fin (n + 2)) : ℕ) else specM)
      = spec 0
    simp
  · change (if ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) ≤ n then
      spec ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) else specM) = specM
    simp

end R_169

/-- **`RING_000169` is not catenary** (`PROP_000131`): between `ker(τ₀ Φ)` and `ker(eval₀ Φ)`
there are chains of primes of every length (`R_169.chain`). -/
@[dart_ring_property]
theorem not_P_131_R_169 : ¬ P_131 R_169 := by
  rintro ⟨_, hcat⟩
  exact R_169.not_isCatenaryOrder hcat

end DartLean
