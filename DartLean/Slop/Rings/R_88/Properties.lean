module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Rings.R_88.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_88.JacobsonRingGeneric
public import DartLean.Slop.Rings.R_167.Properties
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Rings.R_88.Dimension
public import DartLean.Slop.RingRelations.RR_194
public import DartLean.Slop.Rings.R_202.Properties
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

/-! # `R_88`: ring-property facts

Proofs of `P_m` facts about `R_88` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000088` (`ℝ[x₁, x₂, …]`) does **not** have stable range 1 (`PROP_000027`).  The sphere
ring `R_202` is an image of `R_88` (`RR_194`) and lacks it (`not_P_27_R_202`); stable range 1
passes to quotients (`MP_4_P_27`). -/
@[dart_ring_property]
theorem not_P_27_R_88 : ¬ P_27 R_88 := fun h =>
  not_P_27_R_202 (RR_194.left_of_MP_4 MP_4_P_27 h)

end

section

/-! ### `RING_000088` (`ℝ[x₀, x₁, x₂, …]`) is coherent (`PROP_000087`)

A polynomial ring over a Noetherian commutative ring in any number of variables is coherent
(Stacks 05CV), which is TauCeti's `MvPolynomial.isCoherentRing`. -/

/-- DART records `PROP_000087` (coherent) as **true** for `RING_000088`. -/
@[dart_ring_property]
theorem P_87_left_R_88 : P_87.left R_88 :=
  (P_87_iff _).mp (inferInstanceAs (TauCeti.IsCoherentRing (MvPolynomial ℕ ℝ)))

end

section

@[dart_ring_property]
theorem P_114_R_88 : P_114 R_88 := by
  dsimp [P_114, R_88]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_, ?_⟩ <;> infer_instance

end

section

/-- DART records `ℝ[x₁,x₂,…]` as a Jacobson ring; see `isJacobsonRing_mvPolynomial_nat_real`. -/
@[dart_ring_property]
theorem P_125_R_88 : P_125 R_88 := by
  dsimp [P_125, R_88]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  have := isJacobsonRing_mvPolynomial_nat_real
  infer_instance

end

section

/-- `RING_000088 × PROP_000138`: **`ℝ[x_0, x_1, …]` is N-2.** Every `ℝ[x_0, …, x_{n-1}]` is N-2
(Stacks 032O over the field `ℝ`), so `InfPolyN2.isN2_mvPolynomial_nat` applies. -/
@[dart_ring_property]
theorem P_138_R_88 : P_138 R_88 :=
  InfPolyN2.P_138_of_isN2 (R := MvPolynomial ℕ ℝ)
    (InfPolyN2.isN2_mvPolynomial_nat fun n => isN2_mvPolynomial (Fin n) (isN2_of_charZero ℝ))

end

section

open MvPolynomial

/-! ### `RING_000088 = ℝ[x₀, x₁, …]` is **not** J-0 (`PROP_000142`)

The argument of `not_P_142_R_167` for `ℤ[x₀, x₁, …]`, run over `ℝ`: given `f ≠ 0`, the prime `q = ker (xᵢ ↦ 0 for i ≥ N)` (`N` beyond the variables of
`f`) misses `f`, and `R_q` is not Noetherian (an infinite strictly increasing chain of primes
`ker (xᵢ ↦ 0 for N ≤ i < N + k)` lies in `q`).  So the singular locus is dense. -/

namespace R_88

open Classical in
/-- `κ_s : ℤ[x₀, x₁, …] → ℤ[x₀, x₁, …]` kills the variables in `s` and fixes the others. -/
noncomputable def killSet (s : Set ℕ) : MvPolynomial ℕ ℝ →+* MvPolynomial ℕ ℝ :=
  (aeval fun i => if i ∈ s then 0 else X i : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ).toRingHom

open Classical in
theorem killSet_X (s : Set ℕ) (i : ℕ) : killSet s (X i) = if i ∈ s then 0 else X i := by
  simp [killSet]

theorem killSet_C (s : Set ℕ) (r : ℝ) : killSet s (C r) = C r := by
  simp [killSet]

theorem killSet_comp {s t : Set ℕ} (h : s ⊆ t) : (killSet t).comp (killSet s) = killSet t := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [killSet_C]
  · simp only [RingHom.comp_apply, killSet_X]
    by_cases hi : i ∈ s
    · simp [hi, h hi]
    · simp [hi, killSet_X]

theorem ker_killSet_mono {s t : Set ℕ} (h : s ⊆ t) :
    RingHom.ker (killSet s) ≤ RingHom.ker (killSet t) := fun f hf => by
  rw [RingHom.mem_ker] at hf ⊢
  rw [← killSet_comp h, RingHom.comp_apply, hf, map_zero]

theorem killSet_eq_self {s : Set ℕ} {f : MvPolynomial ℕ ℝ} (h : ∀ i ∈ f.vars, i ∉ s) :
    killSet s f = f := by
  have := MvPolynomial.hom_congr_vars (f₁ := killSet s) (f₂ := RingHom.id _) (p₁ := f) (p₂ := f)
    (by ext r; simp [killSet_C]) (fun i hi _ => by simp [killSet_X, h i hi]) rfl
  simpa using this

theorem X_notMem_ker_killSet {s : Set ℕ} {i : ℕ} (hi : i ∉ s) : X i ∉ RingHom.ker (killSet s) := by
  rw [RingHom.mem_ker, killSet_X]
  simp [hi]

theorem X_mem_ker_killSet {s : Set ℕ} {i : ℕ} (hi : i ∈ s) : X i ∈ RingHom.ker (killSet s) := by
  rw [RingHom.mem_ker, killSet_X]
  simp [hi]

/-- Every nonzero `f` avoids a prime `q` with `R_q` not Noetherian. -/
theorem exists_singular (f : MvPolynomial ℕ ℝ) (hf : f ≠ 0) :
    ∃ q : PrimeSpectrum (MvPolynomial ℕ ℝ), f ∉ q.asIdeal ∧
      ¬ IsNoetherianRing (Localization.AtPrime q.asIdeal) := by
  set N : ℕ := f.vars.sup id + 1 with hN
  have hvars : ∀ i ∈ f.vars, i < N := fun i hi => by
    have := Finset.le_sup (f := id) hi
    simp only [id] at this
    omega
  let q : PrimeSpectrum (MvPolynomial ℕ ℝ) :=
    ⟨RingHom.ker (killSet {i | N ≤ i}), RingHom.ker_isPrime _⟩
  have : q.asIdeal.IsPrime := q.isPrime
  refine ⟨q, ?_, ?_⟩
  · change f ∉ RingHom.ker (killSet {i | N ≤ i})
    rw [RingHom.mem_ker, killSet_eq_self fun i hi => by
      simpa using hvars i hi]
    exact hf
  · refine not_isNoetherianRing_atPrime_of_strictMono q.asIdeal
      (fun k => RingHom.ker (killSet {i | N ≤ i ∧ i < N + k})) (fun _ => RingHom.ker_isPrime _)
      (fun k => ker_killSet_mono fun i hi => hi.1) (strictMono_nat_of_lt_succ fun k => ?_)
    refine lt_of_le_of_ne
      (ker_killSet_mono fun i hi => ⟨hi.1, lt_of_lt_of_le hi.2 (by omega)⟩) fun h => ?_
    have h1 : X (N + k) ∈ RingHom.ker (killSet {i | N ≤ i ∧ i < N + (k + 1)}) :=
      X_mem_ker_killSet ⟨by omega, by omega⟩
    rw [← h] at h1
    exact X_notMem_ker_killSet (by simp) h1

end R_88

/-- DaRT records `PROP_000142` (J-0) as **false** for `RING_000088`: the singular locus is dense
(`R_88.exists_singular`). -/
@[dart_ring_property]
theorem not_P_142_R_88 : ¬ P_142 R_88 :=
  not_P_142_of_dense_singular R_88 fun f hf => by
    obtain ⟨q, hfq, hq⟩ := R_88.exists_singular f hf
    exact ⟨q, hfq, fun hreg => hq hreg.toIsNoetherian⟩

end

section

@[dart_ring_property]
theorem not_P_149_R_88 : ¬ P_149 R_88 := by
  dsimp [P_149]
  intro h
  have hle : Cardinal.mk R_88 ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [R_88_card_eq] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end

end DartLean
