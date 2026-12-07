module

public import DartLean.Slop.Completion.AdicCompletionPowerSeries
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

@[expose] public section

/-! # Rings complete along a filtration, summation, and power-series evaluation

Let `A` be a commutative ring, `I` an ideal, and `K : ℕ → Ideal A` a descending filtration.
`IsFiltComplete I K` says:

* `K` is antitone and `I ^ n ≤ K n` (so in particular `K 0 = ⊤`);
* `K` is separated: `⋂ₙ K n = 0`;
* `K` is sequentially complete: every `x : ℕ → A` with `x (n+1) - x n ∈ K n` has a limit `y`
  with `y - x n ∈ K n` for all `n`.

No finiteness of `I`, and no locality of `A`, is needed. The motivating example is the
completion `A = R̂ = AdicCompletion I R` of an arbitrary commutative ring with `K n` the kernel of
the level-`n` map `R̂ → R ⧸ Iⁿ` and `Î = K 1` (`isFiltComplete_adicCompletion`); for a local `R`
and `I = 𝔪`, `Î` is the maximal ideal of `R̂` (`isFiltComplete_adicCompletion_maximalIdeal`).
Note that when `I` is not finitely generated, `R̂` need not be `Î`-adically complete, which is why
the filtration `K` is kept separate from the powers of `Î`.

* **Summation.** `FiltHasSum K t σ` means `σ - ∑_{i<n} t i ∈ K n` for all `n`. If `t n ∈ K n`
  then a sum exists (`IsFiltComplete.exists_filtHasSum`) and is unique
  (`IsFiltComplete.filtHasSum_unique`); `filtSum K t` is a chosen one, additive and `A`-linear.
* **Evaluation.** For `a` with `a ^ n ∈ K n` (e.g. `a ∈ I`, `IsFiltComplete.pow_mem`),
  `IsFiltComplete.evalK hK ha : A⟦X⟧ →+* A` sends `C r ↦ r`, `X ↦ a`, and is characterized by
  `evalK f - ∑_{i<n} coeff i f * a ^ i ∈ K n` (`evalK_sub_sum_mem`, `eq_evalK_of_sub_sum_mem`).
* `IsFiltComplete.iInf_span_pow_eq_bot`: `⋂ₙ aⁿ A = 0` for such `a`.
* `IsFiltComplete.map_of_free`: the predicate passes to a finite free `A`-algebra `A'` along
  `I ↦ I A'`, `K n ↦ (K n) A'`.

Infrastructure for `MP_14 P_119` (power series over analytically normal local rings). -/

universe u

namespace DartLean

open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A]

/-- `A` is complete and separated along the descending filtration `K`, which is finer than the
`I`-adic one (`I ^ n ≤ K n`). See the module docstring. -/
structure IsFiltComplete (I : Ideal A) (K : ℕ → Ideal A) : Prop where
  antitone : Antitone K
  pow_le : ∀ n, I ^ n ≤ K n
  separated : ∀ x : A, (∀ n, x ∈ K n) → x = 0
  complete : ∀ x : ℕ → A, (∀ n, x (n + 1) - x n ∈ K n) → ∃ y, ∀ n, y - x n ∈ K n

/-- Every `IsFiltComplete` filtration is TauCeti's `IsCompleteFiltration`. -/
theorem IsFiltComplete.toIsCompleteFiltration {I : Ideal A} {K : ℕ → Ideal A}
    (h : IsFiltComplete I K) : TauCeti.IsCompleteFiltration K :=
  ⟨h.antitone, h.separated, h.complete⟩

/-- The local-ring special case: `IsFiltComplete` relative to the maximal ideal. -/
abbrev IsLocalFiltComplete (A : Type*) [CommRing A] [IsLocalRing A] (K : ℕ → Ideal A) : Prop :=
  IsFiltComplete (maximalIdeal A) K

/-- `σ` is a sum of `t` along the filtration `K`: `σ - ∑_{i<n} t i ∈ K n` for every `n`. -/
def FiltHasSum (K : ℕ → Ideal A) (t : ℕ → A) (σ : A) : Prop :=
  ∀ n, σ - ∑ i ∈ Finset.range n, t i ∈ K n

/-- A chosen sum of `t` along `K` (junk value `0` if there is none). Under `IsFiltComplete` and
`t n ∈ K n` it is the unique sum (`IsFiltComplete.filtHasSum_filtSum`). -/
noncomputable def filtSum (K : ℕ → Ideal A) (t : ℕ → A) : A :=
  open Classical in if h : ∃ σ, FiltHasSum K t σ then h.choose else 0

namespace FiltHasSum

variable {K : ℕ → Ideal A} {t u : ℕ → A} {σ τ : A}

theorem add (ht : FiltHasSum K t σ) (hu : FiltHasSum K u τ) :
    FiltHasSum K (fun i ↦ t i + u i) (σ + τ) := fun n ↦ by
  have := add_mem (ht n) (hu n)
  rwa [Finset.sum_add_distrib, show σ + τ - (∑ i ∈ Finset.range n, t i +
    ∑ i ∈ Finset.range n, u i) = σ - ∑ i ∈ Finset.range n, t i +
    (τ - ∑ i ∈ Finset.range n, u i) by ring]

theorem mul_left (c : A) (ht : FiltHasSum K t σ) :
    FiltHasSum K (fun i ↦ c * t i) (c * σ) := fun n ↦ by
  have := Ideal.mul_mem_left _ c (ht n)
  rwa [← Finset.mul_sum, ← mul_sub]

theorem neg (ht : FiltHasSum K t σ) : FiltHasSum K (fun i ↦ -t i) (-σ) := fun n ↦ by
  convert neg_mem (ht n) using 1
  rw [Finset.sum_neg_distrib]
  ring

theorem sub (ht : FiltHasSum K t σ) (hu : FiltHasSum K u τ) :
    FiltHasSum K (fun i ↦ t i - u i) (σ - τ) := by
  simpa [sub_eq_add_neg] using ht.add hu.neg

theorem zero : FiltHasSum K (fun _ ↦ 0) 0 := fun n ↦ by simp

theorem congr (ht : FiltHasSum K t σ) (h : ∀ i, t i = u i) : FiltHasSum K u σ := by
  simpa [funext h] using ht

end FiltHasSum

/-- For an antitone `K`, a sequence with `K n`-small steps satisfies `x n - x m ∈ K m` for
`m ≤ n`. -/
theorem sub_mem_of_le_of_antitone {K : ℕ → Ideal A} (hK : Antitone K) {x : ℕ → A}
    (hx : ∀ n, x (n + 1) - x n ∈ K n) {m n : ℕ} (h : m ≤ n) : x n - x m ∈ K m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have := add_mem ih (hK hmn (hx n))
    rwa [show x n - x m + (x (n + 1) - x n) = x (n + 1) - x m by ring] at this

namespace IsFiltComplete

variable {I : Ideal A} {K : ℕ → Ideal A} (hK : IsFiltComplete I K)
include hK

theorem mem_zero (x : A) : x ∈ K 0 :=
  hK.pow_le 0 (by simp)

theorem zero_eq_top : K 0 = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ hK.mem_zero x

theorem pow_mem {a : A} (ha : a ∈ I) (n : ℕ) : a ^ n ∈ K n :=
  hK.pow_le n (Ideal.pow_mem_pow ha n)

theorem le_of_le {m n : ℕ} (h : m ≤ n) : K n ≤ K m := hK.antitone h

/-- Separatedness, as an equality criterion. -/
theorem eq_of_forall_sub_mem {x y : A} (h : ∀ n, x - y ∈ K n) : x = y :=
  sub_eq_zero.mp (hK.separated _ h)

/-- A sequence with `K n`-small steps is Cauchy: `x n - x m ∈ K m` for `m ≤ n`. -/
theorem sub_mem_of_le {x : ℕ → A} (hx : ∀ n, x (n + 1) - x n ∈ K n) {m n : ℕ} (h : m ≤ n) :
    x n - x m ∈ K m :=
  sub_mem_of_le_of_antitone hK.antitone hx h

/-- `IsFiltComplete` only depends on `I` through `I ^ n ≤ K n`: shrinking `I` is free. -/
theorem mono {J : Ideal A} (hJ : J ≤ I) : IsFiltComplete J K where
  antitone := hK.antitone
  pow_le n := (Ideal.pow_right_mono hJ n).trans (hK.pow_le n)
  separated := hK.separated
  complete := hK.complete

/-! ### Summation -/

theorem exists_filtHasSum {t : ℕ → A} (ht : ∀ n, t n ∈ K n) : ∃ σ, FiltHasSum K t σ :=
  hK.complete (fun n ↦ ∑ i ∈ Finset.range n, t i) fun n ↦ by
    simpa [Finset.sum_range_succ] using ht n

theorem filtHasSum_unique {t : ℕ → A} {σ τ : A} (hσ : FiltHasSum K t σ)
    (hτ : FiltHasSum K t τ) : σ = τ :=
  hK.eq_of_forall_sub_mem fun n ↦ by
    simpa using sub_mem (hσ n) (hτ n)

theorem filtHasSum_filtSum {t : ℕ → A} (ht : ∀ n, t n ∈ K n) : FiltHasSum K t (filtSum K t) := by
  have h := hK.exists_filtHasSum ht
  simp only [filtSum, h, ↓reduceDIte]
  exact h.choose_spec

theorem filtSum_sub_sum_mem {t : ℕ → A} (ht : ∀ n, t n ∈ K n) (n : ℕ) :
    filtSum K t - ∑ i ∈ Finset.range n, t i ∈ K n :=
  hK.filtHasSum_filtSum ht n

/-- Uniqueness of sums: any sum of `t` is `filtSum K t`. -/
theorem eq_filtSum {t : ℕ → A} (ht : ∀ n, t n ∈ K n) {σ : A} (hσ : FiltHasSum K t σ) :
    σ = filtSum K t :=
  hK.filtHasSum_unique hσ (hK.filtHasSum_filtSum ht)

theorem filtSum_add {t u : ℕ → A} (ht : ∀ n, t n ∈ K n) (hu : ∀ n, u n ∈ K n) :
    filtSum K (fun i ↦ t i + u i) = filtSum K t + filtSum K u :=
  (hK.eq_filtSum (fun n ↦ add_mem (ht n) (hu n))
    ((hK.filtHasSum_filtSum ht).add (hK.filtHasSum_filtSum hu))).symm

theorem mul_filtSum (c : A) {t : ℕ → A} (ht : ∀ n, t n ∈ K n) :
    c * filtSum K t = filtSum K (fun i ↦ c * t i) :=
  hK.eq_filtSum (fun n ↦ Ideal.mul_mem_left _ c (ht n))
    ((hK.filtHasSum_filtSum ht).mul_left c)

theorem smul_filtSum (c : A) {t : ℕ → A} (ht : ∀ n, t n ∈ K n) :
    c • filtSum K t = filtSum K (c • t) :=
  hK.mul_filtSum c ht

theorem filtSum_neg {t : ℕ → A} (ht : ∀ n, t n ∈ K n) :
    filtSum K (fun i ↦ -t i) = -filtSum K t :=
  (hK.eq_filtSum (fun n ↦ neg_mem (ht n)) (hK.filtHasSum_filtSum ht).neg).symm

theorem filtSum_sub {t u : ℕ → A} (ht : ∀ n, t n ∈ K n) (hu : ∀ n, u n ∈ K n) :
    filtSum K (fun i ↦ t i - u i) = filtSum K t - filtSum K u :=
  (hK.eq_filtSum (fun n ↦ sub_mem (ht n) (hu n))
    ((hK.filtHasSum_filtSum ht).sub (hK.filtHasSum_filtSum hu))).symm

theorem filtSum_zero : filtSum K (fun _ ↦ (0 : A)) = 0 :=
  (hK.eq_filtSum (fun _ ↦ zero_mem _) FiltHasSum.zero).symm

/-! ### Evaluation of power series -/

omit hK in
theorem eval_trunc_eq_sum (f : A⟦X⟧) (a : A) (n : ℕ) :
    (trunc n f).eval a = ∑ i ∈ Finset.range n, coeff i f * a ^ i := by
  simpa using eval₂_trunc_eq_sum_range a (RingHom.id A) n f

omit hK in
/-- A polynomial agrees with its own truncation below degree `n`. -/
theorem X_pow_dvd_sub_trunc (p : Polynomial A) (n : ℕ) :
    Polynomial.X ^ n ∣ p - trunc n (p : A⟦X⟧) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  simp [coeff_trunc, hd]

omit hK in
/-- A polynomial divisible by `Xⁿ` evaluates into `K n` at `a` with `a ^ n ∈ K n`. -/
theorem eval_mem_of_X_pow_dvd {a : A} (ha : ∀ n, a ^ n ∈ K n) {p : Polynomial A} {n : ℕ}
    (h : Polynomial.X ^ n ∣ p) : p.eval a ∈ K n := by
  obtain ⟨q, rfl⟩ := h
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  exact Ideal.mul_mem_right _ _ (ha n)

omit hK in
theorem coeff_mul_pow_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) (n : ℕ) :
    coeff n f * a ^ n ∈ K n :=
  Ideal.mul_mem_left _ _ (ha n)

/-- The value of `evalK` (before packaging it as a ring hom). -/
theorem filtSum_sub_eval_trunc_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) (n : ℕ) :
    filtSum K (fun i ↦ coeff i f * a ^ i) - (trunc n f).eval a ∈ K n := by
  rw [eval_trunc_eq_sum]
  exact hK.filtSum_sub_sum_mem (coeff_mul_pow_mem ha f) n

theorem eq_filtSum_of_sub_eval_trunc_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) {f : A⟦X⟧} {y : A}
    (h : ∀ n, y - (trunc n f).eval a ∈ K n) : y = filtSum K (fun i ↦ coeff i f * a ^ i) :=
  hK.eq_filtSum (coeff_mul_pow_mem ha f) fun n ↦ by simpa [eval_trunc_eq_sum] using h n

/-- Evaluation `A⟦X⟧ →+* A` at `a` with `a ^ n ∈ K n` (e.g. `a ∈ I`, via `hK.pow_mem`):
`f ↦ ∑ᵢ coeff i f * aⁱ`, summed along `K`. -/
noncomputable def evalK {a : A} (ha : ∀ n, a ^ n ∈ K n) : A⟦X⟧ →+* A where
  toFun f := filtSum K (fun i ↦ coeff i f * a ^ i)
  map_one' := by
    refine (hK.eq_filtSum_of_sub_eval_trunc_mem ha fun n ↦ ?_).symm
    simpa using eval_mem_of_X_pow_dvd ha (X_pow_dvd_sub_trunc 1 n)
  map_mul' f g := by
    refine (hK.eq_filtSum_of_sub_eval_trunc_mem ha fun n ↦ ?_).symm
    set σ := filtSum K (fun i ↦ coeff i f * a ^ i)
    set τ := filtSum K (fun i ↦ coeff i g * a ^ i)
    have h1 := hK.filtSum_sub_eval_trunc_mem ha f n
    have h2 := hK.filtSum_sub_eval_trunc_mem ha g n
    have h3 := eval_mem_of_X_pow_dvd ha (X_pow_dvd_sub_trunc (trunc n f * trunc n g) n)
    rw [Polynomial.coe_mul, trunc_trunc_mul_trunc, Polynomial.eval_sub,
      Polynomial.eval_mul] at h3
    have h4 : (σ - (trunc n f).eval a) * τ + (trunc n f).eval a * (τ - (trunc n g).eval a) +
        ((trunc n f).eval a * (trunc n g).eval a - (trunc n (f * g)).eval a) ∈ K n :=
      Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)) h3
    convert h4 using 1
    ring
  map_zero' := by simpa using hK.filtSum_zero
  map_add' f g := by
    simp only [map_add, add_mul]
    exact hK.filtSum_add (coeff_mul_pow_mem ha f) (coeff_mul_pow_mem ha g)

theorem evalK_apply {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) :
    hK.evalK ha f = filtSum K (fun i ↦ coeff i f * a ^ i) := rfl

/-- **Approximation property** of `evalK`, truncation form. -/
theorem evalK_sub_eval_trunc_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) (n : ℕ) :
    hK.evalK ha f - (trunc n f).eval a ∈ K n :=
  hK.filtSum_sub_eval_trunc_mem ha f n

/-- **Approximation property** of `evalK`: `evalK f - ∑_{i<n} coeff i f * aⁱ ∈ K n`. -/
theorem evalK_sub_sum_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) (n : ℕ) :
    hK.evalK ha f - ∑ i ∈ Finset.range n, coeff i f * a ^ i ∈ K n :=
  hK.filtSum_sub_sum_mem (coeff_mul_pow_mem ha f) n

theorem filtHasSum_evalK {a : A} (ha : ∀ n, a ^ n ∈ K n) (f : A⟦X⟧) :
    FiltHasSum K (fun i ↦ coeff i f * a ^ i) (hK.evalK ha f) :=
  hK.evalK_sub_sum_mem ha f

/-- **Uniqueness**: anything with the approximation property is `evalK f`. -/
theorem eq_evalK_of_sub_sum_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) {f : A⟦X⟧} {y : A}
    (h : ∀ n, y - ∑ i ∈ Finset.range n, coeff i f * a ^ i ∈ K n) : y = hK.evalK ha f :=
  hK.eq_filtSum (coeff_mul_pow_mem ha f) h

/-- **Uniqueness**, truncation form. -/
theorem eq_evalK_of_sub_eval_trunc_mem {a : A} (ha : ∀ n, a ^ n ∈ K n) {f : A⟦X⟧} {y : A}
    (h : ∀ n, y - (trunc n f).eval a ∈ K n) : y = hK.evalK ha f :=
  hK.eq_filtSum_of_sub_eval_trunc_mem ha h

/-- On polynomials, `evalK` is ordinary evaluation. -/
theorem evalK_coe {a : A} (ha : ∀ n, a ^ n ∈ K n) (p : Polynomial A) :
    hK.evalK ha (p : A⟦X⟧) = p.eval a :=
  (hK.eq_evalK_of_sub_eval_trunc_mem ha fun n ↦ by
    simpa using eval_mem_of_X_pow_dvd ha (X_pow_dvd_sub_trunc p n)).symm

@[simp] theorem evalK_C {a : A} (ha : ∀ n, a ^ n ∈ K n) (r : A) : hK.evalK ha (C r) = r := by
  simpa using hK.evalK_coe ha (Polynomial.C r)

@[simp] theorem evalK_X {a : A} (ha : ∀ n, a ^ n ∈ K n) : hK.evalK ha X = a := by
  simpa using hK.evalK_coe ha Polynomial.X

theorem evalK_X_pow_mul {a : A} (ha : ∀ n, a ^ n ∈ K n) (k : ℕ) (f : A⟦X⟧) :
    hK.evalK ha (X ^ k * f) = a ^ k * hK.evalK ha f := by
  rw [map_mul, map_pow, evalK_X]

/-- `evalK` is `A`-linear (it is a ring hom fixing constants). -/
theorem evalK_smul {a : A} (ha : ∀ n, a ^ n ∈ K n) (c : A) (f : A⟦X⟧) :
    hK.evalK ha (c • f) = c * hK.evalK ha f := by
  rw [smul_eq_C_mul, map_mul, evalK_C]

/-- `evalK` of a series with zero constant term (`f = X * g`) lies in `K 1`. -/
theorem evalK_mem_of_constantCoeff_eq_zero {a : A} (ha : ∀ n, a ^ n ∈ K n) {f : A⟦X⟧}
    (hf : constantCoeff f = 0) : hK.evalK ha f ∈ K 1 := by
  simpa [hf] using hK.evalK_sub_sum_mem ha f 1

/-! ### Separatedness of principal powers -/

theorem eq_zero_of_forall_mem_span_pow {a : A} (ha : ∀ n, a ^ n ∈ K n) {x : A}
    (hx : ∀ n, x ∈ Ideal.span {a ^ n}) : x = 0 :=
  hK.separated x fun n ↦ (Ideal.span_singleton_le_iff_mem _).mpr (ha n) (hx n)

/-- `⋂ₙ aⁿ A = 0` for `a` with `a ^ n ∈ K n` (e.g. `a ∈ I`). -/
theorem iInf_span_pow_eq_bot {a : A} (ha : ∀ n, a ^ n ∈ K n) :
    ⨅ n, Ideal.span {a ^ n} = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ (Ideal.mem_bot).mpr
    (hK.eq_zero_of_forall_mem_span_pow ha fun n ↦ Ideal.mem_iInf.mp hx n)

end IsFiltComplete

/-! ### Base change to a finite free algebra -/

section Free

variable {A' : Type*} [CommRing A'] [Algebra A A']

/-- In a free `A`-algebra with finite basis `b`, `x ∈ J A'` iff every coordinate lies in `J`. -/
theorem mem_map_algebraMap_iff_repr {ι : Type*} [Finite ι] (b : Module.Basis ι A A')
    (J : Ideal A) (x : A') : x ∈ J.map (algebraMap A A') ↔ ∀ i, b.repr x i ∈ J := by
  have hmem : ∀ y : A', y ∈ J.map (algebraMap A A') ↔ y ∈ (J • ⊤ : Submodule A A') := by
    intro y; rw [Ideal.smul_top_eq_map]; rfl
  rw [hmem]
  constructor
  · intro hx
    let N : Submodule A A' := ⨅ i, (Submodule.restrictScalars A J).comap (b.coord i)
    have hle : (J • ⊤ : Submodule A A') ≤ N := Submodule.smul_le.mpr fun r hr y _ ↦ by
      simp only [N, Submodule.mem_iInf, Submodule.mem_comap, map_smul, smul_eq_mul]
      exact fun i ↦ Ideal.mul_mem_right _ _ hr
    have := hle hx
    simp only [N, Submodule.mem_iInf, Submodule.mem_comap] at this
    exact this
  · intro hx
    have := Fintype.ofFinite ι
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- **Base change.** If `A` is complete along `(I, K)` and `A'` is a finite free `A`-algebra,
then `A'` is complete along `(I A', K n A')`. -/
theorem IsFiltComplete.map_of_free [Module.Free A A'] [Module.Finite A A'] {I : Ideal A}
    {K : ℕ → Ideal A} (hK : IsFiltComplete I K) :
    IsFiltComplete (I.map (algebraMap A A')) (fun n ↦ (K n).map (algebraMap A A')) := by
  let b := Module.Free.chooseBasis A A'
  have hm := mem_map_algebraMap_iff_repr b
  refine ⟨fun m n h ↦ Ideal.map_mono (hK.antitone h), fun n ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← Ideal.map_pow]; exact Ideal.map_mono (hK.pow_le n)
  · refine b.ext_elem fun i ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    exact hK.separated _ fun n ↦ (hm _ _).mp (hx n) i
  · have hc : ∀ i, ∃ y : A, ∀ n, y - b.repr (x n) i ∈ K n := fun i ↦
      hK.complete (fun n ↦ b.repr (x n) i) fun n ↦ by
        simpa using (hm _ _).mp (hx n) i
    choose y hy using hc
    refine ⟨b.equivFun.symm y, fun n ↦ (hm _ _).mpr fun i ↦ ?_⟩
    have : b.repr (b.equivFun.symm y) i = y i := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [map_sub, Finsupp.sub_apply, this]
    exact hy i n

end Free

/-! ### The adic completion -/

section AdicCompletion

open AdicCompletionPowerSeries

variable {R : Type u} [CommRing R]

/-- Elements of the `Î = ker(level 1)` of the completion are represented by elements of `I` at
every level. -/
theorem map_valHom_ker_valHom_one_le (I : Ideal R) (n : ℕ) :
    (RingHom.ker (valHom I 1)).map (valHom I n) ≤
      I.map (Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R)) := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Ideal.mem_comap.mpr ?_
    rw [AdicCompletionEngines.eq_zero_level_zero I (valHom I 0 x)]
    exact zero_mem _
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (valHom I n x)
  have h1 : Ideal.Quotient.mk (I ^ 1 • ⊤ : Ideal R) r = 0 := by
    have hx' : x.val 1 = 0 := hx
    rw [← hx', ← x.property hn]
    change _ = AdicCompletion.transitionMap I R hn (valHom I n x)
    rw [← hr]; rfl
  rw [Ideal.Quotient.eq_zero_iff_mem, smul_top_eq, pow_one] at h1
  exact Ideal.mem_comap.mpr (hr ▸ Ideal.mem_map_of_mem _ h1)

theorem valHom_eq_zero_of_le (I : Ideal R) {m n : ℕ} (h : m ≤ n) {x : AdicCompletion I R}
    (hx : valHom I n x = 0) : valHom I m x = 0 := by
  have hx' : x.val n = 0 := hx
  change x.val m = 0
  rw [← x.property h, hx', map_zero]

/-- **The completion is complete along its levels.** For any ideal `I` of `R`, the completion
`AdicCompletion I R` satisfies `IsFiltComplete` with `K n = ker (level n)` and `Î = K 1`. -/
theorem isFiltComplete_adicCompletion (I : Ideal R) :
    IsFiltComplete (RingHom.ker (valHom I 1)) (fun n ↦ RingHom.ker (valHom I n)) := by
  have hanti : Antitone (fun n ↦ RingHom.ker (valHom I n)) := fun m n h x hx ↦
    valHom_eq_zero_of_le I h hx
  refine ⟨hanti, fun n ↦ ?_, fun x hx ↦ AdicCompletion.ext fun n ↦ hx n, fun x hx ↦ ?_⟩
  · rw [RingHom.ker_eq_comap_bot (valHom I n), ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine (Ideal.pow_right_mono (map_valHom_ker_valHom_one_le I n) n).trans ?_
    rw [← Ideal.map_pow, le_bot_iff, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, smul_top_eq]
  · refine ⟨⟨fun n ↦ (x n).val n, fun {m n} hmn ↦ ?_⟩, fun n ↦ ?_⟩
    · have h : valHom I m (x n - x m) = 0 := sub_mem_of_le_of_antitone hanti hx hmn
      rw [map_sub, sub_eq_zero] at h
      change AdicCompletion.transitionMap I R hmn ((x n).val n) = (x m).val m
      rw [(x n).property hmn]
      exact h
    · change (x n).val n - (x n).val n = 0
      exact sub_self _

/-- The completion of a local ring at its maximal ideal is local (no finiteness needed; Mathlib
only has the Noetherian instance). -/
instance isLocalRing_adicCompletion_maximalIdeal [IsLocalRing R] :
    IsLocalRing (AdicCompletion (maximalIdeal R) R) := by
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  exact AdicCompletionEngines.isLocalRing _

/-- The maximal ideal of `R̂ = AdicCompletion 𝔪 R` lies in the kernel of the level-`1` map. -/
theorem maximalIdeal_adicCompletion_le_ker [IsLocalRing R] :
    maximalIdeal (AdicCompletion (maximalIdeal R) R) ≤
      RingHom.ker (valHom (maximalIdeal R) 1) := by
  intro x hx
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  have hr' : r ∈ maximalIdeal R := by
    by_contra h
    refine hx (AdicCompletionEngines.isUnit_of_isUnit_evalOneₐ ?_)
    rw [AdicCompletionEngines.evalOneₐ_eq_mk _ x r hr.symm]
    exact ((IsLocalRing.notMem_maximalIdeal.mp h).map _)
  change x.val 1 = 0
  rw [← hr, Ideal.Quotient.eq_zero_iff_mem, smul_top_eq, pow_one]
  exact hr'

/-- **The local case**: for a local ring `R`, the completion `R̂ = AdicCompletion 𝔪 R` is complete
along its levels `K n = ker (R̂ → R ⧸ 𝔪ⁿ)` relative to its maximal ideal: `𝔪_{R̂} ^ n ≤ K n`. -/
theorem isFiltComplete_adicCompletion_maximalIdeal [IsLocalRing R] :
    IsLocalFiltComplete (AdicCompletion (maximalIdeal R) R)
      (fun n ↦ RingHom.ker (valHom (maximalIdeal R) n)) :=
  (isFiltComplete_adicCompletion (maximalIdeal R)).mono maximalIdeal_adicCompletion_le_ker

end AdicCompletion

end DartLean
