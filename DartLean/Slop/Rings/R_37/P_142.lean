module

public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.Rings.R_37.EntireFunctions
public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation
public import DartLean.Slop.Rings.R_37.Def
public import DartLean.Slop.Rings.R_37.WeierstrassProduct

@[expose] public section

namespace DartLean

open Filter Metric

/-! # The ring of entire functions is not J-0 (`PROP_000142`)

Every nonempty `D(f)` contains a non-regular prime.

Given `f ≠ 0`, pick sample points `zₙ ∈ (n + 1, n + 2]` with `f(zₙ) ≠ 0` (the zeros of `f` in a
ball are finite).  The growth-rate primes `⋯ ⊊ I₃ ⊊ I₂ ⊊ I₁` of the order profiles at the `zₙ`
(`DartLean/Slop/Dimension/KrullDimTopOfOrderValuation.lean`, with Weierstrass factorization supplying every
profile `n ↦ nᵏ`) all lie in `P = I₁`, and `f ∉ P` because `f` does not vanish at any `zₙ`.  So
`A_P` has infinite Krull dimension, while a regular local ring has finite dimension
(`spanFinrank 𝔪 = dim`). -/

namespace R_37.J0

/-- Points `zₙ ∈ (n + 1, n + 2]` avoiding the zeros of a nonzero entire function. -/
theorem exists_sample (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : ∃ z, f z ≠ 0) (n : ℕ) :
    ∃ j : ℕ, f ((n : ℂ) + 1 + 1 / ((j : ℂ) + 1)) ≠ 0 := by
  by_contra h
  push Not at h
  have hfin := R_37.finite_zeros_inter_closedBall hf hf0 ((n : ℝ) + 2)
  have hinj : Function.Injective fun j : ℕ ↦ (n : ℂ) + 1 + 1 / ((j : ℂ) + 1) := by
    intro a b hab
    simp only [add_right_inj, one_div, inv_inj] at hab
    exact_mod_cast add_right_cancel hab
  refine (Set.infinite_range_of_injective hinj).mono ?_ hfin
  rintro _ ⟨j, rfl⟩
  refine ⟨h j, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have hj : ‖(1 : ℂ) / ((j : ℂ) + 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have : (1 : ℝ) ≤ ‖(j : ℂ) + 1‖ := by
      rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 j
    exact div_le_one_of_le₀ this (by positivity)
  calc ‖(n : ℂ) + 1 + 1 / ((j : ℂ) + 1)‖ ≤ ‖(n : ℂ) + 1‖ + ‖(1 : ℂ) / ((j : ℂ) + 1)‖ :=
        norm_add_le _ _
    _ ≤ ((n : ℝ) + 1) + 1 := by
        gcongr
        rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast
        rfl
    _ = (n : ℝ) + 2 := by ring

section Sample

variable (f : R_37) (hf0 : ∃ z, (f : ℂ → ℂ) z ≠ 0)

/-- The sample points. -/
noncomputable def zs (n : ℕ) : ℂ :=
  (n : ℂ) + 1 + 1 / (((exists_sample _ (R_37.differentiable f) hf0 n).choose : ℂ) + 1)

theorem f_zs_ne_zero (n : ℕ) : (f : ℂ → ℂ) (zs f hf0 n) ≠ 0 :=
  (exists_sample _ (R_37.differentiable f) hf0 n).choose_spec

theorem re_zs (n : ℕ) : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (zs f hf0 n).re = n + 1 + x := by
  set j := (exists_sample _ (R_37.differentiable f) hf0 n).choose
  refine ⟨1 / ((j : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · have : (1 : ℂ) / ((j : ℂ) + 1) = (((1 : ℝ) / ((j : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    simp only [zs, j, Complex.add_re, Complex.natCast_re, Complex.one_re, this, Complex.ofReal_re]

theorem zs_injective : Function.Injective (zs f hf0) := by
  intro a b hab
  obtain ⟨x, hx0, hx1, hx⟩ := re_zs f hf0 a
  obtain ⟨y, hy0, hy1, hy⟩ := re_zs f hf0 b
  have h := congrArg Complex.re hab
  rw [hx, hy] at h
  have h1 : (a : ℝ) < b + 1 := by linarith
  have h2 : (b : ℝ) < a + 1 := by linarith
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

theorem zs_tendsto : Tendsto (fun n ↦ ‖zs f hf0 n‖) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨x, hx0, -, hx⟩ := re_zs f hf0 n
  calc (n : ℝ) ≤ (zs f hf0 n).re := by rw [hx]; linarith
    _ ≤ ‖zs f hf0 n‖ := Complex.re_le_norm _

/-- The order profile at the sample points. -/
noncomputable def ord (g : R_37) (n : ℕ) : ℕ∞ := analyticOrderAt (g : ℂ → ℂ) (zs f hf0 n)

theorem ord_one (n : ℕ) : ord f hf0 1 n = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr (by simp))

theorem ord_zero (n : ℕ) : ord f hf0 0 n = ⊤ :=
  analyticOrderAt_eq_top.mpr (by filter_upwards with z using by simp)

theorem ord_mul (g h : R_37) (n : ℕ) : ord f hf0 (g * h) n = ord f hf0 g n + ord f hf0 h n := by
  have e : ((g * h : R_37) : ℂ → ℂ) = (g : ℂ → ℂ) * (h : ℂ → ℂ) := rfl
  simp only [ord, e]
  exact R_37.analyticOrderAt_mul (R_37.differentiable g) (R_37.differentiable h) _

theorem le_ord_add (g h : R_37) (n : ℕ) :
    min (ord f hf0 g n) (ord f hf0 h n) ≤ ord f hf0 (g + h) n := by
  have e : ((g + h : R_37) : ℂ → ℂ) = (g : ℂ → ℂ) + (h : ℂ → ℂ) := rfl
  simp only [ord, e]
  exact R_37.le_analyticOrderAt_add_entire _ _ _

theorem exists_ord_pow (k : ℕ) : ∃ g : R_37, ∀ n, ord f hf0 g n = ((n ^ k : ℕ) : ℕ∞) := by
  obtain ⟨g, hg, -, hord⟩ := exists_entire_prescribed_orders (zs f hf0) (zs_injective f hf0)
    (zs_tendsto f hf0) (fun n ↦ n ^ k)
  exact ⟨⟨g, hg⟩, fun n ↦ hord n⟩

/-- The growth-rate primes at the sample points. -/
noncomputable def I (k : ℕ) : Ideal R_37 :=
  orderIdeal (ord f hf0) (ord_zero f hf0) (ord_mul f hf0) (le_ord_add f hf0) k

theorem I_isPrime (k : ℕ) : (I f hf0 k).IsPrime :=
  orderIdeal_isPrime _ _ _ _ (ord_one f hf0) k

theorem I_lt (k : ℕ) : I f hf0 (k + 2) < I f hf0 (k + 1) :=
  orderIdeal_succ_lt _ _ _ _ (exists_ord_pow f hf0) k

theorem I_le_one (k : ℕ) : I f hf0 (k + 1) ≤ I f hf0 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (I_lt f hf0 k).le.trans ih

theorem notMem_I_one : f ∉ I f hf0 1 := by
  intro h
  have h1 := (mem_orderIdeal _ _ _ _).mp h 1
  refine Filter.notMem_hyperfilter_of_finite ((Set.finite_singleton 0).subset ?_) h1
  intro n hn
  have hord : ord f hf0 f n = 0 := analyticOrderAt_eq_zero.mpr (Or.inr (f_zs_ne_zero f hf0 n))
  simp only [Set.mem_ofPred_eq, hord, one_mul, pow_one, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hn
  simp [hn]

end Sample

/-- **Every nonzero entire function avoids a prime `P` at which the localization is not
regular.** -/
theorem exists_notMem_not_isRegularLocalRing {f : R_37} (hf : f ≠ 0) :
    ∃ (P : Ideal R_37) (_ : P.IsPrime), f ∉ P ∧
      ¬ IsRegularLocalRing (Localization.AtPrime P) := by
  have hf0 : ∃ z, (f : ℂ → ℂ) z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (R_37.eq_zero_iff.mpr h)
  have hP := I_isPrime f hf0 1
  refine ⟨I f hf0 1, hP, notMem_I_one f hf0, fun hreg ↦ ?_⟩
  set P := I f hf0 1
  let J : ℕ → Ideal (Localization.AtPrime P) :=
    fun k ↦ (I f hf0 (k + 1)).map (algebraMap R_37 (Localization.AtPrime P))
  have hdisj : ∀ k, Disjoint (P.primeCompl : Set R_37) (I f hf0 (k + 1)) := fun k ↦
    Set.disjoint_left.mpr fun _ hx hxI ↦ hx (I_le_one f hf0 k hxI)
  have hJp : ∀ k, (J k).IsPrime := fun k ↦
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ _ (I_isPrime f hf0 (k + 1))
      (hdisj k)
  have hunder : ∀ k, (J k).under R_37 = I f hf0 (k + 1) := fun k ↦
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl _ (I_isPrime f hf0 (k + 1))
      (hdisj k)
  have hJlt : ∀ k, J (k + 1) < J k := fun k ↦
    lt_of_le_of_ne (Ideal.map_mono (I_lt f hf0 k).le) fun h ↦ (I_lt f hf0 k).ne (by
      rw [← hunder k, ← hunder (k + 1), h])
  have htop := ringKrullDim_eq_top_of_strictAnti J hJp hJlt
  rw [← hreg.spanFinrank_maximalIdeal] at htop
  exact absurd htop (ne_of_beq_false rfl)

end R_37.J0

/-- **The ring of entire functions is not J-0** (`PROP_000142`). -/
@[dart_ring_property]
theorem not_P_142_R_37 : ¬ P_142 R_37 := by
  rintro ⟨_, U, hUo, ⟨p, hpU⟩, hUreg⟩
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpU hUo
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hpf (Submodule.zero_mem _)
  obtain ⟨P, hP, hfP, hN⟩ := R_37.J0.exists_notMem_not_isRegularLocalRing hf0
  have hmem : (⟨P, hP⟩ : PrimeSpectrum R_37) ∈ PrimeSpectrum.basicOpen f := hfP
  exact hN (hUreg (hfU hmem))

end DartLean
