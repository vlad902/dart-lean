module

public import DartLean.Slop.Rings.R_214.AnnPair
public import DartLean.Slop.Rings.R_214.Primes

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # Zero divisors and annihilator witnesses in `RING_000214`

Let `S = K[x₁, x₂, …]/(xₙ(xₙ₋₁ − xₙ))`, `R = S_𝔪 = R_214`, `a = x₂`, `b = x₁ − x₂`
(`ann a = (b)`, `ann b = (a)`, `AnnPair.lean`), and `σ : S → S` the shift `x₁, x₂ ↦ x₁`,
`xₙ ↦ xₙ₋₁`.  The engine of this file:

* `σR`, the extension of `σ` to `R`, has `ker σR = ann x₂` (`σR_eq_zero_iff`), is compatible with
  the points (`θ_{j+1} ∘ σR = θ_{j+2}`, `θ_σR`), and `σ` is surjective.
* **`b`-witness** (`mul_b_eq_zero`): if `θ₁ z ≠ 0` then `z` is a nonzerodivisor on `R b ≅ R/(x₂)`.
  Write `z = p(x₁) + n` with `p = ρ₁ z ≠ 0` and `n ∈ ker ρ₁ = (x₂, x₃, …) ⊆ √(x₂)` (because
  `x_{i+1}^{k+1} = x_iᵏ x_{i+1}`); then `p(x₁)ᴹ` kills `t b` whenever `z` does, and `p(x₁)` is a
  nonzerodivisor of the local ring `R` (`x₁` is, and `p(x₁)/x₁ᵐ` is a unit).
* **Shifted witnesses** (`exists_witness`): for every `j` there is `0 ≠ s ∈ R` such that every `z`
  with `θ_{j+1} z ≠ 0` is a nonzerodivisor on `R s` — `s = x₂ · σ⁻¹(s')`, pulling the witness
  for `j` back through `σ`.
* **Recursion** (`zd_aux`): if a finite family `A ⊆ S` is killed by `g ≠ 0`, then either `g b ≠ 0`
  (so `A ⊆ ker ρ₁` by the `b`-witness) or `x₂ g ≠ 0`, `σR g ≠ 0` kills `σ(A)`; after finitely many
  shifts `σᴺ(A) ⊆ K[x₁]`, where nonzero elements are nonzerodivisors.  So `A ⊆ ker ρ_{k+1}` for one
  common `k`.
* `Q_{k+1}` (`1 ≤ k + 1 < ∞`) is a minimal prime (`Q_mem_minimalPrimes`).

Consequences (`Subsets.lean` of `R_214`, `R_215`): the zero divisors of `R_214` are
`⋃_{k ≥ 1} Q_k`, its singular ideal is its nilradical, and likewise for `R_214[X]`. -/

namespace R_214

variable (prm : R_214.Param.{u})

local notation "alg" => algebraMap (R_214Base prm) (R_214 prm)

/-! ### The shift `σ` -/

theorem σ_π (F : R_214Poly prm) : σ prm (π_214 prm F) = π_214 prm (rename sd F) := rfl

theorem σ_π_C (c : prm.K) : σ prm (π_214 prm (C c)) = π_214 prm (C c) := by
  rw [σ_π, rename_C]

theorem σ_surjective : Function.Surjective (σ prm) := by
  intro f
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  refine ⟨π_214 prm (rename (· + 1) F), ?_⟩
  have h : sd ∘ (· + 1) = id := funext sd_succ
  rw [σ_π, rename_rename, h, rename_id_apply]

theorem ev_σ (f : R_214Base prm) : ev_214 prm (σ prm f) = ev_214 prm f := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  rw [σ_π, ev_214_π, ev_214_π, eval_rename]
  rfl

theorem primeCompl_le_comap_σ :
    (m_214 prm).primeCompl ≤ (m_214 prm).primeCompl.comap (σ prm) := by
  intro s hs
  have hs' : s ∉ m_214 prm := hs
  change σ prm s ∉ m_214 prm
  rw [m_214_eq_ker, RingHom.mem_ker] at hs' ⊢
  rwa [ev_σ]

/-- The extension of `σ` to `R_214`. -/
noncomputable def σR : R_214 prm →+* R_214 prm :=
  IsLocalization.map (M := (m_214 prm).primeCompl) (T := (m_214 prm).primeCompl) (R_214 prm)
    (σ prm) (primeCompl_le_comap_σ prm)

theorem σR_algebraMap (a : R_214Base prm) : σR prm (alg a) = alg (σ prm a) :=
  IsLocalization.map_eq _ _

theorem σ_b : σ prm (x_214 prm 1 - x_214 prm 2) = 0 := by
  rw [map_sub, σ_x, σ_x, show sd 2 = 1 from rfl, sd_one, sub_self]

/-- `σR z = 0 → x₂ z = 0`. -/
theorem mul_eq_zero_of_σR_eq_zero {z : R_214 prm} (h : σR prm z = 0) :
    alg (x_214 prm 2) * z = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl z
  rw [σR, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at h
  obtain ⟨c, hc⟩ := h
  have hσ : σ prm a = 0 :=
    (mem_nonZeroDivisors_iff.mp (primeCompl_le_nonZeroDivisors prm c.property)).1 _ hc
  have hJ : a ∈ J prm := by
    have h3 := congrArg (τ prm) hσ
    rw [map_zero, ← RingHom.comp_apply, τ_σ, Ideal.Quotient.eq_zero_iff_mem] at h3
    exact h3
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hJ
  have h0 : x_214 prm 2 * (r * (x_214 prm 1 - x_214 prm 2)) = 0 := by
    rw [mul_left_comm, x_two_mul_rel, mul_zero]
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, h0, IsLocalization.mk'_zero]

/-- `x₂ z = 0 → σR z = 0`. -/
theorem σR_eq_zero_of_mul_eq_zero {z : R_214 prm} (h : alg (x_214 prm 2) * z = 0) :
    σR prm z = 0 := by
  have hz : z ∈ BadRelation.ann (alg (x_214 prm 2)) := by
    rw [BadRelation.ann, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
    exact h
  rw [ann_a] at hz
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [map_mul, σR_algebraMap, σ_b, map_zero, mul_zero]

theorem σR_eq_zero_iff (z : R_214 prm) : σR prm z = 0 ↔ alg (x_214 prm 2) * z = 0 :=
  ⟨mul_eq_zero_of_σR_eq_zero prm, σR_eq_zero_of_mul_eq_zero prm⟩

theorem pt_sd (j : ℕ) (n : ℕ+) :
    pt prm ((j + 1 : ℕ) : ℕ∞) (sd n) = pt prm ((j + 2 : ℕ) : ℕ∞) n := by
  rcases eq_or_ne n 1 with rfl | h1
  · simp [pt, sd_one]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, n = m + 1 := by
      refine ⟨Nat.toPNat' ((n : ℕ) - 1), PNat.eq ?_⟩
      have := n.pos
      have hn' : (n : ℕ) ≠ 1 := fun h => h1 (PNat.eq h)
      simp [Nat.toPNat', PNat.add_coe]
      omega
    rw [sd_succ]
    simp only [pt, PNat.add_coe, PNat.val_ofNat, Nat.cast_le]
    congr 1
    simp only [eq_iff_iff]
    omega

theorem ρ_σ (j : ℕ) (a : R_214Base prm) :
    ρ prm ((j + 1 : ℕ) : ℕ∞) (σ prm a) = ρ prm ((j + 2 : ℕ) : ℕ∞) a := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  rw [σ_π, ρ_π, ρ_π, aeval_rename,
    show pt prm ((j + 1 : ℕ) : ℕ∞) ∘ sd = pt prm ((j + 2 : ℕ) : ℕ∞) from funext (pt_sd prm j)]

theorem θ_σR (j : ℕ) (z : R_214 prm) :
    θ prm ((j + 1 : ℕ) : ℕ∞) (σR prm z) = θ prm ((j + 2 : ℕ) : ℕ∞) z := by
  have : (θ prm ((j + 1 : ℕ) : ℕ∞)).comp (σR prm) = θ prm ((j + 2 : ℕ) : ℕ∞) := by
    refine IsLocalization.ringHom_ext (m_214 prm).primeCompl (RingHom.ext fun a => ?_)
    simp only [RingHom.comp_apply, σR_algebraMap, θ_algebraMap, ρ_σ]
  exact RingHom.congr_fun this z

theorem θ_mk'_eq_zero_iff (k : ℕ∞) (a : R_214Base prm) (s : (m_214 prm).primeCompl) :
    θ prm k (IsLocalization.mk' (R_214 prm) a s) = 0 ↔ ρ prm k a = 0 := by
  refine ⟨θ_mk'_eq_zero prm, fun h => ?_⟩
  have hspec := IsLocalization.mk'_spec (R_214 prm) a s
  have h2 := congrArg (θ prm k) hspec
  rw [map_mul, θ_algebraMap, θ_algebraMap, h, map_zero] at h2
  have hne : algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))
      (ρ prm k (s : R_214Base prm)) ≠ 0 := by
    rw [← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)))]
    exact (IsFractionRing.injective (Polynomial prm.K) _).ne (ρ_ne_zero_of_mem prm _ s.property)
  exact (mul_eq_zero.mp h2).resolve_right hne

theorem θ_algebraMap_eq_zero_iff (k : ℕ∞) (a : R_214Base prm) :
    θ prm k (alg a) = 0 ↔ ρ prm k a = 0 := by
  rw [θ_algebraMap, ← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))),
    (IsFractionRing.injective (Polynomial prm.K) (FractionRing (Polynomial prm.K))).eq_iff]

/-! ### Polynomials in `x₁` -/

/-- `K[T] → S`, `T ↦ x₁`. -/
noncomputable def ι : Polynomial prm.K →+* R_214Base prm :=
  Polynomial.eval₂RingHom ((π_214 prm).comp C) (x_214 prm 1)

theorem ι_C (c : prm.K) : ι prm (Polynomial.C c) = π_214 prm (C c) := by
  simp [ι]

theorem ι_X : ι prm Polynomial.X = x_214 prm 1 := by
  simp [ι]

theorem ρ_ι {k : ℕ∞} (hk : 1 ≤ k) (p : Polynomial prm.K) : ρ prm k (ι prm p) = p := by
  have : (ρ prm k).comp (ι prm) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, ι_C, ρ_π, aeval_C, RingHom.id_apply]
      rfl
    · simp only [RingHom.comp_apply, ι_X, ρ_x, pt, RingHom.id_apply]
      simp [hk]
  exact RingHom.congr_fun this p

theorem σ_ι (p : Polynomial prm.K) : σ prm (ι prm p) = ι prm p := by
  have : (σ prm).comp (ι prm) = ι prm := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, ι_C, σ_π_C]
    · simp only [RingHom.comp_apply, ι_X, σ_x, sd_one]
  exact RingHom.congr_fun this p

/-- `x₁ᵐ` is a nonzerodivisor of `R_214`. -/
theorem eq_zero_of_x_one_pow_mul (m : ℕ) {w : R_214 prm}
    (h : alg (x_214 prm 1) ^ m * w = 0) : w = 0 := by
  induction m generalizing w with
  | zero => simpa using h
  | succ m ih =>
    apply mul_x_one_eq_zero_loc prm
    apply ih
    rw [← h]
    ring

/-- **A nonzero polynomial in `x₁` is a nonzerodivisor of `R_214`.** -/
theorem eq_zero_of_ι_mul {p : Polynomial prm.K} (hp : p ≠ 0) {w : R_214 prm}
    (h : alg (ι prm p) * w = 0) : w = 0 := by
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  set m := p.rootMultiplicity 0
  have hq0 : q.eval 0 ≠ 0 := fun h0 => hq (Polynomial.dvd_iff_isRoot.mpr h0)
  have hmem : ι prm q ∈ (m_214 prm).primeCompl := by
    change ι prm q ∉ m_214 prm
    rw [m_214_eq_ker, RingHom.mem_ker, ← eval_zero_ρ prm 1, ρ_ι prm le_rfl]
    exact hq0
  have hu : IsUnit (alg (ι prm q)) := IsLocalization.map_units (R_214 prm) ⟨_, hmem⟩
  apply eq_zero_of_x_one_pow_mul prm m
  apply hu.mul_left_cancel
  rw [mul_zero, ← h, hpq, map_mul, map_mul, map_pow, map_sub, Polynomial.C_0, map_zero, sub_zero, ι_X,
    map_pow]
  ring

/-! ### The `b`-witness -/

theorem xs_succ_pow (i k : ℕ) : xs prm (i + 1) ^ (k + 1) = xs prm i ^ k * xs prm (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    linear_combination (xs prm i ^ k) * xs_rel prm i

theorem xs_pow_mem (i : ℕ) : xs prm (i + 1) ^ (i + 1) ∈ Ideal.span {x_214 prm 2} := by
  induction i with
  | zero =>
    rw [pow_one]
    exact Ideal.mem_span_singleton_self (x_214 prm 2)
  | succ i ih =>
    rw [xs_succ_pow]
    exact Ideal.mul_mem_right _ _ ih

theorem x_mem_radical {n : ℕ+} (hn : n ≠ 1) :
    x_214 prm n ∈ (Ideal.span {x_214 prm 2}).radical := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, n.natPred = i + 1 := by
    refine ⟨n.natPred - 1, ?_⟩
    have : n.natPred ≠ 0 := by
      intro h
      apply hn
      rw [← PNat.succPNat_natPred n, h]
      rfl
    omega
  have hx := xs_natPred prm n
  rw [hi] at hx
  rw [← hx]
  exact ⟨i + 1, xs_pow_mem prm i⟩

/-- `a − ρ₁(a)(x₁) ∈ √(x₂)`. -/
theorem sub_ι_ρ_mem_radical (a : R_214Base prm) :
    a - ι prm (ρ prm 1 a) ∈ (Ideal.span {x_214 prm 2}).radical := by
  set I := (Ideal.span {x_214 prm 2}).radical
  have : (Ideal.Quotient.mk I).comp ((ι prm).comp (ρ prm 1)) = Ideal.Quotient.mk I := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change Ideal.Quotient.mk I (ι prm (ρ prm 1 (π_214 prm (C c)))) =
        Ideal.Quotient.mk I (π_214 prm (C c))
      rw [ρ_π, aeval_C]
      change Ideal.Quotient.mk I (ι prm (Polynomial.C c)) = _
      rw [ι_C]
    · intro n
      change Ideal.Quotient.mk I (ι prm (ρ prm 1 (x_214 prm n))) =
        Ideal.Quotient.mk I (x_214 prm n)
      rw [ρ_x]
      rcases eq_or_ne n 1 with rfl | hn
      · simp [pt, ι_X]
      · have hpt : pt prm 1 n = 0 := by
          have : ¬ ((n : ℕ) : ℕ∞) ≤ 1 := by
            have : (n : ℕ) ≠ 1 := fun h => hn (PNat.eq h)
            have := n.pos
            exact_mod_cast (by omega : ¬ (n : ℕ) ≤ 1)
          simp [pt, this]
        rw [hpt, map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact x_mem_radical prm hn
  have h := RingHom.congr_fun this a
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact Ideal.Quotient.eq.mp h.symm

/-- **The `b`-witness**: if `θ₁ z ≠ 0`, then `z` is a nonzerodivisor on `R (x₁ − x₂)`. -/
theorem mul_b_eq_zero {z t : R_214 prm} (hz : θ prm 1 z ≠ 0)
    (h : t * alg (x_214 prm 1 - x_214 prm 2) * z = 0) :
    t * alg (x_214 prm 1 - x_214 prm 2) = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (m_214 prm).primeCompl z
  have hp : ρ prm 1 a ≠ 0 := fun h0 => hz ((θ_mk'_eq_zero_iff prm 1 a s).mpr h0)
  set w := t * alg (x_214 prm 1 - x_214 prm 2)
  have hwa : w * alg a = 0 := by
    rw [← IsLocalization.mk'_spec (R_214 prm) a s, ← mul_assoc, h, zero_mul]
  set p := ρ prm 1 a
  set n := a - ι prm p
  obtain ⟨M, hM⟩ := sub_ι_ρ_mem_radical prm a
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hM
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (ι prm p) (-n) M
  have hsum : ι prm p - -n = a := by simp [n]
  rw [hsum] at hc
  have hnb : (-n) ^ M * (x_214 prm 1 - x_214 prm 2) = 0 := by
    rw [neg_pow, ← hr]
    linear_combination ((-1) ^ M * r) * x_two_mul_rel prm
  have key : ι prm (p ^ M) * (x_214 prm 1 - x_214 prm 2) =
      a * c * (x_214 prm 1 - x_214 prm 2) := by
    rw [map_pow, ← hc]
    linear_combination hnb
  apply eq_zero_of_ι_mul prm (pow_ne_zero M hp)
  calc alg (ι prm (p ^ M)) * w
      = t * alg (ι prm (p ^ M) * (x_214 prm 1 - x_214 prm 2)) := by
        simp only [w, map_mul]; ring
    _ = alg c * (w * alg a) := by rw [key]; simp only [w, map_mul]; ring
    _ = 0 := by rw [hwa, mul_zero]

/-- **Witnesses for every component**: for each `j` there is `s ∈ S` with `s ≠ 0` in `R_214` such
that every `z` with `θ_{j+1} z ≠ 0` is a nonzerodivisor on `R_214 s`. -/
theorem exists_witness (j : ℕ) : ∃ s : R_214Base prm, alg s ≠ 0 ∧
    ∀ z t : R_214 prm, θ prm ((j + 1 : ℕ) : ℕ∞) z ≠ 0 → t * alg s * z = 0 → t * alg s = 0 := by
  induction j with
  | zero =>
    refine ⟨x_214 prm 1 - x_214 prm 2, x_one_sub_x_two_ne_zero prm, fun z t hz h => ?_⟩
    exact mul_b_eq_zero prm (by simpa using hz) h
  | succ j ih =>
    obtain ⟨s', hs'0, hs'⟩ := ih
    obtain ⟨u, rfl⟩ := σ_surjective prm s'
    refine ⟨x_214 prm 2 * u, fun h0 => hs'0 ?_, fun z t hz h => ?_⟩
    · rw [← σR_algebraMap]
      exact σR_eq_zero_of_mul_eq_zero prm (by rw [← map_mul]; exact h0)
    · have h1 : σR prm (t * alg u * z) = 0 := by
        apply σR_eq_zero_of_mul_eq_zero prm
        rw [← h, map_mul]; ring
      rw [map_mul, map_mul, σR_algebraMap] at h1
      have hz' : θ prm ((j + 1 : ℕ) : ℕ∞) (σR prm z) ≠ 0 := by
        rw [θ_σR]; exact hz
      have h2 := hs' _ _ hz' h1
      rw [← σR_algebraMap, ← map_mul] at h2
      have h3 := mul_eq_zero_of_σR_eq_zero prm h2
      rw [map_mul, ← h3]; ring

/-! ### Zero divisors -/

theorem σ_iterate_x (M : ℕ) (n : ℕ+) : (σ prm)^[M] (x_214 prm n) = x_214 prm (sd^[M] n) := by
  induction M with
  | zero => rfl
  | succ M ih => rw [Function.iterate_succ_apply', ih, σ_x, Function.iterate_succ_apply']

theorem sd_iterate_eq_one (M : ℕ) : ∀ n : ℕ+, (n : ℕ) ≤ M + 1 → sd^[M] n = 1 := by
  induction M with
  | zero =>
    intro n h
    rw [Function.iterate_zero_apply]
    exact PNat.eq (by have := n.pos; rw [PNat.one_coe]; omega)
  | succ M ih =>
    intro n h
    rw [Function.iterate_succ_apply]
    apply ih
    rcases eq_or_ne n 1 with rfl | h1
    · simp [sd_one]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, n = m + 1 := by
        refine ⟨Nat.toPNat' ((n : ℕ) - 1), PNat.eq ?_⟩
        have := n.pos
        have hn' : (n : ℕ) ≠ 1 := fun h => h1 (PNat.eq h)
        simp [Nat.toPNat', PNat.add_coe]
        omega
      rw [sd_succ]
      simp only [PNat.add_coe, PNat.val_ofNat] at h
      omega

theorem σ_iterate_mem_of_le {N M : ℕ} (hNM : N ≤ M) {a : R_214Base prm}
    (h : (σ prm)^[N] a ∈ Set.range (ι prm)) : (σ prm)^[M] a ∈ Set.range (ι prm) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [add_comm, Function.iterate_add_apply, ← hp]
  exact (Function.iterate_fixed (σ_ι prm p) d).symm

/-- Every element of `S` is shifted into `K[x₁]` after finitely many steps. -/
theorem exists_σ_iterate_mem (a : R_214Base prm) :
    ∃ N : ℕ, (σ prm)^[N] a ∈ Set.range (ι prm) := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm a
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, ι_C prm c⟩
  | add F G hF hG =>
    obtain ⟨N, hN⟩ := hF
    obtain ⟨M, hM⟩ := hG
    obtain ⟨p, hp⟩ := σ_iterate_mem_of_le prm (le_max_left N M) hN
    obtain ⟨q, hq⟩ := σ_iterate_mem_of_le prm (le_max_right N M) hM
    exact ⟨max N M, p + q, by rw [map_add, map_add, _root_.iterate_map_add, hp, hq]⟩
  | mul_X F n hF =>
    obtain ⟨N, hN⟩ := hF
    obtain ⟨p, hp⟩ := σ_iterate_mem_of_le prm (le_max_left N n) hN
    refine ⟨max N n, p * Polynomial.X, ?_⟩
    rw [map_mul, map_mul, _root_.iterate_map_mul, hp, ι_X]
    change _ = _ * (σ prm)^[max N n] (x_214 prm n)
    rw [σ_iterate_x, sd_iterate_eq_one _ _ (by have := le_max_right N (n : ℕ); omega)]

/-- **The recursion**: a family of elements of `S` with a common nonzero annihilator in `R_214`
lies in one `ker ρ_{k+1}`. -/
theorem zd_aux (N : ℕ) : ∀ A : Set (R_214Base prm),
    (∀ a ∈ A, (σ prm)^[N] a ∈ Set.range (ι prm)) → ∀ g : R_214 prm, g ≠ 0 →
    (∀ a ∈ A, alg a * g = 0) → ∃ k : ℕ, ∀ a ∈ A, ρ prm ((k + 1 : ℕ) : ℕ∞) a = 0 := by
  induction N with
  | zero =>
    intro A hA g hg hAg
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨p, hp⟩ := hA a ha
    rw [Function.iterate_zero_apply] at hp
    subst hp
    rw [Nat.cast_one, ρ_ι prm le_rfl]
    by_contra hne
    exact hg (eq_zero_of_ι_mul prm hne (hAg _ ha))
  | succ N ih =>
    intro A hA g hg hAg
    by_cases hb : g * alg (x_214 prm 1 - x_214 prm 2) = 0
    · have hx2 : alg (x_214 prm 2) * g ≠ 0 := by
        intro h2
        apply hg
        apply mul_x_one_eq_zero_loc prm
        have : alg (x_214 prm 1) = alg (x_214 prm 2) + alg (x_214 prm 1 - x_214 prm 2) := by
          rw [map_sub]; ring
        rw [this]
        linear_combination h2 + hb
      have hσg : σR prm g ≠ 0 := fun h0 => hx2 (mul_eq_zero_of_σR_eq_zero prm h0)
      obtain ⟨k, hk⟩ := ih (σ prm '' A)
        (by
          rintro _ ⟨a, ha, rfl⟩
          rw [← Function.iterate_succ_apply]
          exact hA a ha)
        (σR prm g) hσg
        (by
          rintro _ ⟨a, ha, rfl⟩
          rw [← σR_algebraMap, ← map_mul, hAg a ha, map_zero])
      refine ⟨k + 1, fun a ha => ?_⟩
      rw [← ρ_σ]
      exact hk _ ⟨a, ha, rfl⟩
    · refine ⟨0, fun a ha => ?_⟩
      by_contra hne
      apply hb
      refine mul_b_eq_zero prm (z := alg a) ?_ ?_
      · rw [Ne, θ_algebraMap_eq_zero_iff]
        simpa using hne
      · linear_combination alg (x_214 prm 1 - x_214 prm 2) * hAg a ha

/-! ### The minimal primes `Q_{k+1}` -/

theorem θ_x (k : ℕ∞) (n : ℕ+) :
    θ prm k (alg (x_214 prm n)) =
      algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)) (pt prm k n) := by
  rw [θ_algebraMap, ρ_x]

theorem pt_coe (k : ℕ) (n : ℕ+) :
    pt prm (k : ℕ∞) n = if (n : ℕ) ≤ k then Polynomial.X else 0 := by
  simp [pt, Nat.cast_le]

theorem algebraMap_X_ne_zero :
    algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K)) Polynomial.X ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (Polynomial prm.K) (FractionRing (Polynomial prm.K))),
    (IsFractionRing.injective (Polynomial prm.K) (FractionRing (Polynomial prm.K))).eq_iff]
  exact Polynomial.X_ne_zero

/-- **`Q_{k+1}` is a minimal prime of `R_214`** (`k ∈ ℕ`). -/
theorem Q_mem_minimalPrimes (k : ℕ) : Q prm ((k + 1 : ℕ) : ℕ∞) ∈ minimalPrimes (R_214 prm) := by
  refine ⟨⟨inferInstance, bot_le⟩, fun p ⟨hp, _⟩ hle => ?_⟩
  obtain ⟨j, hj⟩ := exists_Q_le prm p
  have hjk := hj.trans hle
  suffices hjeq : j = ((k + 1 : ℕ) : ℕ∞) by rw [← hjeq]; exact hj
  induction j using ENat.recTopCoe with
  | top =>
    exfalso
    -- `x_{k+1} − x_{k+2} ∈ Q_⊤ ∖ Q_{k+1}`
    have hmem : alg (x_214 prm (k.succPNat) - x_214 prm ((k + 1).succPNat)) ∈ Q prm ⊤ := by
      rw [Q, RingHom.mem_ker, map_sub, map_sub, θ_x, θ_x]
      simp [pt]
    have h2 := hjk hmem
    rw [Q, RingHom.mem_ker, map_sub, map_sub, θ_x, θ_x] at h2
    have h3 : pt prm ((k + 1 : ℕ) : ℕ∞) (k.succPNat) = Polynomial.X := by
      rw [pt_coe]; simp
    have h4 : pt prm ((k + 1 : ℕ) : ℕ∞) ((k + 1).succPNat) = 0 := by
      rw [pt_coe]; simp
    rw [h3, h4, map_zero, sub_zero] at h2
    exact algebraMap_X_ne_zero prm h2
  | coe m =>
    rcases lt_trichotomy m (k + 1) with hm | rfl | hm
    · exfalso
      -- `x_{m+1} ∈ Q_m ∖ Q_{k+1}`
      have hmem : alg (x_214 prm m.succPNat) ∈ Q prm m := by
        rw [Q, RingHom.mem_ker, θ_x]
        rw [pt_coe]; simp [show ¬ m + 1 ≤ m by omega]
      have h2 := hjk hmem
      rw [Q, RingHom.mem_ker, θ_x] at h2
      have h3 : pt prm ((k + 1 : ℕ) : ℕ∞) m.succPNat = Polynomial.X := by
        rw [pt_coe]; simp [show m + 1 ≤ k + 1 by omega]
      rw [h3] at h2
      exact algebraMap_X_ne_zero prm h2
    · rfl
    · exfalso
      have hmem : alg (x_214 prm (k.succPNat) - x_214 prm ((k + 1).succPNat)) ∈ Q prm m := by
        rw [Q, RingHom.mem_ker, map_sub, map_sub, θ_x, θ_x]
        rw [pt_coe, pt_coe]; simp [show k + 1 ≤ m by omega, show k + 1 + 1 ≤ m by omega]
      have h2 := hjk hmem
      rw [Q, RingHom.mem_ker, map_sub, map_sub, θ_x, θ_x] at h2
      have h3 : pt prm ((k + 1 : ℕ) : ℕ∞) (k.succPNat) = Polynomial.X := by
        rw [pt_coe]; simp
      have h4 : pt prm ((k + 1 : ℕ) : ℕ∞) ((k + 1).succPNat) = 0 := by
        rw [pt_coe]; simp
      rw [h3, h4, map_zero, sub_zero] at h2
      exact algebraMap_X_ne_zero prm h2

/-- A non-nilpotent element is nonzero at some finite point `θ_{j+1}`. -/
theorem exists_θ_succ_ne_zero {z : R_214 prm} {k : ℕ∞} (hk : θ prm k z ≠ 0) :
    ∃ j : ℕ, θ prm ((j + 1 : ℕ) : ℕ∞) z ≠ 0 := by
  induction k using ENat.recTopCoe with
  | top =>
    obtain ⟨N, hN, h⟩ := exists_θ_ne_zero_of_top prm hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact ⟨j, h⟩
  | coe n =>
    rcases n with _ | j
    · exact ⟨0, by simpa using exists_θ_ne_zero_of_zero prm (by exact_mod_cast hk)⟩
    · exact ⟨j, hk⟩

end R_214

end DartLean
