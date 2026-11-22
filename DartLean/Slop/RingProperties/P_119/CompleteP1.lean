module

public import DartLean.Slop.RingProperties.P_119.PowerSeriesTransfer
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

/-! # Complete integrally closed local domains satisfy (P_1)

Condition (P_1) of D. F. Anderson, D. E. Dobbs, M. Roitman, "When is a power series ring n-root
closed?", J. Pure Appl. Algebra 114 (1997) 111–131, for a domain `A` with fraction field `L` and
complete integral closure `A*`: if `a ∈ A`, `b ∈ A*` and `ab ∈ A`, then `ab² ∈ A`.

**Main result** (new). Let `A` be an integrally closed local domain
which is complete and separated along a descending filtration `K` with `𝔪ⁿ ≤ K n`
(`IsLocalFiltComplete A K`; e.g. any `𝔪`-adically complete one, or the completion of a local ring).
Then `A` satisfies (P_1) (`p1_of_isLocalFiltComplete`), and hence `abⁿ ∈ A` for all `n`
(`pow_mem_of_isLocalFiltComplete`). No hypothesis on the residue field or characteristic is needed.

## Proof

WLOG `a ∈ 𝔪` (if `a` is a unit, `ab² = (ab)²/a`). Fix `c ≠ 0` with `c · A[b] ⊆ A` and let
`φ : A[b]⟦X⟧ → L`, `F ↦ c⁻¹ evalK_a (cF)`, be the transfer map (`IsFiltComplete.transfer`).

* **Collapse** (`mem_maximalIdeal_pow_of_eq_pow_mul_transfer`). If `t ∈ A` and `t = aⁿ φ(G)`,
  `n ≥ 1`, then `t ∈ 𝔪ⁿ`: with `Z = -G + X Zⁿ⁺¹` (formal fixed point), `y := a φ(Z)` is a root of
  the monic `Yⁿ⁺¹ - aⁿ⁻¹Y - t`, so `y ∈ A`; `y` is not a unit (else `1 = aᵏ φ(…)` for all `k`,
  forcing `c ∈ ⋂ aᵏ A = 0`), so `t = yⁿ⁺¹ - aⁿ⁻¹ y ∈ 𝔪ⁿ`.
* **Approximation.** With `Z_N = -b² + X^{N+1} Z_N^{N+3}`, `α_N := a φ(Z_N)` is a root of
  `Y^{N+3} - aY - (ab)²`, so `α_N ∈ A`, and `α_N + ab² = a^{N+2} φ(Z_N^{N+3})`.
* **Closure.** By Collapse, `α_{N+1} - α_N ∈ 𝔪^{N+2}`, so `α_N → α` in `A`; then
  `c(ab² + α) ∈ ⋂ K N = 0`, so `ab² = -α ∈ A`.

Infrastructure for `MP_14 P_119`. -/

namespace DartLean

section

/-! ### Formal fixed points `Z = g + Xʲ Zᵏ` in `R⟦X⟧`

For a commutative ring `R`, `g : R⟦X⟧`, `j ≥ 1` and `k : ℕ`, the equation `Z = g + Xʲ * Zᵏ` has
a solution in `R⟦X⟧` (`powerSeries_exists_eq_add_X_pow_mul_pow`): the coefficient of `Xⁿ` in
`Xʲ Zᵏ` only depends on the coefficients of `Z` below `n`, so the iterates `g, g + Xʲgᵏ, …`
stabilise coefficientwise.

Used for the "transfer" arguments behind `p1_of_isLocalFiltComplete`
(`DartLean.Slop.RingProperties.P_119.CompleteP1`): every complete integrally closed local domain
satisfies condition (P_1) of D. F. Anderson, D. E. Dobbs, M. Roitman, "When is a power series ring
n-root closed?", J. Pure Appl. Algebra 114 (1997)
111–131. Infrastructure for `MP_14 P_119`. -/


open PowerSeries

variable {R : Type*} [CommRing R]

/-- A power series divisible by every power of `X` is zero. -/
theorem powerSeries_eq_zero_of_forall_X_pow_dvd {f : R⟦X⟧} (h : ∀ m, X ^ m ∣ f) : f = 0 := by
  ext n
  exact X_pow_dvd_iff.mp (h (n + 1)) n (Nat.lt_succ_self n)

/-- **Formal fixed points.** For `j ≥ 1`, the equation `Z = g + Xʲ * Zᵏ` has a solution
`Z : R⟦X⟧`. -/
theorem powerSeries_exists_eq_add_X_pow_mul_pow (g : R⟦X⟧) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∃ Z : R⟦X⟧, Z = g + X ^ j * Z ^ k := by
  set f : R⟦X⟧ → R⟦X⟧ := fun Z ↦ g + X ^ j * Z ^ k with hf
  -- `f` raises the `X`-adic agreement of its arguments by `j ≥ 1`.
  have hcontr : ∀ {m : ℕ} {Y Y' : R⟦X⟧}, X ^ m ∣ Y - Y' → X ^ (m + 1) ∣ f Y - f Y' := by
    intro m Y Y' h
    have : f Y - f Y' = X ^ j * (Y ^ k - Y' ^ k) := by simp only [hf]; ring
    rw [this]
    refine (pow_dvd_pow X (by omega : m + 1 ≤ j + m)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (h.trans (sub_dvd_pow_sub_pow Y Y' k))
  set s : ℕ → R⟦X⟧ := fun i ↦ f^[i] g with hs
  have hsucc : ∀ i, s (i + 1) = f (s i) := fun i ↦ Function.iterate_succ_apply' f i g
  have h1 : ∀ i, X ^ i ∣ s (i + 1) - s i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => simpa only [← hsucc] using hcontr ih
  have h2 : ∀ i m, i ≤ m → X ^ i ∣ s m - s i := by
    intro i m him
    induction m, him using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      rw [show s (m + 1) - s i = (s (m + 1) - s m) + (s m - s i) by ring]
      exact dvd_add ((pow_dvd_pow X him).trans (h1 m)) ih
  set Z : R⟦X⟧ := mk fun n ↦ coeff n (s (n + 1)) with hZ
  have h3 : ∀ m, X ^ m ∣ Z - s m := by
    intro m
    rw [X_pow_dvd_iff]
    intro n hn
    have := X_pow_dvd_iff.mp (h2 (n + 1) m hn) n (Nat.lt_succ_self n)
    rw [map_sub] at this ⊢
    rw [hZ, coeff_mk, ← neg_sub, this, neg_zero]
  refine ⟨Z, sub_eq_zero.mp (powerSeries_eq_zero_of_forall_X_pow_dvd fun m ↦ ?_)⟩
  rw [show Z - (g + X ^ j * Z ^ k) = (Z - s (m + 1)) + (f (s m) - f Z) by
    rw [hsucc]; simp only [hf]; ring]
  exact dvd_add ((pow_dvd_pow X (Nat.le_succ m)).trans (h3 (m + 1)))
    ((pow_dvd_pow X (Nat.le_succ m)).trans (hcontr (by
      rw [← neg_sub]; exact (dvd_neg).mpr (h3 m))))


end


open PowerSeries IsLocalRing

variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L]

/-- A root of the monic `Yᵐ - pY - q` (`m ≥ 2`) is integral. -/
theorem isIntegral_of_pow_sub_mul_sub_eq_zero {y : L} {m : ℕ} (hm : 2 ≤ m) (p q : A)
    (h : y ^ m - algebraMap A L p * y - algebraMap A L q = 0) : IsIntegral A y := by
  refine ⟨Polynomial.X ^ m - (Polynomial.C p * Polynomial.X + Polynomial.C q), ?_, ?_⟩
  · refine Polynomial.monic_X_pow_sub ?_
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_le p).trans_lt (by exact_mod_cast (by omega : 1 < m))
    · exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast (by omega : 0 < m))
  · rw [← Polynomial.aeval_def]
    simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [← h]
    ring

variable [IsLocalRing A] [IsFractionRing A L] [IsIntegrallyClosed A]
  {K : ℕ → Ideal A} (hK : IsLocalFiltComplete A K)

include hK in
/-- **Collapse.** If `t ∈ A` equals `aⁿ φ(G)` for the transfer map `φ` (with `a ∈ 𝔪`, `n ≥ 1`), then
`t ∈ 𝔪ⁿ`. -/
theorem mem_maximalIdeal_pow_of_eq_pow_mul_transfer {a : A} (ha : a ∈ maximalIdeal A)
    {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
    (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range) {t : A} {n : ℕ} (hn : 1 ≤ n)
    {G : PowerSeries B}
    (ht : algebraMap A L t = algebraMap A L a ^ n * hK.transfer (hK.pow_mem ha) hc0 hc G) :
    t ∈ maximalIdeal A ^ n := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set φ := hK.transfer (hK.pow_mem ha) hc0 hc with hφ
  obtain ⟨Z, hZ⟩ := powerSeries_exists_eq_add_X_pow_mul_pow (-G) le_rfl (n + 2)
  have hZ' : φ Z = -φ G + algebraMap A L a * φ Z ^ (n + 2) := by
    conv_lhs => rw [hZ]
    rw [map_add, map_neg, hK.transfer_X_pow_mul, pow_one, map_pow]
  set y := algebraMap A L a * φ Z with hy
  have hroot : y ^ (n + 2) - algebraMap A L (a ^ n) * y - algebraMap A L t = 0 := by
    rw [ht, hy, map_pow]
    linear_combination (-(algebraMap A L a ^ (n + 1))) * hZ'
  obtain ⟨y', hy'⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_of_pow_sub_mul_sub_eq_zero (by omega) _ _ hroot)
  have hinj := FaithfulSMul.algebraMap_injective A L
  have hy'm : y' ∈ maximalIdeal A := by
    by_contra hnm
    have hu : IsUnit y' := by
      by_contra h
      exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr h)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    set H : PowerSeries B := C (algebraMap A B v) * Z
    have h1 : algebraMap A L a * φ H = 1 := by
      rw [map_mul, hK.transfer_algebraMap, ← mul_assoc, mul_comm (algebraMap A L a),
        mul_assoc, ← hy, ← hy', ← map_mul, mul_comm, hv, map_one]
    apply hc0
    refine hK.eq_zero_of_forall_mem_span_pow (hK.pow_mem ha) fun k ↦ ?_
    obtain ⟨w, hw⟩ := hK.algebraMap_mul_transfer_mem_range (hK.pow_mem ha) hc0 hc (H ^ k)
    refine Ideal.mem_span_singleton'.mpr ⟨w, hinj ?_⟩
    rw [map_mul, hw, map_pow, map_pow]
    have hk : (algebraMap A L a * φ H) ^ k = 1 := by rw [h1, one_pow]
    linear_combination (algebraMap A L c) * hk
  have ht' : t = y' ^ (n + 2) - a ^ n * y' := by
    apply hinj
    rw [map_sub, map_mul, map_pow, hy']
    linear_combination -hroot
  rw [ht']
  refine Ideal.sub_mem _ ?_ ?_
  · exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hy'm _)
  · rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha _) hy'm

omit [IsLocalRing A] [IsFractionRing A L] [IsIntegrallyClosed A] in
/-- If `r • bⁿ ∈ A` for all `n`, then `r · A[b] ⊆ A`. -/
theorem algebraMap_mul_mem_range_of_mem_adjoin {b : L} {r : A}
    (hr : ∀ n, r • b ^ n ∈ (algebraMap A L).range) {x : L} (hx : x ∈ Algebra.adjoin A {b}) :
    algebraMap A L r * x ∈ (algebraMap A L).range := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Subring.sum_mem _ fun i _ ↦ ?_
  rw [mul_smul_comm, ← Algebra.smul_def]
  obtain ⟨z, hz⟩ := hr i
  exact ⟨p.coeff i * z, by rw [map_mul, hz, Algebra.smul_def, Algebra.smul_def]⟩

include hK in
/-- Main case `a ∈ 𝔪` of `p1_of_isLocalFiltComplete`. -/
theorem p1_of_isLocalFiltComplete_of_mem_maximalIdeal {a : A} (ha : a ∈ maximalIdeal A) {b : L}
    (hb : IsAlmostIntegral A b) (hab : algebraMap A L a * b ∈ (algebraMap A L).range) :
    algebraMap A L a * b ^ 2 ∈ (algebraMap A L).range := by
  have hinj := FaithfulSMul.algebraMap_injective A L
  obtain ⟨c, hc0', hcb⟩ := hb
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc0'
  set B := Algebra.adjoin A {b}
  have hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range :=
    fun x hx ↦ algebraMap_mul_mem_range_of_mem_adjoin hcb hx
  have hbB : b ∈ B := Algebra.subset_adjoin rfl
  set bB : B := ⟨b, hbB⟩
  obtain ⟨τ, hτ⟩ := hab
  have hpa := hK.pow_mem ha
  set φ := hK.transfer hpa hc0 hc with hφ
  set a' := algebraMap A L a
  -- Approximation: the roots `α N`.
  have hZ : ∀ N, ∃ Z : PowerSeries B, Z = -C (bB ^ 2) + X ^ (N + 1) * Z ^ (N + 3) := fun N ↦
    powerSeries_exists_eq_add_X_pow_mul_pow _ (by omega) _
  choose Z hZ using hZ
  have hφZ : ∀ N, φ (Z N) = -b ^ 2 + a' ^ (N + 1) * φ (Z N) ^ (N + 3) := by
    intro N
    conv_lhs => rw [hZ N]
    have h1 : φ X = a' := hK.transfer_X hpa hc0 hc
    have h2 : φ (C bB) = b := hK.transfer_C hpa hc0 hc bB
    simp only [map_add, map_neg, map_mul, map_pow, h1, h2]
  have hα : ∀ N, ∃ α : A, algebraMap A L α = a' * φ (Z N) := by
    intro N
    refine IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_of_pow_sub_mul_sub_eq_zero (m := N + 3) (by omega) a (τ ^ 2) ?_)
    rw [map_pow, hτ]
    linear_combination (-a' ^ 2) * hφZ N
  choose α hα using hα
  set W : ℕ → PowerSeries B := fun N ↦ Z N ^ (N + 3)
  have hW : ∀ N, algebraMap A L (α N) + a' * b ^ 2 = a' ^ (N + 2) * φ (W N) := by
    intro N
    rw [hα, map_pow]
    linear_combination a' * hφZ N
  -- Closure: `α` is Cauchy, by Collapse.
  have hstep : ∀ N, α (N + 1) - α N ∈ K N := by
    intro N
    have hmem := mem_maximalIdeal_pow_of_eq_pow_mul_transfer hK ha hc0 hc (t := α (N + 1) - α N)
      (n := N + 2) (by omega) (G := X * W (N + 1) - W N) (by
        rw [map_sub, map_sub, map_mul, hK.transfer_X]
        linear_combination hW (N + 1) - hW N)
    exact hK.antitone (by omega : N ≤ N + 2) (hK.pow_le _ hmem)
  obtain ⟨αl, hαl⟩ := hK.complete α hstep
  obtain ⟨β, hβ⟩ := hc _ (Subalgebra.pow_mem B hbB 2)
  have hs : ∀ N, a * β + c * αl ∈ K N := by
    intro N
    obtain ⟨w, hw⟩ := hK.algebraMap_mul_transfer_mem_range hpa hc0 hc (W N)
    have : a * β + c * αl = a ^ (N + 2) * w + c * (αl - α N) := by
      apply hinj
      simp only [map_add, map_mul, map_pow, map_sub, hβ, hw]
      linear_combination algebraMap A L c * hW N
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hK.antitone (by omega) (hpa (N + 2))))
      (Ideal.mul_mem_left _ _ (hαl N))
  have h0 := hK.separated _ hs
  refine ⟨-αl, mul_left_cancel₀ (algebraMap_ne_zero_of_faithfulSMul (L := L) hc0) ?_⟩
  have := congrArg (algebraMap A L) h0
  simp only [map_add, map_mul, hβ, map_zero] at this
  rw [map_neg]
  linear_combination -this

include hK in
/-- A complete (along a filtration `K` with `𝔪ⁿ ≤ K n`) integrally closed local
domain satisfies (P_1) of Anderson–Dobbs–Roitman: if `b` is almost integral over `A` and `ab ∈ A`,
then `ab² ∈ A`. -/
theorem p1_of_isLocalFiltComplete {a : A} {b : L} (hb : IsAlmostIntegral A b)
    (hab : algebraMap A L a * b ∈ (algebraMap A L).range) :
    algebraMap A L a * b ^ 2 ∈ (algebraMap A L).range := by
  by_cases ha : a ∈ maximalIdeal A
  · exact p1_of_isLocalFiltComplete_of_mem_maximalIdeal hK ha hb hab
  · have hu : IsUnit a := by
      by_contra h
      exact ha ((IsLocalRing.mem_maximalIdeal _).mpr h)
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨τ, hτ⟩ := hab
    refine ⟨τ ^ 2 * v, ?_⟩
    have hv' : algebraMap A L a * algebraMap A L v = 1 := by rw [← map_mul, hv, map_one]
    rw [map_mul, map_pow, hτ]
    linear_combination (algebraMap A L a * b ^ 2) * hv'

include hK in
/-- Iterated form: if `b` is almost integral and `ab ∈ A`, then `abⁿ ∈ A` for all `n`. -/
theorem pow_mem_of_isLocalFiltComplete {a : A} {b : L} (hb : IsAlmostIntegral A b)
    (hab : algebraMap A L a * b ∈ (algebraMap A L).range) (n : ℕ) :
    algebraMap A L a * b ^ n ∈ (algebraMap A L).range := by
  suffices h : ∀ n, algebraMap A L a * b ^ n ∈ (algebraMap A L).range ∧
      algebraMap A L a * b ^ (n + 1) ∈ (algebraMap A L).range from (h n).1
  intro n
  induction n with
  | zero => exact ⟨⟨a, by simp⟩, by simpa using hab⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨a₁, ha₁⟩ := ih.1
    have h := p1_of_isLocalFiltComplete hK (a := a₁) hb
      (by rw [ha₁, mul_assoc, ← pow_succ]; exact ih.2)
    rwa [ha₁, mul_assoc, ← pow_add] at h

section AdicComplete

/-- An `I`-adically complete (Hausdorff and precomplete) ring is complete along `n ↦ Iⁿ`. -/
theorem isFiltComplete_of_isAdicComplete {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] : IsFiltComplete I (I ^ ·) := by
  have hsm : ∀ n, (I ^ n • ⊤ : Submodule R R) = I ^ n := fun n ↦ by
    rw [smul_eq_mul, Ideal.mul_top]
  refine ⟨fun m n h ↦ Ideal.pow_le_pow_right h, fun n ↦ le_rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := I)) x fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, hsm]
    exact hx n
  · obtain ⟨y, hy⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := I)) (f := x)
      fun {m n} h ↦ by
        rw [SModEq.comm, SModEq.sub_mem, hsm]
        exact sub_mem_of_le_of_antitone (fun _ _ h ↦ Ideal.pow_le_pow_right h) hx h
    refine ⟨y, fun n ↦ ?_⟩
    have := hy n
    rw [SModEq.comm, SModEq.sub_mem, hsm] at this
    exact this

/-- An `𝔪`-adically complete integrally closed local
domain satisfies (P_1) of Anderson–Dobbs–Roitman. -/
theorem p1_of_isAdicComplete [IsAdicComplete (maximalIdeal A) A] {a : A} {b : L}
    (hb : IsAlmostIntegral A b)
    (hab : algebraMap A L a * b ∈ (algebraMap A L).range) :
    algebraMap A L a * b ^ 2 ∈ (algebraMap A L).range :=
  p1_of_isLocalFiltComplete (isFiltComplete_of_isAdicComplete _) hb hab

/-- Iterated form for a complete local ring. -/
theorem pow_mem_of_isAdicComplete [IsAdicComplete (maximalIdeal A) A] {a : A} {b : L}
    (hb : IsAlmostIntegral A b)
    (hab : algebraMap A L a * b ∈ (algebraMap A L).range) (n : ℕ) :
    algebraMap A L a * b ^ n ∈ (algebraMap A L).range :=
  pow_mem_of_isLocalFiltComplete (isFiltComplete_of_isAdicComplete _) hb hab n

end AdicComplete

end DartLean
