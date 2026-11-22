module

public import DartLean.Slop.Dimension.WeakGlobalDimColonLoop
public import DartLean.Slop.Rings.R_210.AtomicClosureLift
public import DartLean.Slop.Divisibility.AtomicClosureNormal

@[expose] public section

/-!
# Roitman's atomic closure `𝒜^∞(R)` has infinite weak global dimension

Let `R` be a domain that is not a field.  Pick a nonzero nonunit `z`.  Then `s₀ = z²` is
reducible, so the first stage `𝒜¹(R) = 𝒜(R; ℛed(R))` contains `U = X_{s₀}` and `V = s₀ / X_{s₀}`
with `U V = z²`.  In `𝒜(R; S)`, `(U) : z = (U, z)` (`Roitman.step_colon_xElt`, a computation in
Roitman's normal form), and every later step `𝒜(D; S)` preserves a colon relation
`(a) : b = (a, b)` coming from `D` (`Roitman.step_colon_base`: `𝒜(D; S)` is "free over `D` on
Laurent monomials").  So `(U) : z = (U, z)` in `𝒜^∞(R)`.  Finally `(U, z, V)` is a proper ideal of
`𝒜^∞(R)` (`Roitman.exists_hom_step_kill`: a hom to `R ⧸ 𝔪` killing `U`, `V`, `z`), and
`ColonLoop.not_flat_span_pair_of_colon` turns `z² = U V` plus properness into non-flatness of
`(U, z)`; the colon loop `R ⧸ (U, z) ≅ (U, z) ⧸ (U)` then gives `weakGlobalDim = ⊤`.

The colon datum is bundled as `ColonLoop.ColonTriple`, which also transfers to `A[X]`
(`ColonLoop.ColonTriple.polynomial`).
-/

namespace DartLean

universe u v

namespace ColonLoop

variable {R : Type u} [CommRing R]

/-- **Non-flatness from a colon relation.**  If `a` is a non-zero-divisor, `(a) : b = (a, b)`,
`b² = a v` and `(a, b, v) ≠ R`, then `(a, b)` is not flat.  The equational criterion applied to
`b · a - a · b = 0` puts `a` in `(a, b)² = a · (a, b, v)`, so `1 ∈ (a, b, v)`. -/
theorem not_flat_span_pair_of_colon {a b v : R} (ha : a ∈ nonZeroDivisors R) (hbv : b * b = a * v)
    (hcol : ∀ r : R, r * b ∈ Ideal.span {a} ↔ r ∈ Ideal.span {a, b})
    (hne : Ideal.span {a, b, v} ≠ ⊤) : ¬ Module.Flat R (Ideal.span {a, b}) := by
  classical
  intro hK
  set K : Ideal R := Ideal.span {a, b}
  have haK : a ∈ K := Ideal.subset_span (Set.mem_insert a {b})
  have hbK : b ∈ K := Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  have hrel : ∑ i : Fin 2, (![b, -a] i) • (![(⟨a, haK⟩ : K), ⟨b, hbK⟩] i) = 0 := by
    ext
    simp [Fin.sum_univ_two, mul_comm]
  obtain ⟨κ, A, y, hx, hf⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have hc : ∀ j, b * A 0 j = a * A 1 j := by
    intro j
    have := hf j
    simp [Fin.sum_univ_two] at this
    linear_combination this
  have hA : ∀ j, A 0 j ∈ K := fun j ↦
    (hcol _).mp (Ideal.mem_span_singleton'.mpr ⟨A 1 j, by rw [mul_comm (A 1 j), ← hc j, mul_comm]⟩)
  set J : Ideal R := Ideal.span {a, b, v}
  have hKK : K * K ≤ Ideal.span {a} * J := by
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have hJa : a ∈ J := Ideal.subset_span (by simp)
    have hJb : b ∈ J := Ideal.subset_span (by simp)
    have hJv : v ∈ J := Ideal.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hw
    rw [SetLike.mem_coe, Ideal.mem_span_singleton_mul]
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
    · exact ⟨_, hJa, rfl⟩
    · exact ⟨_, hJb, rfl⟩
    · exact ⟨_, hJb, mul_comm _ _⟩
    · exact ⟨_, hJv, hbv.symm⟩
  have haKK : a ∈ K * K := by
    have hx0 := congrArg Subtype.val (hx 0)
    simp only [Matrix.cons_val_zero, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at hx0
    rw [hx0]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (hA j) (y j).property
  obtain ⟨t, ht, hat⟩ := Ideal.mem_span_singleton_mul.mp (hKK haKK)
  have ht1 : t = 1 := by
    have h0 : (t - 1) * a = 0 := by linear_combination hat
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 _ h0)
  exact hne ((Ideal.eq_top_iff_one J).mpr (ht1 ▸ ht))

/-- **The colon datum** `(a, b, v)`: `a ≠ 0` in a domain, `b² = a v`, `(a) : b = (a, b)` (stated
as "every solution of `q b = m a` has `q ∈ (a, b)`"), and `(a, b, v) ≠ R`. -/
structure ColonTriple [IsDomain R] (a b v : R) : Prop where
  ne_zero : a ≠ 0
  sq_eq : b * b = a * v
  colon : ∀ q m : R, q * b = m * a → ∃ c d : R, c * a + d * b = q
  ne_top : Ideal.span {a, b, v} ≠ ⊤

theorem ColonTriple.colon_iff [IsDomain R] {a b v : R} (h : ColonTriple a b v) (r : R) :
    r * b ∈ Ideal.span {a} ↔ r ∈ Ideal.span {a, b} := by
  constructor
  · intro hr
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.mp hr
    obtain ⟨c, d, hcd⟩ := h.colon r m hm.symm
    exact Ideal.mem_span_pair.mpr ⟨c, d, hcd⟩
  · intro hr
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hr
    refine Ideal.mem_span_singleton'.mpr ⟨c * b + d * v, ?_⟩
    linear_combination (-d) * h.sq_eq

/-- **A colon triple forces infinite weak global dimension.** -/
theorem ColonTriple.weakGlobalDim_eq_top [IsDomain R] {a b v : R} (h : ColonTriple a b v) :
    weakGlobalDim R = ⊤ :=
  weakGlobalDim_eq_top_of_colon_pair (mem_nonZeroDivisors_of_ne_zero h.ne_zero) h.colon_iff
    (not_flat_span_pair_of_colon (mem_nonZeroDivisors_of_ne_zero h.ne_zero) h.sq_eq h.colon_iff
      h.ne_top)

open Polynomial in
/-- **Colon triples pass to `R[X]`** (coefficientwise; `R[X]` is free over `R`). -/
theorem ColonTriple.polynomial [IsDomain R] {a b v : R} (h : ColonTriple a b v) :
    ColonTriple (C a) (C b) (C v) where
  ne_zero := by simpa using h.ne_zero
  sq_eq := by rw [← map_mul, h.sq_eq, map_mul]
  colon := by
    classical
    intro q m hqm
    have hcoef : ∀ n, ∃ c d : R, c * a + d * b = q.coeff n := fun n ↦
      h.colon _ (m.coeff n) (by simpa using congrArg (fun p ↦ p.coeff n) hqm)
    choose c d hcd using hcoef
    refine ⟨∑ n ∈ q.support, monomial n (c n), ∑ n ∈ q.support, monomial n (d n), ?_⟩
    ext n
    simp only [coeff_add, coeff_mul_C, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hn
    · exact hcd n
    · push Not at hn
      rw [hn]
      ring
  ne_top := by
    intro htop
    apply h.ne_top
    have := congrArg (Ideal.map (constantCoeff (R := R))) htop
    rw [Ideal.map_span, Ideal.map_top] at this
    simpa [Set.image_insert_eq] using this

end ColonLoop

namespace Roitman

open MvPolynomial

section StepColon

variable {R : Type u} [CommRing R] [IsDomain R] {S : Set R}

/-- Roitman's normal form with a freely enlargeable exponent: `f · X^D` is a polynomial whose
coefficient at `k` is divisible by `∏_t t^{(D - k)_t}`, for every `D` above some `d`. -/
theorem exists_nf_of_mem {f : StepFrac R S} (hf : f ∈ stepSubring R S) :
    ∃ d : S →₀ ℕ, ∀ D : S →₀ ℕ, d ≤ D → ∃ g : StepPoly R S,
      f * monGen R S D = algebraMap (StepPoly R S) (StepFrac R S) g ∧
        ∀ k, shiftCoef R S k D ∣ g.coeff k := by
  classical
  obtain ⟨d, g, hfg, hdiv⟩ := isStepNF_of_mem hf
  refine ⟨d, fun D hD ↦ ⟨g * monomial (D - d) 1, ?_, ?_⟩⟩
  · rw [← tsub_add_cancel_of_le hD, add_tsub_cancel_right, monGen_add, mul_comm (monGen R S _),
      ← mul_assoc, hfg, map_mul]
    rfl
  · intro k
    rw [coeff_mul_monomial']
    split_ifs with hle
    · rw [mul_one]
      have hsupp : D.support ⊆ D.support := subset_rfl
      have hdD : d.support ⊆ D.support := Finsupp.support_mono hD
      refine dvd_trans (dvd_of_eq ?_) (hdiv D.support hdD (k - (D - d)))
      rw [nfCoef, shiftCoef]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have h1 := Finsupp.le_def.mp hle t
      have h2 := Finsupp.le_def.mp hD t
      simp only [Finsupp.tsub_apply] at h1 ⊢
      congr 1
      omega
    · exact dvd_zero _

theorem shiftCoef_ne_zero (hS : ∀ s : S, (s : R) ≠ 0) (p q : S →₀ ℕ) : shiftCoef R S p q ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ ↦ pow_ne_zero _ (hS t)

/-- Reassembling an element of `𝒜(R; S)` from a polynomial decomposition of its numerator. -/
theorem exists_combo_of_poly {f α₁ α₂ : Step R S} {D : S →₀ ℕ} {G G₁ G₂ A₁ A₂ : StepPoly R S}
    (hf : (f : StepFrac R S) * monGen R S D = algebraMap _ _ G)
    (h₁ : ∀ k, shiftCoef R S k D ∣ G₁.coeff k) (h₂ : ∀ k, shiftCoef R S k D ∣ G₂.coeff k)
    (hα₁ : (α₁ : StepFrac R S) = algebraMap _ _ A₁) (hα₂ : (α₂ : StepFrac R S) = algebraMap _ _ A₂)
    (hG : G = A₁ * G₁ + A₂ * G₂) : ∃ c d : Step R S, c * α₁ + d * α₂ = f := by
  have hD := monGen_ne_zero R S D
  refine ⟨⟨algebraMap _ _ G₁ / monGen R S D, mem_stepSubring_of_dvd (div_mul_cancel₀ _ hD) h₁⟩,
    ⟨algebraMap _ _ G₂ / monGen R S D, mem_stepSubring_of_dvd (div_mul_cancel₀ _ hD) h₂⟩, ?_⟩
  apply Subtype.ext
  have hf' : (f : StepFrac R S) = algebraMap _ _ G / monGen R S D := eq_div_of_mul_eq hD hf
  simp only [Subring.coe_add, Subring.coe_mul]
  rw [hf', hα₁, hα₂, hG, map_add, map_mul, map_mul]
  ring

/-- **A colon relation of the base survives one step.**  If `(a) : b = (a, b)` in `R`, then
`(a) : b = (a, b)` in `𝒜(R; S)`. -/
theorem step_colon_base (hS : ∀ s : S, (s : R) ≠ 0) {a b : R}
    (hcol : ∀ q m : R, q * b = m * a → ∃ c d : R, c * a + d * b = q)
    {f h : Step R S} (hfh : f * stepHom R S b = h * stepHom R S a) :
    ∃ c d : Step R S, c * stepHom R S a + d * stepHom R S b = f := by
  classical
  obtain ⟨d₁, H₁⟩ := exists_nf_of_mem f.property
  obtain ⟨d₂, H₂⟩ := exists_nf_of_mem h.property
  obtain ⟨G, hG, hGd⟩ := H₁ (d₁ + d₂) le_self_add
  obtain ⟨H, hH, hHd⟩ := H₂ (d₁ + d₂) le_add_self
  set D := d₁ + d₂
  have key : C b * G = C a * H := by
    apply IsFractionRing.injective (StepPoly R S) (StepFrac R S)
    rw [map_mul, map_mul, ← hG, ← hH]
    have := congrArg Subtype.val hfh
    simp only [Subring.coe_mul, stepHom_val] at this
    change baseHom R S b * _ = baseHom R S a * _
    linear_combination (monGen R S D) * this
  have hcoef : ∀ k, ∃ c d : R, G.coeff k = shiftCoef R S k D * (c * a + d * b) := by
    intro k
    obtain ⟨q, hq⟩ := hGd k
    obtain ⟨m, hm⟩ := hHd k
    have hk := congrArg (fun p ↦ p.coeff k) key
    simp only [coeff_C_mul] at hk
    rw [hq, hm] at hk
    have hqm : q * b = m * a := by
      have h0 : shiftCoef R S k D * (q * b - m * a) = 0 := by linear_combination hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (shiftCoef_ne_zero hS _ _))
    obtain ⟨c, d, hcd⟩ := hcol q m hqm
    exact ⟨c, d, by rw [hq, hcd]⟩
  choose c d hcd using hcoef
  refine exists_combo_of_poly (G₁ := ∑ k ∈ G.support, monomial k (shiftCoef R S k D * c k))
    (G₂ := ∑ k ∈ G.support, monomial k (shiftCoef R S k D * d k)) (A₁ := C a) (A₂ := C b)
    hG ?_ ?_ rfl rfl ?_
  · intro j
    rw [coeff_sum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [coeff_monomial]
    split_ifs with hkj
    · subst hkj; exact dvd_mul_right _ _
    · exact dvd_zero _
  · intro j
    rw [coeff_sum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [coeff_monomial]
    split_ifs with hkj
    · subst hkj; exact dvd_mul_right _ _
    · exact dvd_zero _
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [← support_sum_monomial_coeff G]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [C_mul_monomial, C_mul_monomial, ← map_add, hcd k]
    ring_nf

omit [IsDomain R] in
theorem shiftCoef_sub_single_of_lt {s₀ : S} {k D : S →₀ ℕ} (hk : D s₀ < k s₀) :
    shiftCoef R S (k - Finsupp.single s₀ 1) D = shiftCoef R S k D := by
  classical
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  congr 1
  simp only [Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · omega

omit [IsDomain R] in
theorem shiftCoef_sub_single_of_le {s₀ : S} {k D : S →₀ ℕ} (hk1 : 1 ≤ k s₀)
    (hk : k s₀ ≤ D s₀) :
    shiftCoef R S (k - Finsupp.single s₀ 1) D = (s₀ : R) * shiftCoef R S k D := by
  classical
  have hmem : s₀ ∈ D.support := Finsupp.mem_support_iff.mpr (by omega)
  rw [shiftCoef, shiftCoef, ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
    ← mul_assoc, ← pow_succ']
  congr 1
  · congr 1
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hts : t ≠ s₀ := Finset.ne_of_mem_erase ht
    simp [Finsupp.tsub_apply, Ne.symm hts]

/-- **The new colon relation of one step.**  If `z² = s₀ ∈ S`, then in `𝒜(R; S)`,
`(X_{s₀}) : z = (X_{s₀}, z)`. -/
theorem step_colon_xElt (hS : ∀ s : S, (s : R) ≠ 0) (s₀ : S) {z : R} (hz0 : z ≠ 0)
    (hz : z * z = s₀) {f h : Step R S} (hfh : f * stepHom R S z = h * xElt R S s₀) :
    ∃ c d : Step R S, c * xElt R S s₀ + d * stepHom R S z = f := by
  classical
  obtain ⟨d₁, H₁⟩ := exists_nf_of_mem f.property
  obtain ⟨d₂, H₂⟩ := exists_nf_of_mem h.property
  obtain ⟨G, hG, hGd⟩ := H₁ (d₁ + d₂) le_self_add
  obtain ⟨H, hH, hHd⟩ := H₂ (d₁ + d₂) le_add_self
  set D := d₁ + d₂
  set e : S →₀ ℕ := Finsupp.single s₀ 1
  have key : C z * G = X s₀ * H := by
    apply IsFractionRing.injective (StepPoly R S) (StepFrac R S)
    rw [map_mul, map_mul, ← hG, ← hH]
    have := congrArg Subtype.val hfh
    simp only [Subring.coe_mul, stepHom_val] at this
    change baseHom R S z * _ = xGen R S s₀ * _
    rw [show ((xElt R S s₀ : Step R S) : StepFrac R S) = xGen R S s₀ from rfl] at this
    linear_combination (monGen R S D) * this
  have hkey : ∀ k, z * G.coeff k = if s₀ ∈ k.support then H.coeff (k - e) else 0 := by
    intro k
    have := congrArg (fun p ↦ p.coeff k) key
    simp only [coeff_C_mul, coeff_X_mul'] at this
    exact this
  -- the low part of `G` is divisible by `z`
  have hlow : ∀ k, ∃ m : R, k s₀ ≤ D s₀ → shiftCoef R S k D ∣ m ∧ G.coeff k = z * m := by
    intro k
    by_cases hk : k s₀ ≤ D s₀
    · obtain ⟨q, hq⟩ := hGd k
      by_cases hk0 : k s₀ = 0
      · refine ⟨0, fun _ ↦ ⟨dvd_zero _, ?_⟩⟩
        have := hkey k
        simp only [Finsupp.mem_support_iff, ne_eq, hk0, not_true_eq_false, ↓reduceIte] at this
        rw [mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hz0
      · obtain ⟨x, hx⟩ := hHd (k - e)
        have := hkey k
        simp only [Finsupp.mem_support_iff, ne_eq, hk0, not_false_eq_true, ↓reduceIte] at this
        rw [hx,
          shiftCoef_sub_single_of_le (by omega) hk, hq, ← hz] at this
        have hqx : q = z * x := by
          have h0 : (z * shiftCoef R S k D) * (q - z * x) = 0 := by linear_combination this
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
            (mul_ne_zero hz0 (shiftCoef_ne_zero hS _ _)))
        refine ⟨shiftCoef R S k D * x, fun _ ↦ ⟨dvd_mul_right _ _, ?_⟩⟩
        rw [hq, hqx]
        ring
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose M hM using hlow
  refine exists_combo_of_poly
    (G₁ := ∑ k ∈ G.support.filter (fun k ↦ D s₀ < k s₀), monomial (k - e) (G.coeff k))
    (G₂ := ∑ k ∈ G.support.filter (fun k ↦ ¬ D s₀ < k s₀), monomial k (M k))
    (A₁ := X s₀) (A₂ := C z) hG ?_ ?_ rfl rfl ?_
  · intro j
    rw [coeff_sum]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [coeff_monomial]
    split_ifs with hkj
    · subst hkj
      rw [shiftCoef_sub_single_of_lt (Finset.mem_filter.mp hk).2]
      exact hGd k
    · exact dvd_zero _
  · intro j
    rw [coeff_sum]
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [coeff_monomial]
    split_ifs with hkj
    · subst hkj
      exact (hM k (not_lt.mp (Finset.mem_filter.mp hk).2)).1
    · exact dvd_zero _
  · rw [Finset.mul_sum, Finset.mul_sum]
    conv_lhs => rw [← support_sum_monomial_coeff G,
      ← Finset.sum_filter_add_sum_filter_not G.support (fun k ↦ D s₀ < k s₀)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt := (Finset.mem_filter.mp hk).2
      have hle : e ≤ k := Finsupp.single_le_iff.mpr (by omega)
      rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [C_mul_monomial, ← (hM k (not_lt.mp (Finset.mem_filter.mp hk).2)).2]

/-- **A hom `𝒜(R; S) → k` killing `X_{s₀}`, `s₀ / X_{s₀}` and `z`**, extending `χ₀ : R → k` with
`χ₀ z = 0` and `s₀ = z²`.  Send `X_{s₀} ↦ T`, the other `X_s ↦ 1`, into `k[T, T⁻¹]`; the image is
inside `k[T]` (as `s₀ / T ↦ χ₀(z)² / T = 0`), and evaluate at `T = 0`. -/
theorem exists_hom_step_kill {k : Type v} [CommRing k] (s₀ : S) {z : R} (hz : z * z = s₀)
    (χ₀ : R →+* k) (hχ : χ₀ z = 0) :
    ∃ ψ : Step R S →+* k, ψ (xElt R S s₀) = 0 ∧ ψ (divElt R S s₀) = 0 ∧
      ψ (stepHom R S z) = 0 := by
  classical
  let L := LaurentPolynomial k
  let φ : R →+* L := (Polynomial.toLaurent (R := k)).comp (Polynomial.C.comp χ₀)
  let w : S → Lˣ := fun s ↦ if s = s₀ then (LaurentPolynomial.isUnit_T 1).unit else 1
  let θ : Step R S →+* L := stepLift φ w
  have hφ : ∀ r, φ r ∈ (Polynomial.toLaurentAlg (R := k)).range := fun r ↦ ⟨Polynomial.C (χ₀ r), rfl⟩
  have hw : ∀ s, ((w s : Lˣ) : L) ∈ (Polynomial.toLaurentAlg (R := k)).range := by
    intro s
    by_cases hs : s = s₀
    · exact ⟨Polynomial.X, by simp [w, hs, Polynomial.toLaurent_X]⟩
    · exact ⟨1, by simp [w, hs]⟩
  have hdiv : ∀ s, θ (divElt R S s) ∈ (Polynomial.toLaurentAlg (R := k)).range := by
    intro s
    rw [stepLift_divElt]
    by_cases hs : s = s₀
    · subst hs
      rw [← hz, map_mul, show φ z = 0 by simp [φ, hχ], zero_mul, zero_mul]
      exact zero_mem _
    · simp only [w, hs, ↓reduceIte, inv_one, Units.val_one, mul_one]
      exact hφ _
  have hrange : ∀ x : Step R S, θ x ∈ (Polynomial.toLaurentAlg (R := k)).range := by
    rintro ⟨y, hy⟩
    induction hy using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨r, rfl⟩ | (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact (stepLift_stepHom φ w r).symm ▸ hφ r
      · exact (stepLift_xElt φ w s).symm ▸ hw s
      · exact hdiv s
    | one => exact (map_one θ).symm ▸ one_mem _
    | zero => exact (map_zero θ).symm ▸ zero_mem _
    | neg x hx ih =>
      have : (⟨-x, neg_mem hx⟩ : Step R S) = -⟨x, hx⟩ := rfl
      rw [this, map_neg]
      exact neg_mem ih
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, add_mem hx hy⟩ : Step R S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, mul_mem hx hy⟩ : Step R S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul]
      exact mul_mem ihx ihy
  let e := AlgEquiv.ofInjective (Polynomial.toLaurentAlg (R := k)) (by
    simpa using Polynomial.toLaurent_injective (R := k))
  let ψ₀ : Step R S →+* Polynomial k :=
    (e.symm : _ →+* Polynomial k).comp (θ.codRestrict _ hrange)
  have hψ₀ : ∀ x p, θ x = Polynomial.toLaurent p → ψ₀ x = p := by
    intro x p hxp
    change e.symm _ = p
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext hxp
  refine ⟨(Polynomial.constantCoeff).comp ψ₀, ?_, ?_, ?_⟩
  · rw [RingHom.comp_apply, hψ₀ _ Polynomial.X (by simp [θ, w, Polynomial.toLaurent_X])]
    simp
  · rw [RingHom.comp_apply, hψ₀ _ 0 ?_]
    · simp
    · rw [map_zero, stepLift_divElt, ← hz, map_mul, show φ z = 0 by simp [φ, hχ], zero_mul,
        zero_mul]
  · rw [RingHom.comp_apply, hψ₀ _ 0 ?_]
    · simp
    · simp [θ, φ, hχ]

end StepColon

section Closure

variable (R : Type u) [CommRing R] [IsDomain R]

/-- **`𝒜^∞(R)` carries a colon triple** whenever `R` has a nonzero nonunit `z`: with
`s₀ = z²`, `(X_{s₀}, z, s₀ / X_{s₀})` from the first stage. -/
theorem exists_colonTriple_atomicClosure {z : R} (hz0 : z ≠ 0) (hzu : ¬ IsUnit z) :
    ∃ a b v : AtomicClosure R, ColonLoop.ColonTriple a b v := by
  classical
  have hS : ∀ n, ∀ s : Red (Stage R n), (s : Stage R n) ≠ 0 := fun n s ↦ ne_zero_of_mem_red s.property
  let z₀ : Stage R 0 := z
  have hs₀ : z₀ * z₀ ∈ Red (Stage R 0) :=
    ⟨mul_ne_zero hz0 hz0, z₀, z₀, hzu, hzu, rfl⟩
  let s₀ : Red (Stage R 0) := ⟨z₀ * z₀, hs₀⟩
  let U : Stage R 1 := xElt (Stage R 0) (Red (Stage R 0)) s₀
  let V : Stage R 1 := divElt (Stage R 0) (Red (Stage R 0)) s₀
  let Z : Stage R 1 := stageHom R 0 z₀
  -- the colon relation at every stage `n ≥ 1`
  have hstage : ∀ n (hn : 1 ≤ n), ∀ q m : Stage R n,
      q * stageMap R 1 n hn Z = m * stageMap R 1 n hn U →
      ∃ c d : Stage R n, c * stageMap R 1 n hn U + d * stageMap R 1 n hn Z = q := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro q m hqm
      simp only [stageMap_self, RingHom.id_apply] at hqm ⊢
      exact step_colon_xElt (hS 0) s₀ hz0 rfl hqm
    | succ n hn ih =>
      intro q m hqm
      rw [stageMap_succ R 1 n hn (by omega), RingHom.comp_apply, RingHom.comp_apply,
        stageHom_eq] at hqm ⊢
      exact step_colon_base (hS n) ih hqm
  let a : AtomicClosure R := ofStage R 1 U
  let b : AtomicClosure R := ofStage R 1 Z
  let w : AtomicClosure R := ofStage R 1 V
  obtain ⟨m, hm, hzm⟩ := Ideal.exists_le_maximal (Ideal.span {z}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let χ₀ : R →+* R ⧸ m := Ideal.Quotient.mk m
  have hχ₀ : χ₀ z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hzm (Ideal.mem_span_singleton_self z))
  obtain ⟨ψ', hψU, hψV, hψZ⟩ := exists_hom_step_kill (S := Red (Stage R 0)) s₀ (z := z₀) rfl
    χ₀ hχ₀
  let ψ : Stage R 1 →+* R ⧸ m := ψ'
  refine ⟨a, b, w, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Ne, ← map_zero (ofStage R 1)]
    exact (ofStage_injective R 1).ne (xElt_ne_zero _ _ s₀)
  · simp only [b, a, w, ← map_mul]
    congr 1
    exact (stageHom_eq_xElt_mul_divElt R 0 s₀).symm.trans (by rw [map_mul]) |>.symm
  · intro q m' hqm
    obtain ⟨n, q₀, m₀, rfl, rfl⟩ := exists_of₂ R q m'
    have hn : 1 ≤ max n 1 := le_max_right _ _
    set N := max n 1
    set q₁ := stageMap R n N (le_max_left _ _) q₀
    set m₁ := stageMap R n N (le_max_left _ _) m₀
    have hq₁ : ofStage R N q₁ = ofStage R n q₀ := ofStage_stageMap ..
    have hm₁ : ofStage R N m₁ = ofStage R n m₀ := ofStage_stageMap ..
    have ha : ofStage R N (stageMap R 1 N hn U) = a := ofStage_stageMap ..
    have hb : ofStage R N (stageMap R 1 N hn Z) = b := ofStage_stageMap ..
    rw [← hq₁, ← hm₁, ← ha, ← hb, ← map_mul, ← map_mul] at hqm
    obtain ⟨c, d, hcd⟩ := hstage N hn q₁ m₁ (ofStage_injective R N hqm)
    refine ⟨ofStage R N c, ofStage R N d, ?_⟩
    rw [← ha, ← hb, ← hq₁, ← hcd]
    simp only [map_add, map_mul]
  · intro htop
    let χ : AtomicClosure R →+* R ⧸ m := closureLift R 1 ψ
    have hle : Ideal.span {a, b, w} ≤ RingHom.ker χ := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
      · change closureLift R 1 ψ (ofStage R 1 U) = 0
        rw [closureLift_ofStage]; exact hψU
      · change closureLift R 1 ψ (ofStage R 1 Z) = 0
        rw [closureLift_ofStage]; exact hψZ
      · change closureLift R 1 ψ (ofStage R 1 V) = 0
        rw [closureLift_ofStage]; exact hψV
    rw [htop, top_le_iff] at hle
    exact RingHom.ker_ne_top χ hle

/-- **Roitman's atomic closure of a domain that is not a field has infinite weak global
dimension.** -/
theorem weakGlobalDim_atomicClosure_eq_top {z : R} (hz0 : z ≠ 0) (hzu : ¬ IsUnit z) :
    weakGlobalDim (AtomicClosure R) = ⊤ := by
  obtain ⟨a, b, v, h⟩ := exists_colonTriple_atomicClosure R hz0 hzu
  exact h.weakGlobalDim_eq_top

/-- `𝒜^∞(R)[X]` likewise has infinite weak global dimension. -/
theorem weakGlobalDim_polynomial_atomicClosure_eq_top {z : R} (hz0 : z ≠ 0) (hzu : ¬ IsUnit z) :
    weakGlobalDim (Polynomial (AtomicClosure R)) = ⊤ := by
  obtain ⟨a, b, v, h⟩ := exists_colonTriple_atomicClosure R hz0 hzu
  exact h.polynomial.weakGlobalDim_eq_top

end Closure

end Roitman

end DartLean
