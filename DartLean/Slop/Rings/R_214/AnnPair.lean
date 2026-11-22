module

public import DartLean.Slop.Rings.R_214.Basis
public import DartLean.Slop.Rings.R_214.AnnPairTransfer

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # An Osofsky annihilator pair in `RING_000214`

In `S = K[X₁, X₂, …]/(Xₙ(Xₙ₋₁ − Xₙ))` the elements `a = x₂` and `b = x₁ − x₂` satisfy
`ann a = (b)` and `ann b = (a)`; both lie in `𝔪 = (x₁, x₂, …)`.

* `ann x₂ ⊆ (x₁ − x₂)`: the shift `σ : S → S`, `x₁, x₂ ↦ x₁`, `xₙ ↦ xₙ₋₁` (`n ≥ 3`) kills
  `x₁ − x₂` and has the section `τ : S → S/(x₁ − x₂)`, `xₙ ↦ xₙ₊₁` (`n ≥ 2`), so
  `ker σ = (x₁ − x₂)`; and `f x₂ = 0 ⟹ σ(f) x₁ = 0 ⟹ σ(f) = 0` since `x₁` is a nonzerodivisor.
* `ann (x₁ − x₂) ⊆ (x₂)`: in the Heinzer–Lantz basis `x₁ᵉ x_F`, the ideal `(x₂)` is spanned by
  the basis elements with `2 ∈ F`, and multiplication by `x₁` only raises `e`; so
  `f x₁ = f x₂ ∈ (x₂)` forces `f ∈ (x₂)`.

The pair passes to the localization `R_214` (elements outside `𝔪` are nonzerodivisors) and to
`R_215 = R_214[X]`, giving infinite weak global dimension for both. -/

namespace R_214

variable (prm : R_214.Param.{u})

/-! ### The shift `σ` -/

/-- `n ↦ n - 1`, with `1 ↦ 1`. -/
def sd (n : ℕ+) : ℕ+ := Nat.toPNat' ((n : ℕ) - 1)

/-- `n ↦ n + 1` for `n ≥ 2`, with `1 ↦ 1`. -/
def su (n : ℕ+) : ℕ+ := if n = 1 then 1 else n + 1

theorem sd_one : sd 1 = 1 := rfl

theorem sd_succ (n : ℕ+) : sd (n + 1) = n := by
  apply PNat.eq
  have := n.pos
  simp [sd, Nat.toPNat', PNat.add_coe]
  omega

theorem su_one : su 1 = 1 := rfl

theorem su_of_ne {n : ℕ+} (h : n ≠ 1) : su n = n + 1 := by simp [su, h]

theorem succ_ne_one (n : ℕ+) : n + 1 ≠ 1 := by
  intro h
  have := congrArg PNat.val h
  simp at this

/-- The shift `σ : S → S`. -/
noncomputable def σ : R_214Base prm →+* R_214Base prm :=
  Ideal.Quotient.lift (I_214 prm) ((π_214 prm).comp (rename sd).toRingHom) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      map_mul, map_sub, rename_X, sd_succ]
    by_cases hn : n = 1
    · subst hn
      rw [sd_one, sub_self, mul_zero]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, n = m + 1 := by
        refine ⟨Nat.toPNat' ((n : ℕ) - 1), PNat.eq ?_⟩
        have := n.pos
        have hn' : (n : ℕ) ≠ 1 := fun h => hn (PNat.eq h)
        simp [Nat.toPNat', PNat.add_coe]
        omega
      rw [sd_succ, ← map_sub, ← map_mul]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨m, rfl⟩))

theorem σ_x (n : ℕ+) : σ prm (x_214 prm n) = x_214 prm (sd n) := by
  change π_214 prm (rename sd (X n)) = _
  rw [rename_X]
  rfl

/-- The ideal `(x₁ − x₂)`. -/
noncomputable def J (prm : R_214.Param.{u}) : Ideal (R_214Base prm) :=
  Ideal.span {x_214 prm 1 - x_214 prm 2}

/-- The section `τ : S → S/(x₁ − x₂)`. -/
noncomputable def τ : R_214Base prm →+* R_214Base prm ⧸ J prm :=
  Ideal.Quotient.lift (I_214 prm)
    ((Ideal.Quotient.mk (J prm)).comp ((π_214 prm).comp (rename su).toRingHom)) (by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      map_mul, map_sub, rename_X, su_of_ne (succ_ne_one n)]
    rw [← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hrel : ∀ m : ℕ+, x_214 prm (m + 1) * (x_214 prm m - x_214 prm (m + 1)) = 0 := by
      intro m
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨m, rfl⟩)
    by_cases hn : n = 1
    · subst hn
      rw [su_one]
      have h2 : (1 : ℕ+) + 1 = 2 := rfl
      have hJ : x_214 prm 1 - x_214 prm 2 ∈ J prm := Ideal.mem_span_singleton_self _
      have e : π_214 prm (X (1 + 1 + 1)) * (π_214 prm (X 1) - π_214 prm (X (1 + 1 + 1)))
          = x_214 prm (2 + 1) * (x_214 prm 1 - x_214 prm 2)
            + x_214 prm (2 + 1) * (x_214 prm 2 - x_214 prm (2 + 1)) := by
        rw [show (1 : ℕ+) + 1 + 1 = 2 + 1 from rfl]
        simp only [x_214]; ring
      rw [e, hrel 2, add_zero]
      exact Ideal.mul_mem_left _ _ hJ
    · rw [su_of_ne hn]
      have e : π_214 prm (X (n + 1 + 1)) * (π_214 prm (X (n + 1)) - π_214 prm (X (n + 1 + 1)))
          = x_214 prm (n + 1 + 1) * (x_214 prm (n + 1) - x_214 prm (n + 1 + 1)) := rfl
      rw [e, hrel (n + 1)]
      exact zero_mem _)

theorem τ_x (n : ℕ+) : τ prm (x_214 prm n) = Ideal.Quotient.mk (J prm) (x_214 prm (su n)) := by
  change Ideal.Quotient.mk (J prm) (π_214 prm (rename su (X n))) = _
  rw [rename_X]
  rfl

theorem τ_σ : (τ prm).comp (σ prm) = Ideal.Quotient.mk (J prm) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change Ideal.Quotient.mk (J prm) (π_214 prm (rename su (rename sd (C c)))) = _
    rw [rename_C, rename_C]
    rfl
  · intro n
    change τ prm (σ prm (x_214 prm n)) = Ideal.Quotient.mk (J prm) (x_214 prm n)
    rw [σ_x, τ_x]
    by_cases h1 : n = 1
    · subst h1; rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ+, n = m + 1 := by
        refine ⟨Nat.toPNat' ((n : ℕ) - 1), PNat.eq ?_⟩
        have := n.pos
        have hn' : (n : ℕ) ≠ 1 := fun h => h1 (PNat.eq h)
        simp [Nat.toPNat', PNat.add_coe]
        omega
      rw [sd_succ]
      by_cases hm : m = 1
      · subst hm
        rw [su_one, Ideal.Quotient.eq]
        have : x_214 prm 1 - x_214 prm (1 + 1) = x_214 prm 1 - x_214 prm 2 := rfl
        rw [this]
        exact Ideal.mem_span_singleton_self _
      · rw [su_of_ne hm]

/-- **`ann x₂ ⊆ (x₁ − x₂)` in `S`.** -/
theorem mem_J_of_mul_x_two {f : R_214Base prm} (h : f * x_214 prm 2 = 0) : f ∈ J prm := by
  have h1 : σ prm f * x_214 prm 1 = 0 := by
    have := congrArg (σ prm) h
    rwa [map_mul, σ_x, map_zero, show sd 2 = 1 from rfl] at this
  have h2 := mul_x_one_eq_zero prm h1
  have h3 := congrArg (τ prm) h2
  rw [map_zero, ← RingHom.comp_apply, τ_σ, Ideal.Quotient.eq_zero_iff_mem] at h3
  exact h3

/-! ### `ann (x₁ − x₂) ⊆ (x₂)` via the basis -/

theorem one_mem_ins_one (b : Bx) : 1 ∈ (ins 1 b).2 := by
  by_cases h : 0 + 1 ∈ b.2
  · rw [ins_succ_of_mem h, ins_zero]; exact h
  · rw [ins_succ_of_notMem h]; exact Finset.mem_insert_self _ _

theorem mem_span_x_two_of_support (F : R_214Poly prm)
    (h : ∀ b ∈ (Φ prm F).support, 1 ∈ b.2) : π_214 prm F ∈ Ideal.span {x_214 prm 2} := by
  rw [π_eq_Ψ_Φ, Ψ, Finsupp.sum]
  refine Ideal.sum_mem _ fun b hb => Ideal.mul_mem_left _ _ ?_
  rw [mono, ← Finset.mul_prod_erase _ _ (h b hb), mul_left_comm]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem support_of_mem_span_x_two (F : R_214Poly prm)
    (h : π_214 prm F ∈ Ideal.span {x_214 prm 2}) : ∀ b ∈ (Φ prm F).support, 1 ∈ b.2 := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨G, rfl⟩ := π_214_surjective prm g
  have hΦ : Φ prm F = Φ prm (X 2 * G) := by
    rw [← sub_eq_zero, ← map_sub, ← π_eq_zero_iff, map_sub, map_mul, ← hg, sub_eq_zero,
      mul_comm]
    rfl
  rw [hΦ, Φ_X_mul, T_apply]
  intro b hb
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  exact one_mem_ins_one c

/-- **`ann (x₁ − x₂) ⊆ (x₂)` in `S`.** -/
theorem mem_span_x_two_of_mul {f : R_214Base prm} (h : f * (x_214 prm 1 - x_214 prm 2) = 0) :
    f ∈ Ideal.span {x_214 prm 2} := by
  obtain ⟨F, rfl⟩ := π_214_surjective prm f
  have h1 : π_214 prm (X 1 * F) ∈ Ideal.span {x_214 prm 2} := by
    rw [map_mul, mul_comm]
    have : π_214 prm F * π_214 prm (X 1) = π_214 prm F * x_214 prm 2 := by
      change π_214 prm F * x_214 prm 1 = _
      linear_combination h
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hs := support_of_mem_span_x_two prm _ h1
  rw [Φ_X_mul, T_apply, show (1 : ℕ+).natPred = 0 from rfl] at hs
  refine mem_span_x_two_of_support prm F fun b hb => ?_
  have hmem : ins 0 b ∈ (Finsupp.mapDomain (ins 0) (Φ prm F)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective ins_zero_injective]
    exact Finsupp.mem_support_iff.mp hb
  have := hs _ hmem
  rwa [ins_zero] at this

theorem x_two_mul_rel : x_214 prm 2 * (x_214 prm 1 - x_214 prm 2) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨1, rfl⟩)

/-! ### The pair in `R_214` -/

open BadRelation

theorem ann_a :
    ann (algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 2)) =
      Ideal.span {algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1 - x_214 prm 2)} :=
  R_214.ann_algebraMap_of_isLocalization (m_214 prm).primeCompl
    (primeCompl_le_nonZeroDivisors prm) (fun _ hf => mem_J_of_mul_x_two prm hf)
    (x_two_mul_rel prm)

theorem ann_b :
    ann (algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1 - x_214 prm 2)) =
      Ideal.span {algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 2)} :=
  R_214.ann_algebraMap_of_isLocalization (m_214 prm).primeCompl
    (primeCompl_le_nonZeroDivisors prm) (fun f hf => mem_span_x_two_of_mul prm hf)
    (by rw [mul_comm]; exact x_two_mul_rel prm)

theorem span_sup_ne_top :
    Ideal.span {algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 2)} ⊔
      Ideal.span {algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1 - x_214 prm 2)} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (R_214 prm)).ne_top ?_
  have hmem : ∀ z ∈ m_214 prm, algebraMap (R_214Base prm) (R_214 prm) z ∈
      IsLocalRing.maximalIdeal (R_214 prm) := fun z hz =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (R_214 prm) (m_214 prm) _).mpr hz
  have hx : ∀ n, x_214 prm n ∈ m_214 prm := fun n => Ideal.subset_span ⟨n, rfl⟩
  rw [sup_le_iff, Ideal.span_le, Ideal.span_le, Set.singleton_subset_iff,
    Set.singleton_subset_iff]
  exact ⟨hmem _ (hx 2), hmem _ (sub_mem (hx 1) (hx 2))⟩

end R_214

end DartLean
