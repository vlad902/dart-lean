module

public import DartLean.Slop.Rings.R_190.Nil

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-- A two-sided ideal of `R_190`, viewed as a `ℚ`-submodule (the image of `ℚ` is central, so
`ℚ`-scaling is a special case of left multiplication). -/
noncomputable def twoSidedSubmoduleQ_190 (I : TwoSidedIdeal (R_190 prm)) : Submodule ℚ (R_190 prm) where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' hx hy := I.add_mem hx hy
  smul_mem' c x hx := by
    have hsm : c • x = ιR_190 prm (algebraMap ℚ (RatFunc ℚ) c) * x := by
      rw [Algebra.smul_def]; rfl
    change c • x ∈ I
    rw [hsm]
    exact I.mul_mem_left _ _ hx

@[simp] theorem mem_twoSidedSubmoduleQ_190 (I : TwoSidedIdeal (R_190 prm)) (x : (R_190 prm)) :
    x ∈ twoSidedSubmoduleQ_190 I ↔ x ∈ I := Iff.rfl

/-- Every nonempty core word lies in the two-sided ideal `(a, b)`: it begins with `a` (if
`ε = 1`), or its first block `β_i = b X⁻ⁱ a` begins with `b`, or it is just `b`. -/
theorem core_mem_span_ab_190 (prm : R_190.Param) {ε δ : ℕ} {l : List ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hdeg : 1 ≤ coreDeg_190 ε l δ) :
    core_190 prm ε l δ ∈ TwoSidedIdeal.span ({a_R190 prm, b_R190 prm} : Set (R_190 prm)) := by
  have ha : a_R190 prm ∈ TwoSidedIdeal.span ({a_R190 prm, b_R190 prm} : Set (R_190 prm)) :=
    TwoSidedIdeal.subset_span (Or.inl rfl)
  have hb : b_R190 prm ∈ TwoSidedIdeal.span ({a_R190 prm, b_R190 prm} : Set (R_190 prm)) :=
    TwoSidedIdeal.subset_span (Or.inr rfl)
  interval_cases ε
  · interval_cases δ
    · -- `ε = δ = 0`, so the block list is nonempty and the word starts with `b`
      rcases l with _ | ⟨i, t⟩
      · simp only [coreDeg_190, List.length_nil] at hdeg; omega
      · have hz : core_190 prm 0 (i :: t) 0
            = b_R190 prm * (ιR_190 prm ((RatFunc.X : RatFunc ℚ) ^ (-(i : ℤ))) * a_R190 prm
                * coreProd_190 prm t) := by
          simp only [core_190, coreProd_190_cons, beta_190_eq, pow_zero, mul_one, one_mul,
            mul_assoc]
        rw [hz]
        exact TwoSidedIdeal.mul_mem_right _ _ _ hb
    · -- `ε = 0`, `δ = 1`: the word ends with `b`
      have hz : core_190 prm 0 l 1 = coreProd_190 prm l * b_R190 prm := by
        simp only [core_190, pow_zero, pow_one, one_mul]
      rw [hz]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hb
  · -- `ε = 1`: the word starts with `a`
    have hz : core_190 prm 1 l δ = a_R190 prm * (coreProd_190 prm l * b_R190 prm ^ δ) := by
      simp only [core_190, pow_one, mul_assoc]
    rw [hz]
    exact TwoSidedIdeal.mul_mem_right _ _ _ ha

/-- **`ker augQ_190` is exactly the two-sided ideal `(a, b)`** — DART's `(A, B)/P`. -/
theorem ker_augQ_190_eq_span_ab (prm : R_190.Param) :
    ∀ x : (R_190 prm), augQ_190 prm x = 0 ↔ x ∈ TwoSidedIdeal.span ({a_R190 prm, b_R190 prm} : Set (R_190 prm)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨F, K, hA, hmem⟩ := good_190 x
    rw [hx, map_zero, sub_zero] at hmem
    have hle : W_190 prm F K 1 ≤
        twoSidedSubmoduleQ_190 (TwoSidedIdeal.span ({a_R190 prm, b_R190 prm} : Set (R_190 prm))) := by
      rw [W_190, Submodule.span_le]
      rintro z ⟨e, -, f, -, ε, δ, l, ⟨hε, hδ, -⟩, hdeg, rfl⟩
      simp only [SetLike.mem_coe, mem_twoSidedSubmoduleQ_190]
      exact TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (core_mem_span_ab_190 prm hε hδ hdeg))
    exact hle hmem
  · intro hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy => rcases hy with rfl | rfl <;> simp
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | neg y _ hy => rw [map_neg, hy, neg_zero]
    | left_absorb r y _ hy => rw [map_mul, hy, mul_zero]
    | right_absorb y r _ hy => rw [map_mul, hy, zero_mul]

end DartLean
