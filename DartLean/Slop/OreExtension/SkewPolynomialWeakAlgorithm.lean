module

public import DartLean.Slop.OreExtension.SkewPolynomialDegree
public import DartLean.Slop.FreeAlgebra.WeakAlgorithm
public import DartLean.Slop.RingProperties.P_93.Def

@[expose] public section

namespace DartLean

open Finset Multiplicative _root_.SkewPolynomial

/-! # `D[x; σ]` has the right weak algorithm, hence is a right fir

For a division ring `D` and an endomorphism `σ`, the degree filtration of `D[x; σ]`
(`x a = σ(a) x`) satisfies Cohn's **right** weak algorithm: if `deg (∑ uᵢ cᵢ) < max (deg uᵢ +
deg cᵢ)`, the top coefficients give `∑_{i ∈ S} lc(uᵢ) σ^{deg uᵢ}(lc cᵢ) = 0`; taking `i₀ ∈ S` of
largest degree `d₀` (last in the listing among ties) and right-multiplying by
`σ^{d₀}(lc c_{i₀})⁻¹`,
`lc(u_{i₀}) = -∑_{i ≠ i₀} lc(uᵢ) σ^{dᵢ}(lc cᵢ · σ^{d₀-dᵢ}(lc c_{i₀})⁻¹)`, so `u_{i₀}` minus
`∑ uᵢ · (lc cᵢ σ^{d₀-dᵢ}(lc c_{i₀})⁻¹) x^{d₀-dᵢ}` has degree `< d₀`. (Here `σ^{d₀}(D) ⊆ σ^{dᵢ}(D)`
is what makes the right `D`-coefficients available.)

In this repository's left-handed conventions this is `(degFilt D).op.HasWeakAlgorithm` on
`D[x; σ]ᵐᵒᵖ`, and Cohn's Theorem 2.4.6 (`Filtration.free_of_hasWeakAlgorithm`) together with
`Filtration.invariantBasisNumber_of_hasWeakAlgorithm` give `P_93.right` (right fir).
-/

universe u

namespace SkewPolynomial

variable {D : Type u} [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D]

/-- The degree of a skew polynomial, with `deg 0 = ⊥`. -/
noncomputable def degB (x : SkewPolynomial D) : WithBot ℕ := by
  classical exact if x = 0 then ⊥ else (natDegree x : WithBot ℕ)

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem degB_zero : degB (0 : SkewPolynomial D) = ⊥ := by simp [degB]

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem degB_of_ne {x : SkewPolynomial D} (hx : x ≠ 0) : degB x = (natDegree x : WithBot ℕ) := by
  simp [degB, hx]

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem degB_le_coe_iff {x : SkewPolynomial D} {n : ℕ} :
    degB x ≤ (n : WithBot ℕ) ↔ ∀ m, n < m → coeff x m = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [degB_zero]
  · rw [degB_of_ne hx, Nat.cast_le, natDegree_le_iff]

omit [MulSemiringAction (Multiplicative ℕ) D] in
theorem degB_lt_coe_iff {x : SkewPolynomial D} {n : ℕ} :
    degB x < (n : WithBot ℕ) ↔ ∀ m, n ≤ m → coeff x m = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [degB_zero]
  · rw [degB_of_ne hx, Nat.cast_lt]
    constructor
    · intro h m hm; exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro h
      by_contra hc
      exact leadingCoeff_ne_zero hx (h _ (by omega))

/-- The degree filtration of `D[x; σ]`. -/
noncomputable def degFilt (D : Type u) [DivisionRing D] [MulSemiringAction (Multiplicative ℕ) D] :
    Filtration (SkewPolynomial D) where
  deg := degB
  deg_eq_bot x := by
    by_cases hx : x = 0
    · simp [hx, degB_zero]
    · simp [degB_of_ne hx, hx]
  deg_one := by
    rw [degB_of_ne one_ne_zero, natDegree_one]; rfl
  deg_sub_le x y := by
    by_cases hx : x = 0
    · subst hx
      rw [zero_sub]
      by_cases hy : y = 0
      · subst hy; simp [degB_zero]
      rw [degB_of_ne (neg_ne_zero.mpr hy), natDegree_neg, degB_of_ne hy]
      exact le_max_right _ _
    by_cases hy : y = 0
    · subst hy; simp [degB_zero]
    rw [degB_of_ne hx, degB_of_ne hy]
    refine (degB_le_coe_iff (n := max (natDegree x) (natDegree y)).mpr ?_).trans ?_
    swap
    · rcases le_total (natDegree x) (natDegree y) with h | h
      · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
      · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]
    intro m hm
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (p := y) (by omega), sub_zero]
  deg_mul_le x y := by
    by_cases hx : x = 0
    · subst hx; simp [degB_zero]
    by_cases hy : y = 0
    · subst hy; simp [degB_zero]
    rw [degB_of_ne hx, degB_of_ne hy, ← Nat.cast_add, degB_le_coe_iff]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le x y) hm)

@[simp] theorem degFilt_deg (x : SkewPolynomial D) : (degFilt D).deg x = degB x := rfl

/-- Coefficient of `f * monomial e γ` in degree `natDegree f + e`. -/
theorem coeff_mul_monomial_top (f : SkewPolynomial D) (e : ℕ) (γ : D) :
    coeff (f * monomial e γ) (natDegree f + e)
      = leadingCoeff f * (⇑(φ : D →+* D))^[natDegree f] γ := by
  classical
  rw [DartLean.SkewPolynomial.coeff_mul, Finset.sum_eq_single (natDegree f, e)]
  · rw [coeff_monomial, ite_eq_left rfl]; rfl
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    rcases lt_or_gt_of_ne (show i ≠ natDegree f from fun h => hne (by
      simp only [Prod.mk.injEq]; omega)) with hi | hi
    · rw [coeff_monomial, ite_eq_right (by omega), iterate_map_zero, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (p := f) (n := i) hi, zero_mul]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (natDegree f, e))).mpr rfl) hmem

theorem natDegree_mul_monomial_le (f : SkewPolynomial D) (e : ℕ) (γ : D) :
    natDegree (f * monomial e γ) ≤ natDegree f + e :=
  (natDegree_mul_le _ _).trans (by have := natDegree_monomial_le (R := D) e γ; omega)

/-- **The degree filtration of `D[x; σ]` has the right weak algorithm** (mirrored: the opposite
filtration on `D[x; σ]ᵐᵒᵖ` has the left weak algorithm). -/
theorem hasWeakAlgorithm_op : (degFilt D).op.HasWeakAlgorithm := by
  classical
  intro ι _ u hdep w hwinj hwref
  rcases hdep with ⟨i0, hi0⟩ | ⟨c, hlt⟩
  · exact ⟨i0, Or.inl hi0⟩
  set U : ι → SkewPolynomial D := fun i => (u i).unop with hU
  set Cc : ι → SkewPolynomial D := fun i => (c i).unop with hCc
  have hwref' : ∀ i j, degB (U i) < degB (U j) → w i < w j := hwref
  set d : WithBot ℕ := Finset.univ.sup fun i => degB (Cc i) + degB (U i) with hd
  have hlt' : degB (∑ i, U i * Cc i) < d := by
    have : (degFilt D).op.deg (∑ i, c i * u i) = degB (∑ i, U i * Cc i) := by
      rw [Filtration.op_deg, degFilt_deg, Finset.unop_sum]
      simp only [MulOpposite.unop_mul, hU, hCc]
    rw [← this]; exact hlt
  have hdbot : (⊥ : WithBot ℕ) < d := lt_of_le_of_lt bot_le hlt'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, d = (N : WithBot ℕ) := by
    obtain ⟨N, hN⟩ := WithBot.ne_bot_iff_exists.mp hdbot.ne'
    exact ⟨N, hN.symm⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset ι) with he | h
    · rw [hd, he, Finset.sup_empty] at hdbot
      exact absurd hdbot (lt_irrefl _)
    · exact h
  set S : Finset ι := {i ∈ Finset.univ | degB (Cc i) + degB (U i) = d} with hSdef
  have hSmem : ∀ i ∈ S, degB (Cc i) + degB (U i) = d := by
    intro i hi; simpa [hSdef] using hi
  have hSle : ∀ i, degB (Cc i) + degB (U i) ≤ d := fun i =>
    Finset.le_sup (f := fun i => degB (Cc i) + degB (U i)) (Finset.mem_univ i)
  have hSne : S.Nonempty := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne fun i => degB (Cc i) + degB (U i)
    exact ⟨i, by simp [hSdef, hd, ← hi]⟩
  -- members of `S`: nonzero, with `natDegree (U i) + natDegree (Cc i) = N`
  have hSnz : ∀ i ∈ S, U i ≠ 0 ∧ Cc i ≠ 0 ∧ natDegree (U i) + natDegree (Cc i) = N := by
    intro i hi
    have h := hSmem i hi
    rw [hN] at h
    have hUi : U i ≠ 0 := fun h0 => by rw [h0, degB_zero, WithBot.add_bot] at h; simp at h
    have hCi : Cc i ≠ 0 := fun h0 => by rw [h0, degB_zero, WithBot.bot_add] at h; simp at h
    refine ⟨hUi, hCi, ?_⟩
    rw [degB_of_ne hUi, degB_of_ne hCi] at h
    have h' : natDegree (Cc i) + natDegree (U i) = N := by exact_mod_cast h
    omega
  -- the top coefficient relation
  have htop : ∑ i ∈ S, leadingCoeff (U i) *
      (⇑(φ : D →+* D))^[natDegree (U i)] (leadingCoeff (Cc i)) = 0 := by
    have h0 := (degB_lt_coe_iff.mp (hN ▸ hlt')) N le_rfl
    rw [coeff_finset_sum, ← Finset.sum_subset (Finset.subset_univ S)] at h0
    · rw [← h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨-, -, hdeg⟩ := hSnz i hi
      rw [← hdeg, coeff_natDegree_add_mul]
    · intro i _ hiS
      have hlti : degB (U i * Cc i) < (N : WithBot ℕ) := by
        refine lt_of_le_of_lt ((degFilt D).deg_mul_le _ _) ?_
        rw [degFilt_deg, degFilt_deg, add_comm, ← hN]
        exact lt_of_le_of_ne (hSle i) fun heq => hiS (by simp [hSdef, heq])
      exact degB_lt_coe_iff.mp hlti N le_rfl
  -- choose `i₀`
  set M : ℕ := S.sup fun i => natDegree (U i) with hM
  set S' : Finset ι := {i ∈ S | natDegree (U i) = M} with hS'def
  have hS'ne : S'.Nonempty := by
    obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup S hSne fun i => natDegree (U i)
    exact ⟨i, by simp [hS'def, hi, hM, ← hiM]⟩
  obtain ⟨i₀, hi₀S', hi₀max⟩ := Finset.exists_max_image S' w hS'ne
  have hi₀mem : i₀ ∈ S ∧ natDegree (U i₀) = M := by
    have hmem := hi₀S'
    rw [hS'def, Finset.mem_filter] at hmem
    exact hmem
  obtain ⟨hi₀S, hi₀M⟩ := hi₀mem
  obtain ⟨hU0, hC0, hdeg0⟩ := hSnz i₀ hi₀S
  have hle0 : ∀ i ∈ S, natDegree (U i) ≤ natDegree (U i₀) := fun i hi => by
    rw [hi₀M]; exact Finset.le_sup (f := fun i => natDegree (U i)) hi
  have hwlt : ∀ i ∈ S, i ≠ i₀ → w i < w i₀ := by
    intro i hi hne'
    rcases (hle0 i hi).lt_or_eq with h | h
    · refine hwref' i i₀ ?_
      rw [degB_of_ne (hSnz i hi).1, degB_of_ne hU0]
      exact Nat.cast_lt.mpr h
    · have hiS' : i ∈ S' := by
        rw [hS'def, Finset.mem_filter]
        exact ⟨hi, h.trans hi₀M⟩
      exact lt_of_le_of_ne (hi₀max i hiS') fun he => hne' (hwinj he)
  -- the correcting coefficients
  set d₀ := natDegree (U i₀) with hd₀
  set β₀ := leadingCoeff (Cc i₀) with hβ₀
  have hβ₀ne : β₀ ≠ 0 := leadingCoeff_ne_zero hC0
  set γ : ι → D := fun i =>
    leadingCoeff (Cc i) * (⇑(φ : D →+* D))^[d₀ - natDegree (U i)] β₀⁻¹ with hγ
  set T : Finset ι := S.erase i₀ with hT
  set C' : ι → SkewPolynomial D := fun i =>
    if i ∈ T then monomial (d₀ - natDegree (U i)) (-γ i) else 0 with hC'
  have hC'T : ∀ i ∈ T, C' i = monomial (d₀ - natDegree (U i)) (-γ i) := fun i hi => by
    simp only [hC', hi, ite_true]
  have hC'N : ∀ i ∉ T, C' i = 0 := fun i hi => by
    simp only [hC', hi, ite_false]
  -- the correction kills the top coefficient
  have htopT : ∀ i ∈ T, coeff (U i * C' i) d₀
      = -(leadingCoeff (U i) * (⇑(φ : D →+* D))^[natDegree (U i)] (leadingCoeff (Cc i)) *
          (⇑(φ : D →+* D))^[d₀] β₀⁻¹) := by
    intro i hi
    have hiS := Finset.mem_of_mem_erase hi
    have hle := hle0 i hiS
    have h1 := coeff_mul_monomial_top (U i) (d₀ - natDegree (U i)) (-γ i)
    rw [show natDegree (U i) + (d₀ - natDegree (U i)) = d₀ by omega] at h1
    rw [hC'T i hi, h1, iterate_map_neg, hγ]
    simp only
    rw [iterate_map_mul, ← Function.iterate_add_apply,
      show natDegree (U i) + (d₀ - natDegree (U i)) = d₀ by omega, mul_neg, mul_assoc]
  have hdegT : ∀ i ∈ T, natDegree (U i * C' i) ≤ d₀ := by
    intro i hi
    have hle := hle0 i (Finset.mem_of_mem_erase hi)
    rw [hC'T i hi]
    exact (natDegree_mul_monomial_le _ _ _).trans (by omega)
  have hsumT : coeff (∑ i ∈ T, U i * C' i) d₀ = leadingCoeff (U i₀) := by
    rw [coeff_finset_sum, Finset.sum_congr rfl htopT, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    have hsplit := Finset.add_sum_erase S (fun i => leadingCoeff (U i) *
      (⇑(φ : D →+* D))^[natDegree (U i)] (leadingCoeff (Cc i))) hi₀S
    rw [htop] at hsplit
    rw [← hT] at hsplit
    rw [show ∑ x ∈ T, leadingCoeff (U x) * (⇑(φ : D →+* D))^[natDegree (U x)] (leadingCoeff (Cc x))
        = -(leadingCoeff (U i₀) * (⇑(φ : D →+* D))^[d₀] β₀) from
      (eq_neg_of_add_eq_zero_right hsplit), neg_mul, neg_neg, mul_assoc, ← iterate_map_mul,
      mul_inv_cancel₀ hβ₀ne, iterate_map_one, mul_one]
  -- the dependence of `u i₀` on its predecessors
  refine ⟨i₀, Or.inr ⟨fun j => MulOpposite.op (C' j), ?_, ?_⟩⟩
  · have hsum : ∑ j, MulOpposite.op (C' j) * (if w j < w i₀ then u j else 0)
        = MulOpposite.op (∑ j ∈ T, U j * C' j) := by
      rw [Finset.op_sum, ← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [ite_eq_left (hwlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)),
          MulOpposite.op_mul, MulOpposite.op_unop]
      · intro j _ hjT
        rw [hC'N j hjT, MulOpposite.op_zero, zero_mul]
    rw [hsum, Filtration.op_deg, Filtration.op_deg, degFilt_deg, degFilt_deg,
      MulOpposite.unop_sub, MulOpposite.unop_op, degB_of_ne hU0]
    change degB (U i₀ - ∑ j ∈ T, U j * C' j) < _
    rw [degB_lt_coe_iff]
    intro m hm
    rw [coeff_sub]
    rcases hm.lt_or_eq with hlt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_finset_sum,
        Finset.sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hdegT i hi) hlt), sub_zero]
    · rw [hsumT]; exact sub_self _
  · intro j
    rw [Filtration.op_deg, Filtration.op_deg, Filtration.op_deg, degFilt_deg, degFilt_deg,
      degFilt_deg, MulOpposite.unop_op, degB_of_ne hU0]
    dsimp only
    by_cases hjT : j ∈ T
    · have hle := hle0 j (Finset.mem_of_mem_erase hjT)
      rw [ite_eq_left (hwlt j (Finset.mem_of_mem_erase hjT) (Finset.ne_of_mem_erase hjT))]
      change degB (C' j) + degB (U j) ≤ _
      have h1 : degB (C' j) ≤ ((d₀ - natDegree (U j) : ℕ) : WithBot ℕ) := by
        rw [degB_le_coe_iff]
        intro m hm
        rw [hC'T j hjT]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_monomial_le _ _) hm)
      have h2 : degB (U j) ≤ (natDegree (U j) : WithBot ℕ) := by
        rw [degB_le_coe_iff]; intro m hm; exact coeff_eq_zero_of_natDegree_lt hm
      refine (add_le_add h1 h2).trans ?_
      rw [← Nat.cast_add, Nat.cast_le]
      omega
    · rw [hC'N j hjT, degB_zero, WithBot.bot_add]
      exact bot_le

/-- **`D[x; σ]` is a right fir** (`PROP_000093` on the right), for any twist `σ`. -/
theorem P_93_right_skew : P_93.right (SkewPolynomial D) :=
  ⟨fun I => (degFilt D).op.free_of_hasWeakAlgorithm hasWeakAlgorithm_op I,
    (degFilt D).op.invariantBasisNumber_of_hasWeakAlgorithm hasWeakAlgorithm_op⟩

end SkewPolynomial

end DartLean
