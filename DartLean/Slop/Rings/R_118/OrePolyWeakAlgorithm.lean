module

public import DartLean.Slop.OreExtension.OrePolyDegree
public import DartLean.Slop.FreeAlgebra.WeakAlgorithm
public import DartLean.Slop.RingProperties.P_93.Def

@[expose] public section

namespace DartLean

open Finset

/-! # `k[t; σ, δ]` over a division ring has the right weak algorithm, hence is a right fir

For a division ring `k`, an endomorphism `σ` (automatically injective) and a `σ`-derivation `δ`,
the degree filtration of the Ore extension `k[t; σ, δ]` (`t a = σ(a) t + δ(a)`) satisfies Cohn's
**right** weak algorithm.  The argument is the one for `k[x; σ]`
(`DartLean/Slop/OreExtension/SkewPolynomialWeakAlgorithm.lean`): `δ` only ever contributes terms of lower
degree, so the top coefficient of a product is `lc f · σ^(deg f)(lc g)`
(`OrePoly.coeff_mul_natDegree_add`).  If `deg (∑ uᵢ cᵢ) < max (deg uᵢ + deg cᵢ)`, the top
coefficients give `∑_{i ∈ S} lc(uᵢ) σ^{deg uᵢ}(lc cᵢ) = 0`; taking `i₀ ∈ S` of largest degree `d₀`
and right-multiplying by `σ^{d₀}(lc c_{i₀})⁻¹`, `u_{i₀}` minus
`∑ uᵢ · (lc cᵢ σ^{d₀-dᵢ}(lc c_{i₀})⁻¹) t^{d₀-dᵢ}` has degree `< d₀`.

In this repository's left-handed conventions this is `(degFilt δ).op.HasWeakAlgorithm` on
`k[t; σ, δ]ᵐᵒᵖ`, and Cohn's Theorem 2.4.6 (`Filtration.free_of_hasWeakAlgorithm`, P. M. Cohn,
*Free Ideal Rings and Localization in General Rings*, CUP 2006) together with
`Filtration.invariantBasisNumber_of_hasWeakAlgorithm` give `P_93.right` (right fir).
-/

universe u

namespace OrePoly

variable {k : Type u} [DivisionRing k] {σ : k →+* k} (δ : OreDerivation k σ)

/-- The degree of an Ore polynomial, with `deg 0 = ⊥`. -/
noncomputable def degB (x : OrePoly δ) : WithBot ℕ := by
  classical exact if x = 0 then ⊥ else (natDegree δ x : WithBot ℕ)

theorem degB_zero : degB δ (0 : OrePoly δ) = ⊥ := by simp [degB]

theorem degB_of_ne {x : OrePoly δ} (hx : x ≠ 0) : degB δ x = (natDegree δ x : WithBot ℕ) := by
  simp [degB, hx]

theorem degB_le_coe_iff {x : OrePoly δ} {n : ℕ} :
    degB δ x ≤ (n : WithBot ℕ) ↔ ∀ m, n < m → coeff δ x m = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [degB_zero]
  · rw [degB_of_ne δ hx, Nat.cast_le, natDegree_le_iff]

theorem degB_lt_coe_iff {x : OrePoly δ} {n : ℕ} :
    degB δ x < (n : WithBot ℕ) ↔ ∀ m, n ≤ m → coeff δ x m = 0 := by
  by_cases hx : x = 0
  · subst hx; simp [degB_zero]
  · rw [degB_of_ne δ hx, Nat.cast_lt]
    constructor
    · intro h m hm; exact coeff_eq_zero_of_natDegree_lt δ (by omega)
    · intro h
      by_contra hc
      exact leadingCoeff_ne_zero δ hx (h _ (by omega))

/-- The degree filtration of `k[t; σ, δ]`. -/
noncomputable def degFilt : Filtration (OrePoly δ) where
  deg := degB δ
  deg_eq_bot x := by
    by_cases hx : x = 0
    · simp [hx, degB_zero]
    · simp [degB_of_ne δ hx, hx]
  deg_one := by
    rw [degB_of_ne δ one_ne_zero, natDegree_one]; rfl
  deg_sub_le x y := by
    by_cases hx : x = 0
    · subst hx
      rw [zero_sub]
      by_cases hy : y = 0
      · subst hy; simp [degB_zero]
      rw [degB_of_ne δ (neg_ne_zero.mpr hy), natDegree_neg, degB_of_ne δ hy]
      exact le_max_right _ _
    by_cases hy : y = 0
    · subst hy; simp [degB_zero]
    rw [degB_of_ne δ hx, degB_of_ne δ hy]
    refine (degB_le_coe_iff δ (n := max (natDegree δ x) (natDegree δ y))).mpr ?_ |>.trans ?_
    · intro m hm
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt δ (by omega),
        coeff_eq_zero_of_natDegree_lt δ (f := y) (by omega), sub_zero]
    · rcases le_total (natDegree δ x) (natDegree δ y) with h | h
      · rw [max_eq_right h, max_eq_right (Nat.cast_le.mpr h)]
      · rw [max_eq_left h, max_eq_left (Nat.cast_le.mpr h)]
  deg_mul_le x y := by
    by_cases hx : x = 0
    · subst hx; simp [degB_zero]
    by_cases hy : y = 0
    · subst hy; simp [degB_zero]
    rw [degB_of_ne δ hx, degB_of_ne δ hy, ← Nat.cast_add, degB_le_coe_iff]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt δ (lt_of_le_of_lt (natDegree_mul_le δ x y) hm)

@[simp] theorem degFilt_deg (x : OrePoly δ) : (degFilt δ).deg x = degB δ x := rfl

/-- Coefficient of `f * monomial e γ` in degree `natDegree f + e`. -/
theorem coeff_mul_monomial_top (f : OrePoly δ) (e : ℕ) (γ : k) :
    coeff δ (f * monomial δ e γ) (natDegree δ f + e)
      = leadingCoeff δ f * (⇑σ)^[natDegree δ f] γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [iterate_map_zero, mul_zero, show monomial δ e (0 : k) = 0 from
      Finsupp.single_zero (α := ℕ) (M := k) e, mul_zero, coeff_zero]
  have h := coeff_mul_natDegree_add δ f (monomial δ e γ)
  rwa [natDegree_monomial δ hγ, leadingCoeff_monomial δ hγ] at h

theorem natDegree_mul_monomial_le (f : OrePoly δ) (e : ℕ) (γ : k) :
    natDegree δ (f * monomial δ e γ) ≤ natDegree δ f + e :=
  (natDegree_mul_le δ _ _).trans (by have := natDegree_monomial_le δ e γ; omega)

/-- **The degree filtration of `k[t; σ, δ]` has the right weak algorithm** (mirrored: the opposite
filtration on `D[x; σ]ᵐᵒᵖ` has the left weak algorithm). -/
theorem hasWeakAlgorithm_op : (degFilt δ).op.HasWeakAlgorithm := by
  classical
  intro ι _ u hdep w hwinj hwref
  rcases hdep with ⟨i0, hi0⟩ | ⟨c, hlt⟩
  · exact ⟨i0, Or.inl hi0⟩
  set U : ι → OrePoly δ := fun i => (u i).unop with hU
  set Cc : ι → OrePoly δ := fun i => (c i).unop with hCc
  have hwref' : ∀ i j, degB δ (U i) < degB δ (U j) → w i < w j := hwref
  set d : WithBot ℕ := Finset.univ.sup fun i => degB δ (Cc i) + degB δ (U i) with hd
  have hlt' : degB δ (∑ i, U i * Cc i) < d := by
    have : (degFilt δ).op.deg (∑ i, c i * u i) = degB δ (∑ i, U i * Cc i) := by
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
  set S : Finset ι := {i ∈ Finset.univ | degB δ (Cc i) + degB δ (U i) = d} with hSdef
  have hSmem : ∀ i ∈ S, degB δ (Cc i) + degB δ (U i) = d := by
    intro i hi; simpa [hSdef] using hi
  have hSle : ∀ i, degB δ (Cc i) + degB δ (U i) ≤ d := fun i =>
    Finset.le_sup (f := fun i => degB δ (Cc i) + degB δ (U i)) (Finset.mem_univ i)
  have hSne : S.Nonempty := by
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hne fun i => degB δ (Cc i) + degB δ (U i)
    exact ⟨i, by simp [hSdef, hd, ← hi]⟩
  -- members of `S`: nonzero, with `natDegree δ (U i) + natDegree δ (Cc i) = N`
  have hSnz : ∀ i ∈ S, U i ≠ 0 ∧ Cc i ≠ 0 ∧ natDegree δ (U i) + natDegree δ (Cc i) = N := by
    intro i hi
    have h := hSmem i hi
    rw [hN] at h
    have hUi : U i ≠ 0 := fun h0 => by rw [h0, degB_zero δ, WithBot.add_bot] at h; simp at h
    have hCi : Cc i ≠ 0 := fun h0 => by rw [h0, degB_zero δ, WithBot.bot_add] at h; simp at h
    refine ⟨hUi, hCi, ?_⟩
    rw [degB_of_ne δ hUi, degB_of_ne δ hCi] at h
    have h' : natDegree δ (Cc i) + natDegree δ (U i) = N := by exact_mod_cast h
    omega
  -- the top coefficient relation
  have htop : ∑ i ∈ S, leadingCoeff δ (U i) *
      (⇑σ)^[natDegree δ (U i)] (leadingCoeff δ (Cc i)) = 0 := by
    have h0 := ((degB_lt_coe_iff δ).mp (hN ▸ hlt')) N le_rfl
    rw [coeff_sum, ← Finset.sum_subset (Finset.subset_univ S)] at h0
    · rw [← h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨-, -, hdeg⟩ := hSnz i hi
      rw [← hdeg, coeff_mul_natDegree_add]
    · intro i _ hiS
      have hlti : degB δ (U i * Cc i) < (N : WithBot ℕ) := by
        refine lt_of_le_of_lt ((degFilt δ).deg_mul_le _ _) ?_
        rw [degFilt_deg, degFilt_deg, add_comm, ← hN]
        exact lt_of_le_of_ne (hSle i) fun heq => hiS (by simp [hSdef, heq])
      exact (degB_lt_coe_iff δ).mp hlti N le_rfl
  -- choose `i₀`
  set M : ℕ := S.sup fun i => natDegree δ (U i) with hM
  set S' : Finset ι := {i ∈ S | natDegree δ (U i) = M} with hS'def
  have hS'ne : S'.Nonempty := by
    obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup S hSne fun i => natDegree δ (U i)
    exact ⟨i, by simp [hS'def, hi, hM, ← hiM]⟩
  obtain ⟨i₀, hi₀S', hi₀max⟩ := Finset.exists_max_image S' w hS'ne
  have hi₀mem : i₀ ∈ S ∧ natDegree δ (U i₀) = M := by
    have hmem := hi₀S'
    rw [hS'def, Finset.mem_filter] at hmem
    exact hmem
  obtain ⟨hi₀S, hi₀M⟩ := hi₀mem
  obtain ⟨hU0, hC0, hdeg0⟩ := hSnz i₀ hi₀S
  have hle0 : ∀ i ∈ S, natDegree δ (U i) ≤ natDegree δ (U i₀) := fun i hi => by
    rw [hi₀M]; exact Finset.le_sup (f := fun i => natDegree δ (U i)) hi
  have hwlt : ∀ i ∈ S, i ≠ i₀ → w i < w i₀ := by
    intro i hi hne'
    rcases (hle0 i hi).lt_or_eq with h | h
    · refine hwref' i i₀ ?_
      rw [degB_of_ne δ (hSnz i hi).1, degB_of_ne δ hU0]
      exact Nat.cast_lt.mpr h
    · have hiS' : i ∈ S' := by
        rw [hS'def, Finset.mem_filter]
        exact ⟨hi, h.trans hi₀M⟩
      exact lt_of_le_of_ne (hi₀max i hiS') fun he => hne' (hwinj he)
  -- the correcting coefficients
  set d₀ := natDegree δ (U i₀) with hd₀
  set β₀ := leadingCoeff δ (Cc i₀) with hβ₀
  have hβ₀ne : β₀ ≠ 0 := leadingCoeff_ne_zero δ hC0
  set γ : ι → k := fun i =>
    leadingCoeff δ (Cc i) * (⇑σ)^[d₀ - natDegree δ (U i)] β₀⁻¹ with hγ
  set T : Finset ι := S.erase i₀ with hT
  set C' : ι → OrePoly δ := fun i =>
    if i ∈ T then monomial δ (d₀ - natDegree δ (U i)) (-γ i) else 0 with hC'
  have hC'T : ∀ i ∈ T, C' i = monomial δ (d₀ - natDegree δ (U i)) (-γ i) := fun i hi => by
    simp only [hC', hi, ite_true]
  have hC'N : ∀ i ∉ T, C' i = 0 := fun i hi => by
    simp only [hC', hi, ite_false]
  -- the correction kills the top coefficient
  have htopT : ∀ i ∈ T, coeff δ (U i * C' i) d₀
      = -(leadingCoeff δ (U i) * (⇑σ)^[natDegree δ (U i)] (leadingCoeff δ (Cc i)) *
          (⇑σ)^[d₀] β₀⁻¹) := by
    intro i hi
    have hiS := Finset.mem_of_mem_erase hi
    have hle := hle0 i hiS
    have h1 := coeff_mul_monomial_top δ (U i) (d₀ - natDegree δ (U i)) (-γ i)
    rw [show natDegree δ (U i) + (d₀ - natDegree δ (U i)) = d₀ by omega] at h1
    rw [hC'T i hi, h1, iterate_map_neg, hγ]
    simp only
    rw [iterate_map_mul, ← Function.iterate_add_apply,
      show natDegree δ (U i) + (d₀ - natDegree δ (U i)) = d₀ by omega, mul_neg, mul_assoc]
  have hdegT : ∀ i ∈ T, natDegree δ (U i * C' i) ≤ d₀ := by
    intro i hi
    have hle := hle0 i (Finset.mem_of_mem_erase hi)
    rw [hC'T i hi]
    exact (natDegree_mul_monomial_le δ _ _ _).trans (by omega)
  have hsumT : coeff δ (∑ i ∈ T, U i * C' i) d₀ = leadingCoeff δ (U i₀) := by
    rw [coeff_sum, Finset.sum_congr rfl htopT, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    have hsplit := Finset.add_sum_erase S (fun i => leadingCoeff δ (U i) *
      (⇑σ)^[natDegree δ (U i)] (leadingCoeff δ (Cc i))) hi₀S
    rw [htop] at hsplit
    rw [← hT] at hsplit
    rw [show ∑ x ∈ T, leadingCoeff δ (U x) * (⇑σ)^[natDegree δ (U x)] (leadingCoeff δ (Cc x))
        = -(leadingCoeff δ (U i₀) * (⇑σ)^[d₀] β₀) from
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
      MulOpposite.unop_sub, MulOpposite.unop_op, degB_of_ne δ hU0]
    change degB δ (U i₀ - ∑ j ∈ T, U j * C' j) < _
    rw [degB_lt_coe_iff]
    intro m hm
    rw [coeff_sub]
    rcases hm.lt_or_eq with hlt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt δ hlt, coeff_sum,
        Finset.sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt δ
          (lt_of_le_of_lt (hdegT i hi) hlt), sub_zero]
    · rw [hsumT]; exact sub_self _
  · intro j
    rw [Filtration.op_deg, Filtration.op_deg, Filtration.op_deg, degFilt_deg, degFilt_deg,
      degFilt_deg, MulOpposite.unop_op, degB_of_ne δ hU0]
    dsimp only
    by_cases hjT : j ∈ T
    · have hle := hle0 j (Finset.mem_of_mem_erase hjT)
      rw [ite_eq_left (hwlt j (Finset.mem_of_mem_erase hjT) (Finset.ne_of_mem_erase hjT))]
      change degB δ (C' j) + degB δ (U j) ≤ _
      have h1 : degB δ (C' j) ≤ ((d₀ - natDegree δ (U j) : ℕ) : WithBot ℕ) := by
        rw [degB_le_coe_iff]
        intro m hm
        rw [hC'T j hjT]
        exact coeff_eq_zero_of_natDegree_lt δ (lt_of_le_of_lt (natDegree_monomial_le δ _ _) hm)
      have h2 : degB δ (U j) ≤ (natDegree δ (U j) : WithBot ℕ) := by
        rw [degB_le_coe_iff]; intro m hm; exact coeff_eq_zero_of_natDegree_lt δ hm
      refine (add_le_add h1 h2).trans ?_
      rw [← Nat.cast_add, Nat.cast_le]
      omega
    · rw [hC'N j hjT, degB_zero δ, WithBot.bot_add]
      exact bot_le

/-- **`k[t; σ, δ]` is a right fir** (`PROP_000093` on the right), for any endomorphism `σ` and
`σ`-derivation `δ` of a division ring `k`. -/
theorem P_93_right_orePoly : P_93.right (OrePoly δ) :=
  ⟨fun I => (degFilt δ).op.free_of_hasWeakAlgorithm (hasWeakAlgorithm_op δ) I,
    (degFilt δ).op.invariantBasisNumber_of_hasWeakAlgorithm (hasWeakAlgorithm_op δ)⟩

end OrePoly

end DartLean
