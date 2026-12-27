module

public import DartLean.Slop.Socle.CornerChainMax
public import DartLean.Slop.Rings.R_142.Structure

@[expose] public section

namespace DartLean

/-! # `RING_000142` is a max ring on both sides, by the chain lemma

With `S = R_93 = ℚ + S₀` and `e₀` the first coordinate idempotent, the
idempotents

  `ε = e₀ ⊗ e₀`,  `f = e₀ ⊗ 1`,  `g = 1 ⊗ e₀`,  `1`

form a chain with scalar corners (`CornerChain.P_148_left_of_chain`):

* `ε r ε ∈ ℚ ε` (`R_142.Pelt_mul_mul_Pelt`);
* `f (a ⊗ b) f = c(a) e₀ ⊗ b ∈ ℚ f + e₀ ⊗ S₀ ⊆ ℚ f + R ε R`;
* `g (a ⊗ b) g = c(b) a ⊗ e₀ ∈ ℚ g + S₀ ⊗ e₀ ⊆ ℚ g + R f R`;
* `a ⊗ b ∈ ℚ + S₀ ⊗ S + S ⊗ S₀ ⊆ ℚ + R f R + R g R`;

using `S₀ = S e₀ S` (every finite-rank operator is a sum of `u e₀ v`).  The chain hypotheses are
left–right symmetric, so this gives `P_148` on both sides.  The theorems are named
`R_142.P_148_left_chain` / `R_142.P_148_right_chain` (the cells `P_148.left R_142` /
`P_148.right R_142` are separate). -/

namespace R_142

open R_93 CornerChain

/-- Every finite-rank element of `R_93` is a sum `Σ uᵢ e₀ vᵢ`. -/
theorem exists_sum_mul_coordElt_mul {s : R_93} (hs : R_93.toQ s = 0) :
    ∃ (n : ℕ) (u v : Fin n → R_93), s = ∑ i, u i * coordElt 0 * v i := by
  obtain ⟨n, ψ, w, rfl⟩ := exists_sum_rankOneElt (toQ_eq_zero_iff.mp hs)
  refine ⟨n, fun i => rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (w i),
    fun i => rankOneElt (ψ i) (Finsupp.single 0 1), Finset.sum_congr rfl fun i _ => ?_⟩
  rw [show coordElt 0 = rankOneElt (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (Finsupp.single 0 1)
      from rfl, rankOneElt_mul_rankOneElt, rankOneElt_mul_rankOneElt]
  simp [FunLike.evalLinearMap_apply]

/-- The finite-rank part `a - toQ(a)`. -/
noncomputable def fr (a : R_93) : R_93 := a - algebraMap ℚ R_93 (R_93.toQ a)

theorem toQ_fr (a : R_93) : R_93.toQ (fr a) = 0 := by
  rw [fr, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

theorem eq_toQ_add_fr (a : R_93) : a = R_93.toQ a • (1 : R_93) + fr a := by
  rw [fr, Algebra.smul_def, mul_one, add_sub_cancel]

theorem tp_eq_left (a b : R_93) : tp a b = R_93.toQ a • tp 1 b + tp (fr a) b := by
  conv_lhs => rw [eq_toQ_add_fr a]
  rw [tp_add_left, tp_smul_left]

theorem tp_eq_right (a b : R_93) : tp a b = R_93.toQ b • tp a 1 + tp a (fr b) := by
  conv_lhs => rw [eq_toQ_add_fr b]
  rw [tp_add_right, tp_smul_right]

theorem coordElt_mul_mul_self (a : R_93) :
    coordElt 0 * a * coordElt 0 = coef 0 0 a • coordElt 0 :=
  coordElt_mul_mul_coordElt 0 a

/-- The chain `ε, f, g, 1`. -/
noncomputable def chainElt : ℕ → R_142
  | 0 => tp (coordElt 0) (coordElt 0)
  | 1 => tp (coordElt 0) 1
  | 2 => tp 1 (coordElt 0)
  | _ => 1

theorem chainElt_mem {j k : ℕ} (h : j < k) : chainElt j ∈ chainElt '' {i | i < k} :=
  ⟨j, h, rfl⟩

/-- Membership of a sum of `u e₀ v`-shaped tensors, from a factorization through `chainElt j`. -/
theorem sum_mem_twoSpan {k j : ℕ} (hj : j < k) {n : ℕ} (x : Fin n → R_142)
    (hx : ∀ i, ∃ a b, x i = a * chainElt j * b) :
    ∑ i, x i ∈ twoSpan ℚ (chainElt '' {i | i < k}) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨a, b, h⟩ := hx i
  rw [h]
  exact mul_mem_twoSpan (chainElt_mem hj) a b

/-- `e₀ ⊗ s ∈ R ε R` for `s` of finite rank. -/
theorem tp_coordElt_fr_mem {k : ℕ} (hk : 0 < k) (s : R_93) (hs : R_93.toQ s = 0) :
    tp (coordElt 0) s ∈ twoSpan ℚ (chainElt '' {i | i < k}) := by
  obtain ⟨n, u, v, rfl⟩ := exists_sum_mul_coordElt_mul hs
  rw [tp_def, TensorProduct.tmul_sum]
  refine sum_mem_twoSpan hk _ fun i => ⟨tp (coordElt 0) (u i), tp (coordElt 0) (v i), ?_⟩
  change tp (coordElt 0) _ = _
  rw [chainElt, tp_mul_tp, tp_mul_tp, coordElt_mul_coordElt_self, coordElt_mul_coordElt_self]

/-- `s ⊗ b ∈ R f R` for `s` of finite rank. -/
theorem tp_fr_mem {k : ℕ} (hk : 1 < k) (s b : R_93) (hs : R_93.toQ s = 0) :
    tp s b ∈ twoSpan ℚ (chainElt '' {i | i < k}) := by
  obtain ⟨n, u, v, rfl⟩ := exists_sum_mul_coordElt_mul hs
  rw [tp_def, TensorProduct.sum_tmul]
  refine sum_mem_twoSpan hk _ fun i => ⟨tp (u i) 1, tp (v i) b, ?_⟩
  change tp _ b = _
  rw [chainElt, tp_mul_tp, tp_mul_tp, one_mul, one_mul]

/-- `1 ⊗ s ∈ R g R` for `s` of finite rank. -/
theorem tp_one_fr_mem {k : ℕ} (hk : 2 < k) (s : R_93) (hs : R_93.toQ s = 0) :
    tp 1 s ∈ twoSpan ℚ (chainElt '' {i | i < k}) := by
  obtain ⟨n, u, v, rfl⟩ := exists_sum_mul_coordElt_mul hs
  rw [tp_def, TensorProduct.tmul_sum]
  refine sum_mem_twoSpan hk _ fun i => ⟨tp 1 (u i), tp 1 (v i), ?_⟩
  change tp 1 _ = _
  rw [chainElt, tp_mul_tp, tp_mul_tp, one_mul, one_mul]

/-- A corner condition in `c • e` form, proved on pure tensors, holds everywhere. -/
theorem corner_of_tmul (e : R_142) (T : Submodule ℚ R_142)
    (h : ∀ a b : R_93, ∃ c : ℚ, e * tp a b * e - c • e ∈ T) (r : R_142) :
    ∃ c : ℚ, e * r * e - algebraMap ℚ R_142 c * e ∈ T := by
  suffices ∃ c : ℚ, e * r * e - c • e ∈ T by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by rwa [← Algebra.smul_def]⟩
  induction r using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add x y hx hy =>
      obtain ⟨c₁, h₁⟩ := hx
      obtain ⟨c₂, h₂⟩ := hy
      refine ⟨c₁ + c₂, ?_⟩
      convert T.add_mem h₁ h₂ using 1
      rw [mul_add, add_mul, add_smul]
      abel

theorem chain_corner : ∀ k < 4, ∀ r : R_142, ∃ c : ℚ,
    chainElt k * r * chainElt k - algebraMap ℚ R_142 c * chainElt k ∈
      twoSpan ℚ (chainElt '' {j | j < k}) := by
  intro k hk r
  refine corner_of_tmul _ _ (fun a b => ?_) r
  interval_cases k
  · -- `ε (a ⊗ b) ε ∈ ℚ ε`
    refine ⟨coef 0 0 a * coef 0 0 b, ?_⟩
    change tp (coordElt 0) (coordElt 0) * tp a b * tp (coordElt 0) (coordElt 0) -
      _ • tp (coordElt 0) (coordElt 0) ∈ _
    rw [tp_mul_tp, tp_mul_tp, coordElt_mul_mul_self, coordElt_mul_mul_self, tp_smul_left,
      tp_smul_right, smul_smul, sub_self]
    exact zero_mem _
  · -- `f (a ⊗ b) f = c(a) e₀ ⊗ b`
    refine ⟨coef 0 0 a * R_93.toQ b, ?_⟩
    change tp (coordElt 0) 1 * tp a b * tp (coordElt 0) 1 - _ • tp (coordElt 0) 1 ∈ _
    rw [tp_mul_tp, tp_mul_tp, coordElt_mul_mul_self, one_mul, mul_one, tp_smul_left,
      tp_eq_right (coordElt 0) b, smul_add, smul_smul, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (tp_coordElt_fr_mem (by omega) _ (toQ_fr b))
  · -- `g (a ⊗ b) g = c(b) a ⊗ e₀`
    refine ⟨coef 0 0 b * R_93.toQ a, ?_⟩
    change tp 1 (coordElt 0) * tp a b * tp 1 (coordElt 0) - _ • tp 1 (coordElt 0) ∈ _
    rw [tp_mul_tp, tp_mul_tp, coordElt_mul_mul_self, one_mul, mul_one, tp_smul_right,
      tp_eq_left a (coordElt 0), smul_add, smul_smul, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (tp_fr_mem (by omega) _ _ (toQ_fr a))
  · -- `a ⊗ b ∈ ℚ + R f R + R g R`
    refine ⟨R_93.toQ a * R_93.toQ b, ?_⟩
    change (1 : R_142) * tp a b * 1 - _ • (1 : R_142) ∈ _
    have h1 : (1 : R_142) = tp 1 1 := rfl
    rw [one_mul, mul_one, tp_eq_left a b, tp_eq_right 1 b, h1, smul_add, smul_smul,
      show ∀ X Y Z : R_142, X + Y + Z - X = Y + Z from fun X Y Z => by abel]
    exact add_mem (Submodule.smul_mem _ _ (tp_one_fr_mem (by omega) _ (toQ_fr b)))
      (tp_fr_mem (by omega) _ _ (toQ_fr a))

theorem chain_idem : ∀ k < 4, chainElt k * chainElt k = chainElt k := by
  intro k hk
  interval_cases k
  · change tp _ _ * tp _ _ = tp _ _
    rw [tp_mul_tp, coordElt_mul_coordElt_self]
  · change tp _ _ * tp _ _ = tp _ _
    rw [tp_mul_tp, coordElt_mul_coordElt_self, one_mul]
  · change tp _ _ * tp _ _ = tp _ _
    rw [tp_mul_tp, coordElt_mul_coordElt_self, one_mul]
  · exact mul_one _

/-- **`RING_000142` is a left max ring**. -/
theorem P_148_left_chain : P_148.left R_142 :=
  P_148_left_of_chain (K := ℚ) chainElt 4 chain_idem chain_corner ⟨3, by omega, rfl⟩

/-- **`RING_000142` is a right max ring**. -/
theorem P_148_right_chain : P_148.right R_142 :=
  P_148_right_of_chain (K := ℚ) chainElt 4 chain_idem chain_corner ⟨3, by omega, rfl⟩

end R_142

end DartLean
