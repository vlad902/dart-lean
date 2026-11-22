module

public import Mathlib.LinearAlgebra.InvariantBasisNumber

@[expose] public section

/-! # Chase's lemma: `R^ℕ` is not a free left module

P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, Cambridge Univ. Press (2006),
Lemma 3.3.13 (after S. U. Chase, *Direct products of modules*, Trans. Amer. Math. Soc. 97 (1960)
457–473): if `R` has UGN (`RankCondition`) and `p ∈ R` is left cancellable with `⋂ pⁿR = 0`, then
the left `R`-module `R^ℕ` is not projective.  We formalize the case "not free" (Cohn's `B = 0`),
which is what a fir argument needs.

**Proof** (Cohn's).  Let `b` be a basis of `M = R^ℕ`, `fα` its coordinate functionals and
`A r = {v | v j = 0 for j < r}`.

1. Some `A r` meets only finitely many coordinates nontrivially.  Otherwise choose recursively
   `αᵣ` (outside the supports of the earlier `xₖ`) and `xᵣ = p^{Nᵣ} vᵣ ∈ A r` with
   `fαᵣ(xᵣ) ∉ p^{Nᵣ₊₁}R`.  The `αᵣ` are distinct and `x = Σ xₖ` converges componentwise with
   `x - Σ_{k ≤ r} xₖ ∈ p^{Nᵣ₊₁} M`; choosing `r` with `fαᵣ(x) = 0` gives `fαᵣ(xᵣ) ∈ p^{Nᵣ₊₁}R`.
2. If `A r` only meets the finite set `T` of coordinates, every vector of `A r` is a combination of
   `b α`, `α ∈ T`, so `R^T` surjects onto `A r`, hence onto `R^{|T|+1}`: contradiction with UGN.
-/

universe u

namespace DartLean

namespace ChaseProduct

variable {R : Type u} [Ring R]

/-- `pᵐR` as an additive subgroup of `R`. -/
def powMul (p : R) (m : ℕ) : AddSubgroup R where
  carrier := {a | ∃ y, a = p ^ m * y}
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, (mul_zero _).symm⟩
  neg_mem' := by
    rintro _ ⟨y, rfl⟩
    exact ⟨-y, (mul_neg _ _).symm⟩

theorem mem_powMul {p : R} {m : ℕ} {a : R} : a ∈ powMul p m ↔ ∃ y, a = p ^ m * y := Iff.rfl

theorem powMul_antitone (p : R) {m n : ℕ} (h : m ≤ n) : powMul p n ≤ powMul p m := by
  rintro _ ⟨y, rfl⟩
  exact ⟨p ^ (n - m) * y, by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]⟩

theorem mem_powMul_zero (p a : R) : a ∈ powMul p 0 := ⟨a, by rw [pow_zero, one_mul]⟩

/-- Chase's lemma, free case, stated for an explicit basis. -/
theorem false_of_basis [RankCondition R] (p : R) (hcan : ∀ a c : R, p * a = p * c → a = c)
    (hsep : ∀ z : R, z ≠ 0 → ∃ m, z ∉ powMul p m) {ι : Type*} (b : Module.Basis ι R (ℕ → R)) :
    False := by
  classical
  have hcanpow : ∀ (n : ℕ) (a c : R), p ^ n * a = p ^ n * c → a = c := by
    intro n
    induction n with
    | zero => intro a c h; simpa using h
    | succ n ih =>
      intro a c h
      rw [pow_succ', mul_assoc, mul_assoc] at h
      exact ih a c (hcan _ _ h)
  -- Step 1: some tail `A r` has finite coordinate support.
  have step1 : ∃ r : ℕ,
      {α : ι | ∃ v : ℕ → R, (∀ j < r, v j = 0) ∧ b.repr v α ≠ 0}.Finite := by
    by_contra hcon
    push Not at hcon
    have pick : ∀ (r : ℕ) (F : Finset ι), ∃ α, α ∉ F ∧
        ∃ v : ℕ → R, (∀ j < r, v j = 0) ∧ b.repr v α ≠ 0 := by
      intro r F
      obtain ⟨α, hα, hαF⟩ := (Set.not_finite.mp (hcon r)).exists_notMem_finset F
      exact ⟨α, hαF, hα⟩
    choose α hαF v hvA hv0 using pick
    choose m hm using fun r F => hsep _ (hv0 r F)
    let st : ℕ → ℕ × Finset ι := fun r => Nat.rec (motive := fun _ => ℕ × Finset ι) (0, ∅)
      (fun r s => (s.1 + m r s.2, s.2 ∪ (b.repr (p ^ s.1 • v r s.2)).support)) r
    let N : ℕ → ℕ := fun r => (st r).1
    let F : ℕ → Finset ι := fun r => (st r).2
    let a : ℕ → ι := fun r => α r (F r)
    let x : ℕ → ℕ → R := fun r => p ^ N r • v r (F r)
    have hN : ∀ r, N (r + 1) = N r + m r (F r) := fun r => rfl
    have hF : ∀ r, F (r + 1) = F r ∪ (b.repr (x r)).support := fun r => rfl
    have hFmono : ∀ k r, k ≤ r → F k ⊆ F r := by
      intro k r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact le_rfl
      | succ r _ ih => exact ih.trans (by rw [hF r]; exact Finset.subset_union_left)
    have hNmono : ∀ k r, k ≤ r → N k ≤ N r := by
      intro k r hkr
      induction r, hkr using Nat.le_induction with
      | base => exact le_rfl
      | succ r _ ih => rw [hN r]; omega
    have hzero : ∀ k r, k < r → b.repr (x k) (a r) = 0 := by
      intro k r hkr
      have hsub : (b.repr (x k)).support ⊆ F r :=
        (by rw [hF k]; exact Finset.subset_union_right : (b.repr (x k)).support ⊆ F (k + 1)).trans
          (hFmono _ _ hkr)
      by_contra h
      exact hαF r (F r) (hsub (Finsupp.mem_support_iff.mpr h))
    have hxA : ∀ r j, j < r → x r j = 0 := by
      intro r j hj
      simp [x, hvA r (F r) j hj]
    have hxP : ∀ r j, x r j ∈ powMul p (N r) := fun r j => ⟨v r (F r) j, rfl⟩
    have hdiag : ∀ r, b.repr (x r) (a r) ∉ powMul p (N (r + 1)) := by
      intro r hmem
      obtain ⟨y, hy⟩ := hmem
      have e : b.repr (x r) (a r) = p ^ N r * b.repr (v r (F r)) (a r) := by
        simp [x, map_smul]
      rw [e, hN r, pow_add, mul_assoc] at hy
      exact hm r (F r) ⟨y, hcanpow _ _ _ hy⟩
    have hdiag0 : ∀ r, b.repr (x r) (a r) ≠ 0 := fun r h =>
      hdiag r (h ▸ (powMul p _).zero_mem)
    have ainj : Function.Injective a := by
      intro k r hkr
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hdiag0 k (hkr ▸ hzero k r h)
      · exact hdiag0 r (hkr.symm ▸ hzero r k h)
    let X : ℕ → R := fun j => ∑ k ∈ Finset.range (j + 1), x k j
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ :=
      (Set.infinite_range_of_injective ainj).exists_notMem_finset (b.repr X).support
    have hXr : b.repr X (a r) = 0 := Finsupp.notMem_support_iff.mp hr
    have key : ∀ j, X j - (∑ k ∈ Finset.range (r + 1), x k) j ∈ powMul p (N (r + 1)) := by
      intro j
      set n := max (j + 1) (r + 1) with hn
      have h1 : X j = ∑ k ∈ Finset.range n, x k j := by
        refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) ?_
        intro k hk hk'
        simp only [Finset.mem_range] at hk hk'
        exact hxA k j (by omega)
      rw [h1, Finset.sum_apply, ← Finset.sum_Ico_eq_sub _ (le_max_right _ _)]
      refine AddSubgroup.sum_mem _ fun k hk => ?_
      simp only [Finset.mem_Ico] at hk
      exact powMul_antitone p (hNmono _ _ hk.1) (hxP k j)
    choose y hy using key
    have hX : X = (∑ k ∈ Finset.range (r + 1), x k) + p ^ N (r + 1) • y := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hy j]; abel
    have h2 := congrArg (fun w => b.repr w (a r)) hX
    simp only [map_add, map_sum, map_smul, Finsupp.add_apply, Finset.sum_apply',
      Finsupp.smul_apply, smul_eq_mul, Finset.sum_range_succ] at h2
    rw [Finset.sum_eq_zero (fun k hk => hzero k r (Finset.mem_range.mp hk)), zero_add, hXr] at h2
    apply hdiag r
    exact ⟨-b.repr y (a r), by rw [mul_neg, eq_neg_iff_add_eq_zero]; exact h2.symm⟩
  -- Step 2: UGN.
  obtain ⟨r, hfin⟩ := step1
  set T := hfin.toFinset with hT
  let K := Fintype.card T + 1
  let g : (T → R) →ₗ[R] (Fin K → R) :=
    (LinearMap.pi fun i : Fin K => LinearMap.proj (r + i)) ∘ₗ
      Fintype.linearCombination R (fun α : T => b α)
  have hsurj : Function.Surjective g := by
    intro w
    let v : ℕ → R := fun j => if h : r ≤ j ∧ j < r + K then w ⟨j - r, by omega⟩ else 0
    have hvA : ∀ j < r, v j = 0 := fun j hj => by
      have : ¬(r ≤ j ∧ j < r + K) := by omega
      simp only [v, this, dite_false]
    have hsupp : (b.repr v).support ⊆ T := by
      intro α hα
      rw [hT, Set.Finite.mem_toFinset]
      exact ⟨v, hvA, Finsupp.mem_support_iff.mp hα⟩
    have hv : ∑ α : T, b.repr v α • b α = v := by
      conv_rhs => rw [← b.linearCombination_repr v]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_coe_sort T
        (fun α => b.repr v α • b α)]
      symm
      refine Finset.sum_subset hsupp fun α _ hα => ?_
      rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
    refine ⟨fun α => b.repr v α, ?_⟩
    funext i
    simp only [g, LinearMap.coe_comp, Function.comp_apply, Fintype.linearCombination_apply, hv,
      LinearMap.pi_apply, LinearMap.coe_proj, Function.eval]
    have hi : r ≤ r + ↑i ∧ r + ↑i < r + K := by omega
    simp only [v, hi]
    exact congrArg w (Fin.ext (by simp))
  have := card_le_of_surjective R g hsurj
  simp [K] at this

/-- **Chase's lemma** (Cohn 2006, Lemma 3.3.13, free case): over a ring with UGN, if `p` is left
cancellable and `⋂ pᵐR = 0`, then `R^ℕ` is not a free left `R`-module. -/
theorem not_free_pi [RankCondition R] (p : R) (hcan : ∀ a c : R, p * a = p * c → a = c)
    (hsep : ∀ z : R, z ≠ 0 → ∃ m, z ∉ powMul p m) : ¬ Module.Free R (ℕ → R) := by
  intro h
  exact false_of_basis p hcan hsep (Module.Free.chooseBasis R (ℕ → R))

end ChaseProduct

end DartLean
