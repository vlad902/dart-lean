module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_100546

@[expose] public section

universe u

namespace DartLean

/-! # `T_100995` — semiperfect + FPF (L) + essential socle (R) ⟹ Kasch (R)

No citation: this project's own proof; a search of Faticoni, *Semi-perfect
FPF rings and applications* (J. Algebra 107 (1987)) and Faith–Page, *FPF Ring Theory* found only the
same-sided statement.

**Proof** (`SPFPFKaschCross.P_81_left_of_P_25_of_P_79_right_of_P_101`, left-handed core:
semiperfect ∧ right FPF ∧ essential left socle ⟹ left Kasch).  Write `1 = ε₁ + ⋯ + εₙ` with
orthogonal local idempotents.  Call `εᵢ` *good* if `εᵢ T ≠ 0` for some minimal left ideal `T`; a
simple module `M` with `εᵢ M ≠ 0` is then `≅ T` (`SPFPFKasch.nonempty_linearEquiv_of_smul_ne_zero`),
so it suffices that every `εᵢ` is good.  Let `f` be the sum of the good `εᵢ`.
1. *`f R` is a faithful right module.*  `A = {a | f R a = 0}` is a left ideal; if nonzero, the
   essential left socle gives a minimal left ideal `T ≤ A`.  For `t ∈ T`, good `εⱼ` have
   `εⱼ t = εⱼ f t = 0` and bad `εⱼ` kill `T` by definition, so `t = ∑ εⱼ t = 0`.
2. *Right FPF* (the cyclic test `FPFSocle.exists_one_eq_sum` in `Rᵐᵒᵖ`, applied to
   `f R ≅ R / (1 - f) R`): `1 = ∑ₖ yₖ f xₖ`.
3. For a bad `εᵢ`, `εᵢ = ∑ₖ ∑_{j good} εᵢ yₖ εⱼ xₖ εᵢ`, so some `c = εᵢ y εⱼ x εᵢ ∉ J`, hence `c`
   has an inverse `b` in `εᵢ R εᵢ`.  Then `d = εⱼ x b y εⱼ ∉ J` (else `c = c b c = εᵢ y d x εᵢ ∈ J`),
   so `z d = εⱼ` for some `z`; with `εⱼ t ≠ 0` (`t` in a minimal left ideal `T`),
   `εᵢ (b y εⱼ t) ≠ 0`, i.e. `εᵢ` is good after all.

This avoids Krull–Schmidt: the corner computation in step 3 is the exchange step for the local
modules `εᵢ R`.
-/

namespace SPFPFKaschCross

open MulOpposite

variable {R : Type u} [Ring R]

/-- `εⱼ` times the sum of a subfamily of a complete orthogonal family. -/
theorem mul_sum_filter {n : ℕ} {ε : Fin n → R} (hc : CompleteOrthogonalIdempotents ε)
    (s : Finset (Fin n)) (j : Fin n) :
    ε j * ∑ k ∈ s, ε k = if j ∈ s then ε j else 0 := by
  classical
  rw [Finset.mul_sum]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun k _ hkj => hc.ortho (Ne.symm hkj)) (fun h => absurd hj h),
      (hc.idem j).eq]
  · exact Finset.sum_eq_zero fun k hk => hc.ortho fun h => hj (h ▸ hk)

/-- **T_100995, left-handed core**: a semiperfect, right FPF ring with essential left socle is left
Kasch. -/
theorem P_81_left_of_P_25_of_P_79_right_of_P_101 (h25 : P_25 R) (hFPF : P_79.{u}.right R)
    (h101 : P_101.left R) : P_81.left R := by
  classical
  obtain ⟨n, ε, hc, hloc⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  let Q : Fin n → Prop := fun i => ∃ T : Ideal R, IsSimpleModule R T ∧ ∃ t ∈ T, ε i * t ≠ 0
  have key : ∀ i, Q i := by
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    set s := Finset.univ.filter Q with hs
    set f : R := ∑ k ∈ s, ε k with hf
    have hεf : ∀ j, ε j * f = if Q j then ε j else 0 := fun j => by
      rw [hf, mul_sum_filter hc]; simp [hs]
    have hff : f * f = f := by
      rw [hf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hf, hεf]; simp [(Finset.mem_filter.mp hj).2]
    -- step 1: `f R` is faithful
    have hfaith : ∀ a : R, (∀ r, f * r * a = 0) → a = 0 := by
      intro a ha
      by_contra ha0
      let A : Ideal R :=
        { carrier := {a | ∀ r, f * r * a = 0}
          add_mem' := fun {x y} hx hy r => by
            change ∀ r, f * r * x = 0 at hx; change ∀ r, f * r * y = 0 at hy
            change f * r * (x + y) = 0; rw [mul_add, hx r, hy r, add_zero]
          zero_mem' := fun r => mul_zero _
          smul_mem' := fun c x hx r => by
            change ∀ r, f * r * x = 0 at hx; change f * r * (c * x) = 0
            rw [← mul_assoc, mul_assoc f r c, hx (r * c)] }
      have hA : A ≠ ⊥ := fun h => ha0 <| by
        have : a ∈ A := ha
        rw [h] at this
        exact (Submodule.mem_bot R).mp this
      have h0 := h101 A hA
      have : IsSemisimpleModule R ↥(Ring.socle R ⊓ A) :=
        IsSemisimpleModule.of_injective (Submodule.inclusion inf_le_left)
          (Submodule.inclusion_injective _)
      rcases IsSemisimpleModule.eq_bot_or_exists_simple_le (Ring.socle R ⊓ A) with h' | ⟨T, hTle, hTs⟩
      · exact h0 h'
      · have := IsSimpleModule.nontrivial R T
        obtain ⟨⟨t, ht⟩, ht0⟩ := exists_ne (0 : T)
        have htA : ∀ r, f * r * t = 0 := (hTle.trans inf_le_right) ht
        apply ht0
        apply Subtype.ext
        change t = 0
        rw [← one_mul t, ← hc.complete, Finset.sum_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : Q j
        · have : ε j * f = ε j := by rw [hεf]; simp [hj]
          rw [← this, mul_assoc, ← one_mul t, ← mul_assoc f, htA 1, mul_zero]
        · simp only [Q, not_exists, not_and, not_not] at hj
          exact hj T hTs t ht
    -- step 2: the right FPF test on `f R ≅ R / (1 - f) R`
    obtain ⟨m, x, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum (R := Rᵐᵒᵖ) hFPF
      (Ideal.span {op (1 - f)}) (fun x hx => by
        apply unop_injective
        rw [unop_zero]
        apply hfaith
        intro r
        obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp (hx (op r))
        have h2 : (1 - f) * unop c = r * unop x := by
          have := congrArg unop hc'
          simpa using this
        rw [mul_assoc, ← h2, ← mul_assoc, mul_sub, mul_one, hff, sub_self, zero_mul])
    have hyf : ∀ k, unop (y k) * f = unop (y k) := by
      intro k
      have h := congrArg unop (hy k _ (Ideal.mem_span_singleton_self _))
      simp only [unop_mul, unop_op, unop_zero, mul_sub, mul_one] at h
      exact (sub_eq_zero.mp h).symm
    have hsum' : ∑ k, unop (y k) * unop (x k) = 1 := by
      have := congrArg unop hsum
      simpa using this
    -- step 3: a bad `εᵢ` is good after all
    have hei := hc.idem i
    have hexp : ε i = ∑ k, ∑ j ∈ s,
        ε i * unop (y k) * ε j * unop (x k) * ε i := by
      calc ε i = ε i * (∑ k, unop (y k) * f * unop (x k)) * ε i := by
            simp_rw [hyf, hsum', mul_one, hei.eq]
        _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hf, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          noncomm_ring
    obtain ⟨k, j, hjs, hcJ⟩ : ∃ k, ∃ j ∈ s,
        ε i * unop (y k) * ε j * unop (x k) * ε i ∉ Ring.jacobson R := by
      by_contra hall
      push Not at hall
      apply (hloc i).not_mem_jacobson
      rw [hexp]
      exact Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun j hj => hall k j hj
    have hQj : Q j := (Finset.mem_filter.mp hjs).2
    have hej := hc.idem j
    set Y := unop (y k)
    set X := unop (x k)
    set c := ε i * Y * ε j * X * ε i with hc_def
    have hcl : ε i * c = c := by simp only [hc_def, ← mul_assoc, hei.eq]
    have hcr : c * ε i = c := by simp only [hc_def, mul_assoc, hei.eq]
    obtain ⟨b, hbl, hbr, hcb, hbc⟩ := ((hloc i).mem_jacobson_or_isUnit c hcl hcr).resolve_left hcJ
    set d := ε j * X * b * Y * ε j with hd_def
    have hdl : ε j * d = d := by simp only [hd_def, ← mul_assoc, hej.eq]
    have hdr : d * ε j = d := by simp only [hd_def, mul_assoc, hej.eq]
    rcases (hloc j).mem_jacobson_or_isUnit d hdl hdr with hdJ | ⟨z, -, -, -, hzd⟩
    · apply hcJ
      have hcbc : c * b * c = ε i * Y * d * X * ε i := by
        have h1 : c * b * c = ε i * Y * (ε j * X * (ε i * b * ε i) * Y * ε j) * X * ε i := by
          simp only [hc_def, mul_assoc]
        rw [h1, hbl, hbr, hd_def]
      have : c = c * b * c := by rw [hcb, hcl]
      rw [this, hcbc]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hdJ))
    · obtain ⟨T, hTs, t, ht, htj⟩ := hQj
      refine hi ⟨T, hTs, b * Y * ε j * t, T.smul_mem _ ht, fun h0 => htj ?_⟩
      calc ε j * t = z * d * t := by rw [hzd]
        _ = z * ε j * X * (ε i * b) * Y * ε j * t := by rw [hbl, hd_def]; simp only [mul_assoc]
        _ = z * ε j * X * (ε i * (b * Y * ε j * t)) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
  -- every simple module is isomorphic to a minimal left ideal
  intro M _ _ hM
  have := IsSimpleModule.nontrivial R M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨j, hj⟩ := SPFPFKasch.exists_smul_ne_zero hc hm
  obtain ⟨T, hTs, t, ht, htj⟩ := key j
  refine ⟨T, hTs, SPFPFKasch.nonempty_linearEquiv_of_smul_ne_zero (hloc j) hj
    (n := (⟨t, ht⟩ : T)) fun h => htj ?_⟩
  simpa using congrArg Subtype.val h

end SPFPFKaschCross

variable {R : Type u} [Ring R]

/-- **T_100995, mirror** (side codes `3 ∧ 0 ∧ 2 ⟹ 2`): *right FPF ∧ semiperfect ∧ essential left
socle ⟹ left Kasch*. -/
theorem T_100995_left : P_79.{u}.right R ∧ P_25 R ∧ P_101.left R → P_81.left R :=
  fun ⟨h79, h25, h101⟩ => SPFPFKaschCross.P_81_left_of_P_25_of_P_79_right_of_P_101 h25 h79 h101

/-- **T_100995** (`2:79 ∧ 0:25 ∧ 3:101 ⟹ 3:81`): *left FPF ∧ semiperfect ∧ essential right socle ⟹
right Kasch*. -/
@[dart_ring_theorem]
theorem T_100995 : P_79.{u}.left R ∧ P_25 R ∧ P_101.right R → P_81.right R :=
  fun ⟨h79, h25, h101⟩ => SPFPFKaschCross.P_81_left_of_P_25_of_P_79_right_of_P_101 (R := Rᵐᵒᵖ)
    (P_25.symmetric h25) (RingProperty.right_op_of_left R h79) h101

end DartLean
