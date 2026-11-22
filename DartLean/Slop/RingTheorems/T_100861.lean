module

public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.Distributive.BezoutSerial
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_100861` — left Bezout ∧ semiperfect ∧ nil radical ∧ essential left socle ⟹ right Kasch

**Citation.**  None: this project's own proof (no source found for the statement; the structure
theorem it rests on, a semiperfect left Bezout ring is left serial, is Wisbauer 56.3, `T_100836`).

**Proof.**  Fix a complete orthogonal family `c₁, …, cₙ` of local idempotents (semiperfect).

1. *`soc(_R R) · J = 0`.*  Let `R k` be a minimal left ideal and `j ∈ J` with `k j ≠ 0`.  Some
   `k cᵢ j ≠ 0`; replacing `k` by `k cᵢ` (again minimal) we may assume `k ∈ R f`, `f = cᵢ`.  Some
   `k j g ≠ 0` with `g = c_l`; put `y = f j g ∈ f J g`, so `k y ≠ 0`.  By the block condition of a
   semilocal left Bezout ring (`PIRBlocks.blockCond_of_isBezout`: `f R g ⊆ J ⟹ f R g = 0`) and
   `y ≠ 0`, `f ≅ g`: `a u = f`, `u a = g` with `a ∈ f R g`, `u ∈ g R f`.  Then `z = y u ∈ f J f` and
   `k z ≠ 0` (`k z a = k y`).  `R f` is uniserial (`BezoutSerial.chain_of_le_span`, Wisbauer 56.3),
   so the minimal left ideals `R k`, `R k z ⊆ R f` coincide: `k = w k z`, hence `k = wᵐ k zᵐ = 0`
   as `z ∈ J` is nilpotent.  So `k J = 0` for every minimal `R k`, and `soc(_R R) ⊆ l(J)`.
2. *Right Kasch.*  A maximal right ideal `T` contains `(1 - e) R` with `e T ⊆ J` for a local
   idempotent `e`.  The essential left socle gives `0 ≠ x ∈ soc(_R R) ∩ R e`, and then
   `x T = x e T ⊆ x J = 0`, so `T` has a nonzero left annihilator.
-/

namespace BezoutKasch

open PIRSerial ContKasch

variable {R : Type u} [Ring R]

/-- If `x f = x` then `R x ≤ R f`. -/
theorem span_le_span_of_mul_eq {x f : R} (h : x * f = x) : Ideal.span {x} ≤ Ideal.span {f} := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_span_singleton'.mpr ⟨x, h⟩

variable [IsBezout R] [IsArtinianRing (R ⧸ Ring.jacobson R)]

/-- **Step 1**: in a semilocal left Bezout ring with a complete family of local idempotents and
nil Jacobson radical, every minimal left ideal `R k` satisfies `k J = 0`. -/
theorem mul_eq_zero_of_isMinElt {n : ℕ} {c : Fin n → R} (hc : CompleteOrthogonalIdempotents c)
    (hcl : ∀ i, IsLocalIdempotent (c i)) (h22 : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    {k : R} (hk : IsMinElt k) {j : R} (hj : j ∈ Ring.jacobson R) : k * j = 0 := by
  by_contra hkj
  have hB : BlockCond R := PIRBlocks.blockCond_of_isBezout
  have hmax : ∀ i, (topKernel R (c i)).IsMaximal := fun i =>
    isMaximal_topKernel_of_isLocalIdempotent (hcl i)
  have hfin := length_ne_top_of_completeOrthogonalIdempotents hc hmax
  -- move `k` into a local column `R f`
  obtain ⟨i, hi⟩ : ∃ i, k * c i * j ≠ 0 := by
    by_contra h
    push Not at h
    apply hkj
    rw [show k * j = ∑ i, k * c i * j by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hc.complete, mul_one]]
    exact Finset.sum_eq_zero fun i _ => h i
  set f := c i with hfdef
  have hf : IsLocalIdempotent f := hcl i
  set k' := k * f with hk'def
  have hk'0 : k' ≠ 0 := fun h => hi (by rw [h, zero_mul])
  have hk' : IsMinElt k' := hk.mul_right hk'0
  have hk'f : k' * f = k' := by rw [hk'def, mul_assoc, hf.isIdempotentElem.eq]
  -- a local `g` with `k' j g ≠ 0`
  obtain ⟨l, hl⟩ : ∃ l, k' * j * c l ≠ 0 := by
    by_contra h
    push Not at h
    apply hi
    rw [show k * c i * j = ∑ l, k' * j * c l by
      rw [← Finset.mul_sum, hc.complete, mul_one]]
    exact Finset.sum_eq_zero fun l _ => h l
  set g := c l with hgdef
  have hg : IsLocalIdempotent g := hcl l
  set y := f * j * g with hydef
  have hyJ : y ∈ Ring.jacobson R :=
    (Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left _ hj)
  have hk'y : k' * y = k' * j * g := by
    rw [hydef, ← mul_assoc, ← mul_assoc, hk'f]
  have hyg : y * g = y := by rw [hydef, mul_assoc, hg.isIdempotentElem.eq]
  rcases dichotomy hB hf hg with h0 | ⟨a, u, -, -, -, huf, -, hua⟩
  · exact hl (by rw [← hk'y, hydef, h0 j, mul_zero])
  -- `z = y u ∈ f J f` with `k' z ≠ 0`
  set z := y * u with hzdef
  have hzJ : z ∈ Ring.jacobson R := (Ring.jacobson R).mul_mem_right _ hyJ
  have hzf : z * f = z := by rw [hzdef, mul_assoc, huf]
  have hk'z : k' * z ≠ 0 := by
    intro h
    apply hl
    rw [← hk'y, ← hyg, ← hua]
    calc k' * (y * (u * a)) = k' * z * a := by rw [hzdef]; simp only [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  -- uniseriality of `R f`: `k' ∈ R k' z`
  obtain ⟨w, hw⟩ : ∃ w, w * (k' * z) = k' := by
    rcases BezoutSerial.chain_of_le_span hfin hf.isIdempotentElem (hmax i) _ _
        (span_le_span_of_mul_eq hk'f)
        (span_le_span_of_mul_eq (show k' * z * f = k' * z by rw [mul_assoc, hzf])) with h | h
    · exact Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self k'))
    · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (h (Ideal.mem_span_singleton_self (k' * z)))
      obtain ⟨v, hv⟩ := hk'.2 t (by rw [ht]; exact hk'z)
      exact ⟨v, by rw [← ht]; exact hv⟩
  have hpow : ∀ m : ℕ, k' = w ^ m * k' * z ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc k' = w ^ m * k' * z ^ m := ih
        _ = w ^ m * (w * (k' * z)) * z ^ m := by rw [hw]
        _ = w ^ (m + 1) * k' * z ^ (m + 1) := by
          rw [pow_succ, pow_succ']; simp only [mul_assoc]
  obtain ⟨m, hm⟩ := h22 z hzJ
  exact hk'0 (by rw [hpow m, hm, mul_zero])

/-- **`soc(_R R) · J = 0`** under the hypotheses of `mul_eq_zero_of_isMinElt`. -/
theorem socle_mul_jacobson {n : ℕ} {c : Fin n → R} (hc : CompleteOrthogonalIdempotents c)
    (hcl : ∀ i, IsLocalIdempotent (c i)) (h22 : ∀ x ∈ Ring.jacobson R, IsNilpotent x)
    {x j : R} (hx : x ∈ Ring.socle R) (hj : j ∈ Ring.jacobson R) : x * j = 0 := by
  have hle : Ring.socle R ≤ LinearMap.ker (LinearMap.toSpanSingleton R R j) := by
    rw [Ring.socle_def]
    refine sSup_le fun p hp s hs => ?_
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    by_cases hs0 : s = 0
    · rw [hs0, zero_mul]
    · exact mul_eq_zero_of_isMinElt hc hcl h22
        (isMinElt_of_isAtom (isSimpleModule_iff_isAtom.mp hp) hs hs0) hj
  simpa using hle hx

end BezoutKasch

variable {R : Type u} [Ring R]

/-- **T_100861** (`LOG.yaml`, DaRT side codes `2:67 ∧ 0:25 ∧ 0:22 ∧ 2:101 ⟹ 3:81`): *left Bezout ∧
semiperfect ∧ nil radical ∧ essential left socle ⟹ right Kasch*. -/
@[dart_ring_theorem]
theorem T_100861 : P_67.left R ∧ P_25 R ∧ P_22 R ∧ P_101.left R → P_81.right R := by
  rintro ⟨h67, h25, h22, hsoc⟩
  have : IsBezout R := h67
  have : IsArtinianRing (R ⧸ Ring.jacobson R) := h25.1
  have hR := ContKasch.isSemiperfectRing_of_P_25 h25
  obtain ⟨n, c, hc, hcl⟩ := DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 h25
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) fun T hT => ?_
  obtain ⟨ε, hε, hε0, h1ε, hJ⟩ := (isSemiperfectRing_op hR).exists_idempotent_of_isMaximal hT
  set e := ε.unop with he
  have hei : IsIdempotentElem e := by
    change ε.unop * ε.unop = ε.unop
    rw [← unop_mul, hε.eq]
  have he0 : e ≠ 0 := fun h0 => hε0 (by rw [← op_unop ε, ← he, h0, op_zero])
  have hne := hsoc (Ideal.span {e}) (fun h0 => he0 (Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨x, ⟨hxs, hxe⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxe' : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hxe
  refine ⟨op x, fun h0 => hx0 (op_injective (h0.trans op_zero.symm)), fun t ht => ?_⟩
  have htε : t * ε ∈ T := by
    rw [show t * ε = t - t * (1 - ε) by noncomm_ring]
    exact T.sub_mem ht (T.mul_mem_left t h1ε)
  have hJt : e * t.unop ∈ Ring.jacobson R :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa [he] using hJ t htε)
  apply unop_injective
  rw [unop_mul, unop_op, unop_zero, ← hxe', mul_assoc]
  exact BezoutKasch.socle_mul_jacobson hc hcl h22 hxs hJt

/-- The mirror of `T_100861`: *right Bezout ∧ semiperfect ∧ nil radical ∧ essential right socle ⟹
left Kasch*. -/
theorem T_100861_right : P_67.right R ∧ P_25 R ∧ P_22 R ∧ P_101.right R → P_81.left R :=
  fun ⟨h67, h25, h22, hsoc⟩ =>
    (RingProperty.left_iff_right_op R).mpr
      (T_100861 (R := Rᵐᵒᵖ) ⟨h67, P_25.symmetric h25, P_22.symmetric h22, hsoc⟩)

end DartLean
