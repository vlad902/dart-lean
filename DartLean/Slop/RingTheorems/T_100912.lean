module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100912` — reversible ∧ distributive (R) ∧ ACCP (L) ⟹ finite uniform dimension (R)

**Proof** (stated for the right-handed form; the Lean core below is its mirror).  Let `R` be
reversible (`ab = 0 ⟹ ba = 0`) with distributive lattice of right ideals and ACC on principal left
ideals, and suppose `R_R` contains an independent family of nonzero right ideals `I₀, I₁, …`.
Pick `0 ≠ aᵢ ∈ Iᵢ`, put `s_k = a₀ + ⋯ + a_{k-1}` and `y = a_k`, so `s_kR ∩ yR = 0`.
1. Since `s_k ∈ s_{k+1}R + yR`, distributivity gives
   `s_k ∈ (s_kR ∩ s_{k+1}R) + (s_kR ∩ yR) = s_kR ∩ s_{k+1}R`, so `s_k = s_{k+1}r`; then
   `yr = s_k − s_k r ∈ s_kR ∩ yR = 0`, so `yr = 0` and `s_k r = s_k` (Tuganbaev, *Semidistributive
   Modules and Rings*, Kluwer 1998, Lemma 5.13(1)).
2. Reversibility turns `s_k(1 − r) = 0` and `yr = 0` into `rs_k = s_k` and `ry = 0`, so
   `rs_{k+1} = s_k`: `Rs_k ⊆ Rs_{k+1}`.
3. If `s_{k+1} = cs_k` then `y = (c − 1)s_k`, and `0 = yr = (c − 1)s_k r = (c − 1)s_k = y`.
So `Rs₀ ⊊ Rs₁ ⊊ ⋯`, contradicting ACCP (L).

Only step 1 is in the literature; the rule as a whole is this project's own argument.
-/

namespace ReversibleDistributiveACCP

variable {A : Type u} [Ring A]

/-- **Core (left-handed mirror).** In a reversible ring with distributive lattice of *left*
ideals, an independent family `f : ℕ → Submodule A A` of nonzero left ideals yields a sequence
`s` whose principal *right* ideals strictly increase: `s k ∈ s (k+1) A` but `s (k+1) ∉ s k A`. -/
theorem exists_strict_chain (h35 : P_35 A) (h104 : P_104.left A) {f : ℕ → Submodule A A}
    (hne : ∀ n, f n ≠ ⊥) (hind : iSupIndep f) :
    ∃ s : ℕ → A, ∀ k, (∃ c, s k = s (k + 1) * c) ∧ ¬ ∃ c, s (k + 1) = s k * c := by
  choose a ha hane using fun n => Submodule.exists_mem_ne_zero_of_ne_bot (hne n)
  refine ⟨fun k => ∑ i ∈ Finset.range k, a i, fun k => ?_⟩
  set sk : A := ∑ i ∈ Finset.range k, a i with hsk
  set y : A := a k with hy
  have hsucc : ∑ i ∈ Finset.range (k + 1), a i = sk + y := Finset.sum_range_succ _ _
  change (∃ c, sk = (∑ i ∈ Finset.range (k + 1), a i) * c) ∧
    ¬ ∃ c, (∑ i ∈ Finset.range (k + 1), a i) = sk * c
  rw [hsucc]
  -- `A sk ⊓ A y = 0`.
  have hdisj : Disjoint (Ideal.span {sk}) (Ideal.span {y}) := by
    have h1 : Ideal.span {sk} ≤ ⨆ j, ⨆ (_ : j ≠ k), f j := by
      rw [Ideal.span_singleton_le_iff_mem]
      refine Submodule.sum_mem _ fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_range.mp hi).ne
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hik (ha i))
    have h2 : Ideal.span {y} ≤ f k := (Ideal.span_singleton_le_iff_mem _).mpr (ha k)
    exact ((hind k).mono_left h2).mono_right h1 |>.symm
  have hzero : ∀ x, x ∈ Ideal.span {sk} → x ∈ Ideal.span {y} → x = 0 := fun x h1 h2 =>
    (Submodule.disjoint_def.mp hdisj) x h1 h2
  -- Step 1: `sk = r (sk + y)` with `r y = 0`, `r sk = sk`.
  have hmem : sk ∈ Ideal.span {sk} ⊓ (Ideal.span {sk + y} ⊔ Ideal.span {y}) := by
    refine ⟨Ideal.mem_span_singleton_self _, ?_⟩
    have h' : (sk + y) + (-1 : A) * y ∈ Ideal.span {sk + y} ⊔ Ideal.span {y} :=
      Submodule.add_mem_sup (Ideal.mem_span_singleton_self _)
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    rwa [neg_one_mul, add_neg_cancel_right] at h'
  rw [h104, hdisj.eq_bot, sup_bot_eq] at hmem
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem.2
  have hry : r * y = 0 := by
    refine hzero _ ?_ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have : r * y = sk - r * sk := by
      have h := hr
      rw [mul_add] at h
      exact eq_sub_of_add_eq' h
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self _)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hrs : r * sk = sk := by
    have : r * (sk + y) = r * sk + r * y := mul_add _ _ _
    rw [hr, hry, add_zero] at this
    exact this.symm
  -- Step 2: reversibility.
  have hsr : sk * r = sk := by
    have h0 : (1 - r) * sk = 0 := by rw [sub_mul, one_mul, hrs, sub_self]
    have := h35 _ _ h0
    rw [mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  have hyr : y * r = 0 := h35 _ _ hry
  refine ⟨⟨r, ?_⟩, ?_⟩
  · rw [add_mul, hsr, hyr, add_zero]
  -- Step 3: strictness.
  · rintro ⟨c, hc⟩
    have hyc : y = sk * c - sk := by rw [← hc]; abel
    apply hane k
    change y = 0
    have : r * y = y := by
      rw [hyc, mul_sub, ← mul_assoc, hrs]
    rw [← this, hry]

/-- ACC on principal right ideals (= `P_88` of `Aᵐᵒᵖ`) forbids a strictly increasing chain
`s 0 A ⊊ s 1 A ⊊ ⋯` of principal right ideals. -/
theorem not_exists_strict_chain (h88 : P_88.right A) :
    ¬ ∃ s : ℕ → A, ∀ k, (∃ c, s k = s (k + 1) * c) ∧ ¬ ∃ c, s (k + 1) = s k * c := by
  rintro ⟨s, hs⟩
  let I : ℕ → {I : Ideal Aᵐᵒᵖ // I.IsPrincipal} := fun k =>
    ⟨Ideal.span {MulOpposite.op (s k)}, ⟨MulOpposite.op (s k), rfl⟩⟩
  have hwf : WellFounded (fun x y : {I : Ideal Aᵐᵒᵖ // I.IsPrincipal} => y < x) := h88
  obtain ⟨k, hk⟩ := hwf.not_rel_apply_succ I
  apply hk
  obtain ⟨⟨c, hc⟩, hnc⟩ := hs k
  refine lt_of_le_of_ne (Subtype.mk_le_mk.mpr ?_) fun heq => hnc ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨MulOpposite.op c, by rw [hc]; rfl⟩
  · have hmem : MulOpposite.op (s (k + 1)) ∈ (I k).val := by
      rw [heq]; exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c.unop, congrArg MulOpposite.unop hc.symm⟩

end ReversibleDistributiveACCP

variable {R : Type u} [Ring R]

open ReversibleDistributiveACCP in
/-- **T_100912, left-handed mirror** (side codes `0:35 ∧ 2:104 ∧ 3:88 ⟹ 2:85`): a reversible ring with
distributive left ideals and ACC on principal right ideals has finite left uniform dimension. -/
theorem T_100912_left : P_35 R ∧ P_104.left R ∧ P_88.right R → P_85.left R := by
  rintro ⟨h35, h104, h88⟩ ⟨f, hne, hind⟩
  exact not_exists_strict_chain h88 (exists_strict_chain h35 h104 hne hind)

/-- **T_100912** (matching `T_100912/LOG.yaml`, side codes `0:35 ∧ 3:104 ∧ 2:88 ⟹ 3:85`):
*reversible ∧ right distributive ∧ left ACCP ⟹ finite right uniform dimension.* -/
@[dart_ring_theorem]
theorem T_100912 : P_35 R ∧ P_104.right R ∧ P_88.left R → P_85.right R := by
  rintro ⟨h35, h104, h88⟩
  exact T_100912_left (R := Rᵐᵒᵖ)
    ⟨(P_35.symmetric_iff R).mp h35, h104, (RingProperty.left_iff_right_op R).mp h88⟩

end DartLean
