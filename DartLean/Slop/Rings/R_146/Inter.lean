module

public import DartLean.Slop.Rings.R_146.P_167
public import DartLean.Slop.CommutativeAlgebra.SquareRootDomains
public import DartLean.Slop.RingTheorems.T_100336

@[expose] public section

/-!
# `RING_000146`: the reduced quotient `S = V₁ ∩ V₂` and the nil ideal `P`

Shared facts for the cells of Facchini's torch ring `R = T ⧸ I` (A. Facchini, *On the structure
of torch rings*, Rocky Mountain J. Math. **13** (1983) 423–428, §1):

* `R_146.isFractionRing` — `F = Frac S` (Gilmer's denominators, `R_146.Pair.exists_denom`), so
  `Frac S` is algebraically closed;
* `R_146.P_112`, `R_146.P_138`, `R_146.P_139` — `S` is a Bézout (hence Prüfer) domain, N-2 (its
  fraction field is algebraically closed and it is integrally closed) and therefore universally
  Japanese (Lyu's theorem, `T_100336`);
* `R_146.ker_piS_le_nilradical` — the kernel `P` of `R ↠ S` is square-zero;
* `R_146.nu_one_mem` — every nonzero ideal of `R` contains `ν(1) = (0, 1)`.
-/

namespace DartLean

namespace R_146

open R_146 R_146.Torch R_146.Pair R_146

variable (prm : R_146.Param)

/-- `F` is the fraction field of `S = V₁ ∩ V₂`. -/
instance isFractionRing : IsFractionRing (R_146.S prm) F₂tbar := by
  have hV := prm.ne_top₁
  have hW := prm.ne_top₂
  have h := sumTop prm
  refine IsFractionRing.of_field (R_146.S prm) F₂tbar fun x => ?_
  have key : ∀ y : F₂tbar, prm.V₁.valuation y ≤ 1 →
      ∃ s : R_146.S prm, (s : F₂tbar) ≠ 0 ∧ s * y ∈ R_146.S prm := by
    intro y hy
    obtain ⟨s, hs1, hs2, hsy⟩ := exists_denom hV hW h hy
    have hsS : s ∈ R_146.S prm :=
      ⟨(prm.V₁.valuation_le_one_iff _).1 hs1.le, (prm.V₂.valuation_le_one_iff _).1 hs2⟩
    refine ⟨⟨s, hsS⟩, coe_ne_zero_of_val_eq_one hs1, ?_, (prm.V₂.valuation_le_one_iff _).1 hsy⟩
    refine (prm.V₁.valuation_le_one_iff _).1 ?_
    rw [map_mul, hs1, one_mul]; exact hy
  rcases le_total (prm.V₁.valuation x) 1 with hx | hx
  · obtain ⟨s, hs0, hsx⟩ := key x hx
    refine ⟨⟨_, hsx⟩, s, ?_⟩
    change x = s * x / s
    rw [mul_div_cancel_left₀ _ hs0]
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, 1, by simp⟩
    have hxi : prm.V₁.valuation x⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx
    obtain ⟨s, hs0, hsx⟩ := key x⁻¹ hxi
    refine ⟨s, ⟨_, hsx⟩, ?_⟩
    change x = s / (s * x⁻¹)
    field_simp

/-- The fraction field of `S` is algebraically closed. -/
instance fractionRing_isAlgClosed : IsAlgClosed (FractionRing (R_146.S prm)) :=
  IsAlgClosed.of_ringEquiv (k := F₂tbar) (FractionRing (R_146.S prm))
    (IsLocalization.algEquiv (nonZeroDivisors (R_146.S prm)) (FractionRing (R_146.S prm))
      F₂tbar).toRingEquiv.symm

/-- `S` is a Prüfer domain (it is Bézout). -/
theorem P_112 : P_112 (R_146.S prm) := SqDomain.P_112_of_isBezout _

/-- `S` is N-2. -/
theorem P_138 : P_138 (R_146.S prm) := SqDomain.P_138_of_isAlgClosed _

/-- `S` is universally Japanese (Lyu: an N-2 Prüfer domain is universally Japanese). -/
theorem P_139 : P_139 (R_146.S prm) := (T_100336.mp ⟨P_138 prm, P_112 prm⟩).1

/-- The kernel of `R ↠ S` is nil (it squares to zero). -/
theorem ker_piS_le_nilradical :
    RingHom.ker (piS (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)) ≤
      nilradical (TR prm) := fun r hr =>
  ⟨2, by rw [pow_two]; exact mul_self_eq_zero_of_mem_P hr⟩

theorem one_notMem_M : (1 : F₂tbar) ∉ R_146.M prm := by
  rw [R_146.mem_M, map_one]; exact lt_irrefl 1

/-- `ν(1) ≠ 0`. -/
theorem nu_one_ne_zero : nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) 1 ≠ 0 := by
  rw [Ne, nu_eq_zero_iff]; exact one_notMem_M prm

/-- **Every nonzero ideal of `R` contains `ν(1) = (0, 1)`.**  A nonzero element outside `P`
divides all of `P` (`le_span_of_notMem`).  A nonzero `ν(y)` is comparable with `ν(1)`; if
`ν(y) = ν(s²)` (up to `M₁`) then `s` is a unit modulo `M₁ ∩ S`, the maximal ideal `mV` of `S`,
so some `t ∈ S` has `ts ≡ 1`, and `t²y ≡ (ts)² ≡ 1` (characteristic `2`). -/
theorem nu_one_mem (J : Ideal (TR prm)) (hJ : J ≠ ⊥) :
    nu (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2) 1 ∈ J := by
  have hV := prm.ne_top₁
  have hW := prm.ne_top₂
  have h := sumTop prm
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  by_cases haP : a ∈ P (R_146.S prm) (R_146.M prm) (R_146.smul_mem prm) (p := 2)
  · obtain ⟨y, rfl⟩ := mem_P.1 haP
    have hy : y ∉ R_146.M prm := fun hy => ha0 ((nu_eq_zero_iff y).2 hy)
    refine (Ideal.span_singleton_le_iff_mem J).2 haJ ?_
    rcases cycComparable prm y 1 with ⟨s, hs, hsy⟩ | ⟨s, hs, hsy⟩
    · exact mem_span_of_cyc hs hsy
    · -- `y ≡ s²`; invert `s` modulo `mV`
      have hsV : ¬ prm.V₁.valuation s < 1 := by
        intro hlt
        refine hy ?_
        have hs2 : s ^ 2 * 1 ∈ R_146.M prm := by
          rw [R_146.mem_M, mul_one, map_pow]
          exact pow_lt_one₀ zero_le hlt two_ne_zero
        have := (R_146.M prm).sub_mem hs2 hsy
        rwa [sub_sub_cancel] at this
      have hsm : (⟨s, hs⟩ : R_146.S prm) ∉ mV prm.V₁ prm.V₂ := hsV
      obtain ⟨t, i, hi, hti⟩ := (mV_isMaximal hV hW h).exists_inv hsm
      have hi' : prm.V₁.valuation ((t : F₂tbar) * s - 1) < 1 := by
        have : (t : F₂tbar) * s - 1 = -(i : F₂tbar) := by
          have h3 : (t : F₂tbar) * s + i = 1 := congrArg Subtype.val hti
          linear_combination h3
        rw [this, Valuation.map_neg]; exact hi
      refine mem_span_of_cyc t.property ?_
      have hchar : (t : F₂tbar) ^ 2 * y - 1 =
          ((t : F₂tbar) * s - 1) ^ 2 + (t : F₂tbar) ^ 2 * (y - s ^ 2 * 1) := by
        have h2 : (2 : F₂tbar) = 0 := CharTwo.two_eq_zero
        linear_combination ((t : F₂tbar) * s - 1) * h2
      rw [hchar]
      refine (R_146.M prm).add_mem ?_ ?_
      · rw [R_146.mem_M, map_pow]; exact pow_lt_one₀ zero_le hi' two_ne_zero
      · have : y - s ^ 2 * 1 = -(s ^ 2 * 1 - y) := by ring
        rw [this, mul_neg]
        exact (R_146.M prm).neg_mem
          (R_146.smul_mem prm _ (Subring.pow_mem _ t.property 2) _ hsy)
  · exact (Ideal.span_singleton_le_iff_mem J).2 haJ (le_span_of_notMem haP (nu_mem_P 1))

end R_146

end DartLean
