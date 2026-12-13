module

public import DartLean.Slop.Divisibility.CompactChainOreBasic
public import DartLean.Slop.ChainConditions.GoldieQuotientHelpers
public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.RingTheorems.T_520

@[expose] public section

/-! # Ore equations after division in the denominator ideal

The quotient by the nonregular elements is a domain. Its finite right uniform
dimension gives common multiples there, and division in the denominator ideal
absorbs the error on lifting the resulting equation.
-/

namespace DartLean.CompactChainOre

open MulOpposite OreLocalization

theorem rightOre_of_left_division {L : Type*} [Ring L] [Nontrivial L]
    [OreSet (nonZeroDivisors L)] [IsLocalRing (OreLocalization (nonZeroDivisors L) L)]
    (hLC : P_170.right L)
    (hdiv : ∀ (s : nonZeroDivisors L) {p : L}, p ∈ denominatorIdeal →
      ∃ b ∈ denominatorIdeal, (s : L) * b = p) : P_94.right L := by
  let I : Ideal Lᵐᵒᵖ := PIROre.opIdeal (denominatorIdeal (L := L))
  have : I.IsTwoSided := inferInstanceAs (PIROre.opIdeal (denominatorIdeal (L := L))).IsTwoSided
  let A := Lᵐᵒᵖ ⧸ I
  let π : Lᵐᵒᵖ →+* A := Ideal.Quotient.mk I
  have zero_iff (a : Lᵐᵒᵖ) : π a = 0 ↔ a.unop ∈ denominatorIdeal := by
    change (Ideal.Quotient.mk I a = 0) ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact PIROre.mem_opIdeal
  have nonzero_iff (a : Lᵐᵒᵖ) : π a ≠ 0 ↔ a ∈ nonZeroDivisors Lᵐᵒᵖ := by
    rw [ne_eq, zero_iff, mem_denominatorIdeal_iff, not_not, unop_mem_nonZeroDivisors_iff]
  have cancel_right {x y : A} (hxy : x * y = 0) (hy : y ≠ 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    change π a * π b = 0 at hxy
    by_contra hx
    have hab := (nonZeroDivisors Lᵐᵒᵖ).mul_mem
      ((nonzero_iff a).mp hx) ((nonzero_iff b).mp hy)
    exact (nonzero_iff (a * b)).mpr hab ((map_mul π a b).trans hxy)
  have hdim : HasFiniteUniformDimension A A := T_520 (IsLinearlyCompact.quotient hLC I)
  apply PIROre.P_94_left_of_forall_exists
  intro a s hs
  have hsπ : π s ≠ 0 := (nonzero_iff s).mpr hs
  have lift_ore {t b : Lᵐᵒᵖ} (ht : t ∈ nonZeroDivisors Lᵐᵒᵖ)
      (hm : π t * π a = π b * π s) :
      ∃ t' ∈ nonZeroDivisors Lᵐᵒᵖ, ∃ b', t' * a = b' * s := by
    have hzero : π (t * a - b * s) = 0 := by rw [map_sub, map_mul, map_mul, hm, sub_self]
    obtain ⟨c, -, hc⟩ := hdiv ⟨s.unop, unop_mem_nonZeroDivisors_iff.mpr hs⟩
      ((zero_iff _).mp hzero)
    have hc' : op c * s = t * a - b * s := by
      apply unop_injective
      exact hc
    exact ⟨t, ht, b + op c, by rw [add_mul, hc']; abel⟩
  by_cases haπ : π a = 0
  · refine lift_ore (t := 1) (b := 0) (one_mem _) ?_
    simp [haπ]
  let f : A →ₗ[A] A := LinearMap.mulRight A (π s)
  have hf : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    have hh : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact cancel_right hh hsπ
  have he := GoldieQuotientHelpers.isEssential_range_of_injective hdim hf
  obtain ⟨t, ht, b, hb⟩ := exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr he)
    (Submodule.mem_top : π a ∈ (⊤ : Submodule A A)) haπ
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := I) t
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := I) b
  change π x = t at hx
  change π y = b at hy
  refine lift_ore (b := y) ((nonzero_iff x).mp ?_) ?_
  · intro h
    apply ht
    rw [← hx]
    change π x * π a = 0
    rw [h, zero_mul]
  · rw [hx, hy]
    exact hb.symm

end DartLean.CompactChainOre
