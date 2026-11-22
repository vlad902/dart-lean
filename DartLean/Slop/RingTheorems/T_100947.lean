module

public import DartLean.Slop.RingTheorems.T_100946

@[expose] public section

universe u

namespace DartLean

/-! # `T_100947` — semiprime ∧ right uniserial ∧ left P-injective ⟹ subdirectly irreducible

**Proof.**  Elementary.  No source states this result.  If `R` is not a domain, apply `T_100946`.  If `R` is a domain and `a ≠ 0`, the
map `Ra → R`, `ra ↦ r`, is well defined.  Left principal injectivity (`P_95`) extends it to an
endomorphism of `R` as a left module, i.e. to right multiplication by some `c`, so `ac = 1`.
Every nonzero two-sided ideal then contains `1`, and `(1) = R` is the monolith.

The domain case uses neither semiprimeness nor the chain condition.

**`Nontrivial`** is needed: the zero ring satisfies all three hypotheses, but it is not
subdirectly irreducible. -/

namespace SemiprimeChainSI

variable {R : Type u} [Ring R]

/-- In a domain with `P_95.left`, every nonzero element has a right inverse. -/
theorem exists_mul_eq_one_of_P_95 [IsDomain R] (h95 : P_95.left R) {a : R} (ha : a ≠ 0) :
    ∃ c, a * c = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton R R a) := by
    intro x y hxy
    simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
    exact mul_right_cancel₀ ha hxy
  let e := LinearEquiv.ofInjective _ hinj
  let f : (Ideal.span {a} : Ideal R) →ₗ[R] R :=
    e.symm.toLinearMap ∘ₗ (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range R R a)).toLinearMap
  obtain ⟨g, hg⟩ := h95 a f
  refine ⟨g 1, ?_⟩
  have h1 : g a = 1 := by
    rw [hg a (Ideal.mem_span_singleton_self a)]
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq]
    ext
    simp [e]
  have : g a = a * g 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [← this, h1]

/-- The core of T_100947, stated with the elementwise right chain condition. -/
theorem P_178_of_rc_of_P_95 [Nontrivial R] (hs : P_11 R) (hc : UniserialNoeth.RC R)
    (h95 : P_95.left R) : P_178 R := by
  by_cases hd : IsDomain R
  · refine P_178_of_mem_all one_ne_zero fun J hJ => ?_
    obtain ⟨x, hx, hx0⟩ := DartLean.exists_ne_zero_of_twoSidedIdeal_ne_bot hJ
    obtain ⟨c, hc⟩ := exists_mul_eq_one_of_P_95 h95 hx0
    exact hc ▸ J.mul_mem_right x c hx
  · exact P_178_of_rc hs hc hd

end SemiprimeChainSI

open SemiprimeChainSI

variable {R : Type u} [Ring R]

/-- **T_100947** (matching `T_100947/LOG.yaml`, side codes `0 ∧ 3 ∧ 2 ⟹ 0`). -/
@[dart_ring_theorem]
theorem T_100947 [Nontrivial R] : P_11 R ∧ P_76.right R ∧ P_95.left R → P_178 R :=
  fun ⟨hs, h76, h95⟩ => P_178_of_rc_of_P_95 hs (rc_of_P_76_right h76) h95

/-- **T_100947, mirror** (side codes `0 ∧ 2 ∧ 3 ⟹ 0`): *semiprime ∧ left uniserial ∧ right
principally injective ⟹ subdirectly irreducible*. -/
theorem T_100947_left [Nontrivial R] : P_11 R ∧ P_76.left R ∧ P_95.right R → P_178 R :=
  fun ⟨hs, h76, h95⟩ => (SymmetricRingProperty.symmetric_iff' R P_178).mpr
    (DartLean.T_100947 (R := Rᵐᵒᵖ) ⟨P_11.symmetric hs, (RingProperty.left_iff_right_op R).mp h76,
      (RingProperty.right_iff_left_op R).mp h95⟩)

end DartLean
