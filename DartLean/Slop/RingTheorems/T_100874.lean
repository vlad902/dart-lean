module

public import DartLean.Slop.Distributive.SerialRightACCP
public import DartLean.RingProperties.P_67.Def
public import DartLean.RingProperties.P_24.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100874` — left Bezout ∧ right ACCP ∧ semilocal ⟹ right semi-Noetherian

**Proof.**  Own proof; no literature source is known.  Let `J = J(R)` and `N` a nonzero right ideal.

1. `R ⧸ J` is semisimple (semilocal), so if `N ≠ N J` then `N` has a maximal submodule
   (`N ⧸ N J` is a nonzero semisimple module;
   `SerialRightACCP.exists_maximal_of_not_le_jacobson_smul`).
2. Suppose `N = N J`.  Every `x ∈ N J` is `b c` with `b ∈ N` and `c ∈ J`
   (`exists_eq_mul_of_mem_smul`): for a sum `b₁ c₁ + b₂ c₂`, left Bezout gives
   `R c₁ + R c₂ = R c`, so `c ∈ J` and `cᵢ = tᵢ c`, whence `b₁ c₁ + b₂ c₂ = (b₁ t₁ + b₂ t₂) c`.
3. So every `a ∈ N` is `b c` with `b ∈ N`, `c ∈ J`.  Right ACCP then forces `a = 0`
   (`SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson`: take `a R` maximal, `a R ⊆ b R` gives
   `b = a r = b (c r)`, and `1 - c r` is a unit), contradicting `N ≠ 0`.

Semilocality is used only in step 1 (it suffices that every right `R ⧸ J`-module has zero
radical), and left Bezout only in step 2.
-/

namespace BezoutACCPSemiNoetherian

open MulOpposite

variable {R : Type u} [Ring R]

/-- In a left Bezout ring, every element of `N J` (`N` a right ideal, written as a left ideal of
`Rᵐᵒᵖ`) is a single product `b c` with `b ∈ N` and `c ∈ J(R)`. -/
theorem exists_eq_mul_of_mem_smul [IsBezout R] (N : Ideal Rᵐᵒᵖ) {x : Rᵐᵒᵖ}
    (hx : x ∈ Ring.jacobson Rᵐᵒᵖ • N) :
    ∃ b : R, op b ∈ N ∧ ∃ c ∈ Ring.jacobson R, x.unop = b * c := by
  refine Submodule.smul_induction_on
    (p := fun x => ∃ b : R, op b ∈ N ∧ ∃ c ∈ Ring.jacobson R, x.unop = b * c) hx ?_ ?_
  · intro m hm n hn
    exact ⟨n.unop, by simpa using hn, m.unop,
      TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hm, by simp [smul_eq_mul]⟩
  · rintro x y ⟨b₁, hb₁, c₁, hc₁, hx⟩ ⟨b₂, hb₂, c₂, hc₂, hy⟩
    obtain ⟨c, hc⟩ := (IsBezout.span_pair_isPrincipal c₁ c₂).principal
    have hcJ : c ∈ Ring.jacobson R := by
      have hle : Ideal.span {c₁, c₂} ≤ Ring.jacobson R := by
        rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨hc₁, hc₂⟩
      exact hle (hc ▸ Ideal.mem_span_singleton_self c)
    have hc' : Ideal.span {c₁, c₂} = Ideal.span {c} := hc
    have h1 : c₁ ∈ Ideal.span {c} := hc' ▸ Ideal.subset_span (by simp)
    have h2 : c₂ ∈ Ideal.span {c} := hc' ▸ Ideal.subset_span (by simp)
    obtain ⟨t₁, ht₁⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨t₂, ht₂⟩ := Ideal.mem_span_singleton'.mp h2
    refine ⟨b₁ * t₁ + b₂ * t₂, ?_, c, hcJ, ?_⟩
    · rw [op_add, op_mul, op_mul]
      exact N.add_mem (N.mul_mem_left _ hb₁) (N.mul_mem_left _ hb₂)
    · rw [unop_add, hx, hy, ← ht₁, ← ht₂]
      noncomm_ring

/-- **T_100874 core**: left Bezout ∧ right ACCP ∧ semilocal ⟹ right semi-Noetherian. -/
theorem P_176_right (h67 : P_67.left R) (h88 : P_88.right R) (h24 : P_24 R) :
    P_176.right R := by
  have : IsBezout R := h67
  have h24' : P_24 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_24).mp h24
  have : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := h24'
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr this
  intro N hN
  by_cases h : N ≤ Ring.jacobson Rᵐᵒᵖ • N
  · exfalso
    apply hN
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hS : ∀ a ∈ {a : R | op a ∈ N}, a ≠ 0 →
        ∃ b ∈ {a : R | op a ∈ N}, ∃ c ∈ Ring.jacobson R, a = b * c := by
      intro a ha _
      obtain ⟨b, hb, c, hc, hbc⟩ := exists_eq_mul_of_mem_smul N (h ha)
      exact ⟨b, hb, c, hc, by simpa using hbc⟩
    have := SerialRightACCP.eq_zero_of_forall_eq_mul_jacobson h88 hS
      (a := x.unop) (by simpa using hx)
    simpa using congrArg op this
  · exact SerialRightACCP.exists_maximal_of_not_le_jacobson_smul N h

end BezoutACCPSemiNoetherian

variable {R : Type u} [Ring R]

/-- **T_100874** (DaRT side codes `2 ∧ 3 ∧ 0 ⟹ 3`): *left Bezout ∧ right ACCP ∧ semilocal ⟹ right
semi-Noetherian*. -/
@[dart_ring_theorem]
theorem T_100874 : P_67.left R ∧ P_88.right R ∧ P_24 R → P_176.right R :=
  fun ⟨h67, h88, h24⟩ => BezoutACCPSemiNoetherian.P_176_right h67 h88 h24

/-- The mirror of **T_100874**: *right Bezout ∧ left ACCP ∧ semilocal ⟹ left semi-Noetherian*. -/
theorem T_100874_mirror : P_67.right R ∧ P_88.left R ∧ P_24 R → P_176.left R :=
  fun ⟨h67, h88, h24⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_100874 (R := Rᵐᵒᵖ) ⟨h67, RingProperty.right_op_of_left R h88,
      (SymmetricRingProperty.symmetric_iff' R P_24).mp h24⟩)

end DartLean
