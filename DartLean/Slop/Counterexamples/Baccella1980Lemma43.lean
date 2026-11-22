module

public import DartLean.Slop.Rings.R_101576.Properties
public import DartLean.Slop.RingTheorems.T_145

@[expose] public section

/-! # Baccella 1980, Lemma 4.3 is false

G. Baccella, *On flat factor rings and fully right idempotent rings*, Ann. Univ. Ferrara Sez. VII
(N.S.) **26** (1980) 125–141, **Lemma 4.3**: "A prime fully idempotent ring is right and left
nonsingular." Baccella defines "fully idempotent" as Courter's two-sided notion (p. 135: every
two-sided ideal is idempotent, `P_16`), which is also how Medina-Bárcenas–Özcan (Taiwanese J. Math.
22 (2018), Remark 5.17) read it; a sentence on p. 134 ("the class of fully idempotent rings
consists of …") looks like a misprint for "fully right idempotent" (every right ideal `a` satisfies
`a² = a`; equivalently `a ∈ a(RaR)` for every `a`). Fully right idempotent rings are fully
idempotent, so the lemma as printed is the weaker claim. We refute both readings, for the *right*
nonsingular conclusion, with one ring.

**Counterexample**: `R_101576ᵒᵖ` is prime (`P_9`), right V
(`P_75.right`), hence fully right idempotent (Lean: `fullyRightIdempotent_of_P_75_right`
through Michler–Villamayor's `exists_mem_mul_self_of_vRing`), hence fully idempotent, and it is not
right nonsingular (`Z(R_R) = U ≠ 0` in the opposite ring).

Bergman's prime uniform ring (the counterexample of Medina-Bárcenas–Özcan) is fully idempotent but
neither fully right nor fully left idempotent (`t ∉ tRtR`, `t ∉ RtRt` for `t ∈ T*`), so it refutes
only the two-sided reading; `R_101576ᵒᵖ` also refutes the fully right idempotent one (and the
"prime right V ⟹ right nonsingular" consequence). -/

universe u

namespace DartLean

/-- **Fully right idempotent** (Fisher; Baccella 1980, Introduction): every right ideal `a` of `R`
satisfies `a² = a`. Right ideals of `R` are the left ideals of `Rᵐᵒᵖ`, and for such an `I` the
product `I • I` is the right ideal spanned by the products of two elements of `I`. -/
def FullyRightIdempotent (R : Type u) [Ring R] : Prop :=
  ∀ I : Ideal Rᵐᵒᵖ, I • I = I

/-- In a left V ring every left ideal is idempotent (Michler–Villamayor Cor. 2.2, mirrored):
for `a ∈ I`, `a = u a` with `u` in the two-sided ideal `I R`, so `a ∈ I • I`. -/
theorem ideal_smul_self_of_P_75_left {T : Type u} [Ring T] (hV : P_75.left T) (I : Ideal T) :
    I • I = I := by
  refine le_antisymm Submodule.smul_le_right fun a ha => ?_
  let J : Ideal T := Ideal.span {z | ∃ x ∈ I, ∃ r : T, z = x * r}
  have hJr : ∀ x ∈ J, ∀ r : T, x * r ∈ J := by
    intro x hx r
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, s, rfl⟩ := hz
      exact Ideal.subset_span ⟨y, hy, s * r, by rw [mul_assoc]⟩
    | zero => rw [zero_mul]; exact J.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact J.add_mem hx hy
    | smul t x _ hx => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left t hx
  have haJ : a ∈ J := Ideal.subset_span ⟨a, ha, 1, (mul_one a).symm⟩
  have key : ∀ u ∈ J, u * a ∈ I • I := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, s, rfl⟩ := hz
      rw [mul_assoc]
      exact Submodule.smul_mem_smul hy (I.mul_mem_left s ha)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      have : (t • x) * a = t • (x * a) := by rw [smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [this]
      exact Submodule.smul_mem _ t hx
  obtain ⟨u, hu, hua⟩ := exists_mem_mul_self_of_vRing hV hJr haJ
  rw [hua]
  exact key u hu

/-- A right V ring is fully right idempotent. -/
theorem fullyRightIdempotent_of_P_75_right {R : Type u} [Ring R] (hV : P_75.right R) :
    FullyRightIdempotent R :=
  ideal_smul_self_of_P_75_left hV

open R_101576

variable (p : R_101576.Param) (k : Type) [Field k]

/-- `R_101576ᵒᵖ` is fully right idempotent. -/
theorem fullyRightIdempotent_R_101576_op : FullyRightIdempotent (R_101576 p k)ᵐᵒᵖ :=
  fullyRightIdempotent_of_P_75_right (P_75_right_R_101576_op p k)

/-- `R_101576ᵒᵖ` is fully idempotent (`P_16`, two-sided): it is fully prime. -/
theorem P_16_R_101576_op : P_16 (R_101576 p k)ᵐᵒᵖ :=
  T_145 ((SymmetricRingProperty.symmetric_iff' _ P_17).mp (P_17_R_101576 p k))

/-- **Baccella 1980, Lemma 4.3 (fully right idempotent reading) is false**: a prime fully right
idempotent ring need not be right nonsingular. Witness: `R_101576ᵒᵖ`. -/
theorem not_baccella1980_lemma43 :
    ¬ ∀ (R : Type) [Ring R], P_9 R → FullyRightIdempotent R → P_73.right R := fun h =>
  let p : R_101576.Param := Classical.arbitrary _
  not_P_73_right_R_101576_op p ℚ (h _ (P_9_R_101576_op p ℚ) (fullyRightIdempotent_R_101576_op p ℚ))

/-- **Baccella 1980, Lemma 4.3 (two-sided "fully idempotent" reading, right conclusion) is false**.
Witness: `R_101576ᵒᵖ` (Bergman's ring is the earlier witness for this reading). -/
theorem not_baccella1980_lemma43_P_16 :
    ¬ ∀ (R : Type) [Ring R], P_9 R → P_16 R → P_73.right R := fun h =>
  let p : R_101576.Param := Classical.arbitrary _
  not_P_73_right_R_101576_op p ℚ (h _ (P_9_R_101576_op p ℚ) (P_16_R_101576_op p ℚ))

end DartLean
