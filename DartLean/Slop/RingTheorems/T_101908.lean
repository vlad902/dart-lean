module

public import DartLean.Slop.Injectivity.RightMininjectiveHelpers
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

universe u

namespace DartLean

open RightMin

variable {R : Type u} [Ring R]

/-! # `T_101908`: simple left socle and right uniform imply right mininjective

*"ring is simple socle on the left AND ring is uniform on the right ===> ring is mininjective on
the right"* (`T_101908/LOG.yaml`, side codes `2:98 ∧ 3:105 ⟹ 3:179`).

**Proof.**  Let `A` be the simple left socle, a two-sided ideal (`socle_isTwoSided`).  Let `kR` be
a minimal right ideal and `r(k) ⊆ r(y)`, `y ≠ 0`.  Right uniformity gives `kc = ad ≠ 0` for a
nonzero `a ∈ A`, so `k ∈ aR ⊆ A` by minimality of `kR`; likewise `kc' = yd' ≠ 0`, so
`y ∈ kR` (`mem_of_meet`), hence `y ∈ A`.  Then `Rk` is a nonzero left ideal inside the simple
left ideal `A`, so `Rk = A ∋ y`.  Right mininjectivity follows from Nicholson–Yousif,
*Quasi-Frobenius Rings*, Lemma 2.1. -/

/-- Elementwise right uniformity. -/
theorem uniform_right_elem (h : P_105.right R) {u v : R} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ c d : R, u * c = v * d ∧ u * c ≠ 0 := by
  obtain ⟨-, h⟩ := h
  have hne : ∀ x : R, x ≠ 0 → (Ideal.span {MulOpposite.op x} : Ideal Rᵐᵒᵖ) ≠ ⊥ := fun x hx h0 =>
    hx (MulOpposite.op_injective (by simpa using Ideal.span_singleton_eq_bot.mp h0))
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h _ _ (hne u hu) (hne v hv))
  obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.mp hw
  obtain ⟨c, hc1⟩ := Ideal.mem_span_singleton'.mp hw1
  obtain ⟨d, hd1⟩ := Ideal.mem_span_singleton'.mp hw2
  obtain ⟨c, rfl⟩ : ∃ c', c = MulOpposite.op c' := ⟨c.unop, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = MulOpposite.op d' := ⟨d.unop, rfl⟩
  refine ⟨c, d, ?_, ?_⟩
  · apply MulOpposite.op_injective
    rw [MulOpposite.op_mul, MulOpposite.op_mul, hc1, hd1]
  · intro h0
    apply hw0
    rw [← hc1, ← MulOpposite.op_mul, h0, MulOpposite.op_zero]

theorem T_101908_key (hsoc : P_98.left R) (hun : P_105.right R) (k y : R)
    (hk0 : k ≠ 0) (hmin : ∀ x : R, k * x ≠ 0 → ∃ z, k * x * z = k)
    (hy : ∀ m : R, k * m = 0 → y * m = 0) : ∃ c, y = c * k := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp [hy0]⟩
  have hA : IsAtom (Ring.socle R) := isSimpleModule_iff_isAtom.mp hsoc
  obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  obtain ⟨c, d, hcd, hne⟩ := uniform_right_elem hun hk0 ha0
  obtain ⟨z, hz⟩ := hmin c hne
  have hkA : k ∈ Ring.socle R := by
    rw [← hz, hcd, mul_assoc]
    exact Ideal.mul_mem_right _ _ haA
  obtain ⟨c1, d1, hcd1, hne1⟩ := uniform_right_elem hun hk0 hy0
  obtain ⟨c', hc'⟩ := mem_of_meet hmin hy hcd1 (hcd1 ▸ hne1)
  have hyA : y ∈ Ring.socle R := by
    rw [hc']; exact Ideal.mul_mem_right _ _ hkA
  have hle : (Ideal.span ({k} : Set R)) ≤ Ring.socle R := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hkA
  have hbot : (Ideal.span ({k} : Set R)) ≠ ⊥ := fun h0 => hk0 (by
    simpa using Ideal.span_singleton_eq_bot.mp h0)
  have heq := (hA.le_iff.mp hle).resolve_left hbot
  rw [← heq] at hyA
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hyA
  exact ⟨s, hs.symm⟩

/-- **`T_101908`**: a ring with simple left socle that is right uniform is right mininjective. -/
@[dart_ring_theorem]
theorem T_101908 : P_98.left R ∧ P_105.right R → P_179.right R := by
  rintro ⟨hsoc, hun⟩
  exact P_179_right_of_elem fun k y hk0 hmin hy => T_101908_key hsoc hun k y hk0 hmin hy

end DartLean
