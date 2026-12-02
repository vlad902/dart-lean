module

public import DartLean.Slop.RingTheorems.T_101607
public import DartLean.Slop.Annihilators.TopSimpleNonsingular

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # Right simple-injectivity of subdirectly irreducible left FPF rings

In a subdirectly irreducible left FPF ring the essential left socle is the monolith.
Hence each nonzero idempotent generates a faithful principal left ideal and is full.
A right nonsingular ring with nonzero right socle has an idempotent in that socle,
so fullness makes the ring semisimple. The annihilator chain condition can be dropped.
No published source for the implication is known.
-/

variable {R : Type u} [Ring R]

private theorem semisimple_op_of_right_socle (hf : P_79.left R) (hsi : P_178 R)
    (hns : P_73.right R) (hs : P_100.right R) : IsSemisimpleRing Rᵐᵒᵖ := by
  obtain ⟨f, hfidem, hf0, hfS⟩ := TopSimpleNonsingular.exists_isIdempotentElem_mem_socle hns hs
  let e := f.unop
  have he : e * e = e := congrArg unop hfidem.eq
  have he0 : e ≠ 0 := fun h => hf0 (unop_injective h)
  obtain ⟨H, hH0, hH⟩ := hsi
  have hess := (T_212.mp (T_100845 ⟨⟨H, hH0, hH⟩, hf⟩)).1
  let L : Ideal R := Ideal.span {e}
  let K : Ideal R := Ideal.span {1 - e}
  have hL0 : L ≠ ⊥ := fun h => he0 (Ideal.span_singleton_eq_bot.mp h)
  have hHL : H.asIdeal ⊓ L ≠ ⊥ := by
    rw [MonolithicFPF.heart_eq_socle hf hH0 hH]
    exact hess L hL0
  obtain ⟨x, ⟨hxH, hxL⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp hHL
  have hx : x * e = x := by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hxL
    rw [mul_assoc, he]
  have hxK : x ∉ K := by
    intro hxK
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hxK
    apply hx0
    rw [← hx, ← ha, mul_assoc]
    simp [sub_mul, he]
  have hcore (a : R) (ha : ∀ s, a * s ∈ K) : a = 0 := by
    by_contra ha0
    let J := FPFSocle.core K
    let : J.IsTwoSided := ⟨fun r hx => FPFSocle.rightClosed_core K _ hx r⟩
    have hJ0 : J.toTwoSided ≠ ⊥ := fun hb => ha0 (by
      have hm : a ∈ J.toTwoSided := Ideal.mem_toTwoSided.mpr ha
      simpa [hb] using hm)
    exact hxK (FPFSocle.core_le K (Ideal.mem_toTwoSided.mp (hH _ hJ0 hxH)))
  obtain ⟨n, a, b, hb, hsum⟩ := FPFSocle.exists_one_eq_sum hf K hcore
  have hb' (i : Fin n) : e * b i = b i := by
    have hi := hb i (1 - e) (Ideal.mem_span_singleton_self _)
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at hi
  have h1 : (1 : Rᵐᵒᵖ) ∈ Ring.socle Rᵐᵒᵖ := by
    rw [← op_one, ← hsum]
    change opAddEquiv (∑ k, a k * b k) ∈ Ring.socle Rᵐᵒᵖ
    rw [map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hi : op (b i) ∈ Ring.socle Rᵐᵒᵖ := by
      rw [← hb' i, op_mul]
      exact Ideal.mul_mem_left _ _ hfS
    exact Ideal.mul_mem_right _ _ hi
  exact TauCeti.socle_eq_top_iff.mp ((Ideal.eq_top_iff_one _).mpr h1)

/-- A subdirectly irreducible left FPF, right nonsingular ring is right simple-injective. -/
@[dart_ring_theorem]
theorem T_101542 : P_79.left R ∧ P_73.right R ∧ P_178 R → P_107.right R := by
  rintro ⟨hf, hns, hsi⟩
  by_cases hs : P_100.right R
  · have := semisimple_op_of_right_socle hf hsi hns hs
    exact P_107_left_of_P_80_left (Module.injective_of_isSemisimpleRing Rᵐᵒᵖ Rᵐᵒᵖ)
  · exact P_107_left_of_socle_eq_bot (not_not.mp hs)

/-- The opposite-ring form. -/
theorem T_101542_right : P_79.right R ∧ P_73.left R ∧ P_178 R → P_107.left R := by
  rintro ⟨hf, hns, hsi⟩
  exact (RingProperty.left_iff_right_op R).mpr (T_101542 (R := Rᵐᵒᵖ)
    ⟨hf, (RingProperty.left_iff_right_op R).mp hns, P_178.symmetric hsi⟩)

end DartLean
