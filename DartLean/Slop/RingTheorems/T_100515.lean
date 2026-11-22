module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_92.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100515` — a continuous domain is a division ring

**Citation:** W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings* (DaRT `PUB_000034`),
Proposition 1.46 and the remark following it, pp. 25–26 (`T_100515/CITE.yaml`): the proof of
1.46 shows that in a C2 ring an element `b` with zero annihilator has a one-sided inverse, and the
remark records that `ℤ_(2)` is not C2 *because* it is a domain that is not a division ring.

Proof: only condition (C2) is used.  For `x ≠ 0` the map `r ↦ r x` is an isomorphism
`R ≅ R x`, so (C2) makes `R x` a summand, `1 = c x + v` with `v` in a complement.  Then
`x v = x - x c x ∈ R x ∩ complement = 0`, so `v = 0` and `c x = 1`; in a domain a one-sided
inverse is two-sided.

**Strengthening.** Proved as an `↔`, with continuity on one side only, and the forward
direction uses only (C2), not the CS condition.  The converse (a division ring is a continuous
domain) is already derivable in DaRT. -/

variable {R : Type u} [Ring R]

/-- A domain that is continuous on the left (in fact, left C2) is a division ring. -/
theorem P_2_of_P_8_of_P_92_left (S : Type u) [Ring S] (hd : P_8 S) (hl : P_92.left S) :
    P_2 S := by
  have hd' : IsDomain S := hd
  obtain ⟨-, hC2⟩ := hl
  refine ⟨inferInstance, fun x hx => ?_⟩
  let f : S →ₗ[S] S := LinearMap.toSpanSingleton S S x
  have hf : Function.Injective f := fun a b hab => by
    have : (a - b) * x = 0 := by
      have h' : a * x = b * x := hab
      rw [sub_mul, h', sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx)
  let e1 : S ≃ₗ[S] LinearMap.range f := LinearEquiv.ofInjective f hf
  let e2 : LinearMap.range f ≃ₗ[S] (S ∙ x) :=
    LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range S S x).symm
  let e3 : (⊤ : Submodule S S) ≃ₗ[S] S := LinearEquiv.ofTop ⊤ rfl
  obtain ⟨I', hI'⟩ := hC2 (S ∙ x) ⊤ ⟨⊥, isCompl_top_bot⟩
    ⟨(e1.trans e2).symm.trans e3.symm⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hI'.sup_eq_top ▸ Submodule.mem_top :
    (1 : S) ∈ (S ∙ x) ⊔ I')
  have hxv : x * v = 0 := by
    have h1 : x * v ∈ (S ∙ x) := by
      have : x * v = x - x * u := by
        rw [eq_sub_iff_add_eq, add_comm, ← mul_add, huv, mul_one]
      rw [this]
      exact sub_mem (Submodule.mem_span_singleton_self x) ((S ∙ x).smul_mem x hu)
    have h2 : x * v ∈ I' := I'.smul_mem x hv
    have := hI'.inf_eq_bot ▸ Submodule.mem_inf.mpr ⟨h1, h2⟩
    exact (Submodule.mem_bot S).mp this
  have hv0 : v = 0 := (mul_eq_zero.mp hxv).resolve_left hx
  rw [hv0, add_zero] at huv
  obtain ⟨c, hcu⟩ := Submodule.mem_span_singleton.mp hu
  have hcx : c * x = 1 := by rw [← huv, ← hcu, smul_eq_mul]
  have hxc : x * c = 1 := by
    have : (x * c - 1) * x = 0 := by
      rw [sub_mul, mul_assoc, hcx, mul_one, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hx)
  exact ⟨⟨x, c, hxc, hcx⟩, rfl⟩

/-- In a division ring every left ideal is a direct summand. -/
theorem exists_isCompl_of_P_2 (S : Type u) [Ring S] (h : P_2 S) (N : Submodule S S) :
    ∃ N' : Submodule S S, IsCompl N N' := by
  by_cases hN : N = ⊥
  · exact ⟨⊤, hN ▸ isCompl_bot_top⟩
  · obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    refine ⟨⊥, (Ideal.eq_top_of_isUnit_mem N hxN (h.forall_isUnit x hx0)) ▸ isCompl_top_bot⟩

/-- A division ring is (left) continuous. -/
theorem P_92_left_of_P_2 (S : Type u) [Ring S] (h : P_2 S) : P_92.left S := by
  refine ⟨fun N => ?_, fun I _ _ _ => exists_isCompl_of_P_2 S h I⟩
  refine ⟨N, exists_isCompl_of_P_2 S h N, le_rfl, fun K hK hK0 => ?_⟩
  rwa [inf_eq_right.mpr hK]

/-- **T_100515** (DaRT side codes `0 ∧ 4 ⟺ 0`): a domain that is continuous on the left or on the
right is a division ring, and conversely. -/
@[dart_ring_theorem]
theorem T_100515 : P_8 R ∧ (P_92.left R ∨ P_92.right R) ↔ P_2 R := by
  constructor
  · rintro ⟨hd, hl | hr⟩
    · exact P_2_of_P_8_of_P_92_left R hd hl
    · exact (SymmetricRingProperty.symmetric_iff' R P_2).mpr
        (P_2_of_P_8_of_P_92_left Rᵐᵒᵖ ((SymmetricRingProperty.symmetric_iff' R P_8).mp hd) hr)
  · intro h
    obtain ⟨hnt, hu⟩ := h
    have hnz : NoZeroDivisors R := ⟨fun {a b} hab => by
      by_contra h
      push Not at h
      obtain ⟨u, rfl⟩ := hu a h.1
      exact h.2 (by simpa using congrArg ((↑u⁻¹ : R) * ·) hab)⟩
    exact ⟨NoZeroDivisors.to_isDomain R, Or.inl (P_92_left_of_P_2 R ⟨hnt, hu⟩)⟩

end DartLean
