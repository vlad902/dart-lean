module

public import DartLean.Slop.Injectivity.IkedaNakayama
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Left Ikeda–Nakayama, left Kasch, and right CS imply left duality

The opposite of Camillo–Nicholson–Yousif, *Ikeda–Nakayama rings* (2000), Lemma 9.
Right CS puts each principal right ideal in an essential summand. That summand also
contains the right annihilator of its left annihilator, supplying the essentiality
hypothesis of the criterion.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem eq_zero_of_disjoint_of_right_cs (hcs : P_110.right R) {x y : R}
    (hy : ∀ z : R, z * x = 0 → z * y = 0)
    (hd : ∀ a b : R, y * a = x * b → y * a = 0) : y = 0 := by
  let X : Ideal Rᵐᵒᵖ := Ideal.span {op x}
  let Y : Ideal Rᵐᵒᵖ := Ideal.span {op y}
  obtain ⟨D, ⟨D', hcomp⟩, hle, hess⟩ := isCSRing_of_P_110 hcs X
  obtain ⟨e, he, hD, -⟩ := exists_isIdempotentElem_of_isCompl hcomp
  have hxD : op x ∈ Ideal.span {e} := hD ▸ hle (Ideal.mem_span_singleton_self _)
  have heX := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hxD
  have hxy : (1 - e.unop) * x = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact (congrArg unop heX).symm
  have heY : op y * e = op y := by
    apply unop_injective
    have hh := hy _ hxy
    rw [sub_mul, one_mul, sub_eq_zero] at hh
    exact hh.symm
  have hYD : Y ≤ D := by
    rw [hD, Ideal.span_singleton_le_iff_mem]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr heY
  have hXY : X ⊓ Y = ⊥ := by
    apply le_bot_iff.mp
    rintro z ⟨hx, hzy⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hzy
    apply Ideal.mem_bot.mpr
    apply unop_injective
    exact (congrArg unop ha).symm.trans (hd a.unop b.unop (congrArg unop (ha.trans hb.symm)))
  by_contra hy0
  exact hess Y hYD (by
    intro hbot
    have hym : op y ∈ Y := Ideal.mem_span_singleton_self _
    rw [hbot, Ideal.mem_bot] at hym
    exact hy0 (op_injective hym)) hXY

/-- Left IN, left Kasch, and right CS imply left duality. -/
@[dart_ring_theorem]
theorem T_101745 : P_106.left R ∧ P_81.left R ∧ P_110.right R → P_91.left R := by
  rintro ⟨hin, hk, hcs⟩ L
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hx => ?_, fun hx y hy => hy x hx⟩
  let K : Ideal R := Submodule.comap (LinearMap.mulRight R x) L
  by_contra hxL
  have hK : K ≠ ⊤ := fun he => hxL (by
    have h : (1 : R) ∈ K := he ▸ Submodule.mem_top
    change 1 * x ∈ L at h
    simpa using h)
  obtain ⟨y, hy0, hy⟩ := IkedaNakayama.exists_ne_zero_forall_mul_eq_zero_of_p81_left hk hK
  apply hy0 (eq_zero_of_disjoint_of_right_cs hcs (x := x) ?_ ?_)
  · intro z hz
    exact hy z (show z * x ∈ L from hz.symm ▸ L.zero_mem)
  · intro a b hab
    obtain ⟨p, q, hp, hq, hb⟩ := (hin L (Ideal.span {x}) b).mp fun z ⟨hzL, hz⟩ => by
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hky := hy k (show k * x ∈ L from hzL)
      rw [mul_assoc, ← hab, ← mul_assoc, hky, zero_mul]
    rw [hab, hb, mul_add, hx p hp, hq x (Ideal.mem_span_singleton_self _), zero_add]

/-- The opposite-ring version. -/
theorem T_101745_right : P_106.right R ∧ P_81.right R ∧ P_110.left R → P_91.right R := by
  rintro ⟨hin, hk, hcs⟩
  exact T_101745 (R := Rᵐᵒᵖ) ⟨hin, hk, (RingProperty.left_iff_right_op R).mp hcs⟩

end DartLean
