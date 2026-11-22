module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_109.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_100243 -- shake: keep
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

universe u

namespace DartLean

/-! # `T_100291` — in an Abelian ring, CS ⟺ quasi-continuous (one side at a time)

**Citation** (`T_100291/CITE.yaml`): G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions
of Rings and Modules*, Birkhäuser (2013), proof of Theorem 8.2.4: for a commutative ring,
condition (C3) holds automatically, so extending (CS) ⟺ quasi-continuous.

**Generalization over the entry.**  The entry is *commutative ∧ semiprime: CS (both sides) ⟺
quasi-continuous (both sides)*.  The proof uses only that idempotents are central, so the theorem
is stated for **Abelian** rings (`P_40`), one side at a time, and semiprimeness is dropped:
`T_100291` (left) and `T_100291_right`.  The entry itself is `T_100291_entry`.

Proof: quasi-continuous ⟹ CS is the first conjunct.  Conversely, for central idempotents
`e`, `f` with `R e ∩ R f = 0` we get `e f = f e ∈ R e ∩ R f`, so `e f = f e = 0`, `e + f` is
idempotent and `R e + R f = R (e + f)` is a summand. -/

variable {R : Type u} [Ring R]

open OrthCount

/-- **T_100291, generalized** (left side): in an Abelian ring, left CS ⟺ left quasi-continuous. -/
@[dart_ring_theorem]
theorem T_100291 :
    P_40 R ∧ P_110.left R ↔ P_40 R ∧ P_109.left R :=
  and_congr_right_iff.mpr fun h40 => by
  constructor
  · intro h110
    refine ⟨isCSRing_of_P_110 h110, fun e f he hf hef => ?_⟩
    have hcomm : e * f = f * e := h40 e he f
    have hef0 : e * f = 0 := by
      have hmem : e * f ∈ Ideal.span {e} ⊓ Ideal.span {f} :=
        ⟨by rw [hcomm]; exact Ideal.mem_span_singleton'.2 ⟨f, rfl⟩,
          Ideal.mem_span_singleton'.2 ⟨e, rfl⟩⟩
      rw [hef] at hmem
      exact (Submodule.mem_bot R).1 hmem
    have hfe0 : f * e = 0 := hcomm ▸ hef0
    have hg : IsIdempotentElem (e + f) := by
      change (e + f) * (e + f) = e + f
      rw [add_mul, mul_add, mul_add, he.eq, hf.eq, hef0, hfe0, add_zero, zero_add]
    have hspan : Ideal.span {e} ⊔ Ideal.span {f} = Ideal.span {e + f} := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rw [Ideal.span_singleton_le_iff_mem, TauCeti.mem_span_singleton_iff_mul_eq_self hg, mul_add, he.eq, hef0,
          add_zero]
      · rw [Ideal.span_singleton_le_iff_mem, TauCeti.mem_span_singleton_iff_mul_eq_self hg, mul_add, hf.eq, hfe0,
          zero_add]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact add_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self e))
          (Submodule.mem_sup_right (Ideal.mem_span_singleton_self f))
    rw [hspan]
    exact (P7.isCompl_iff_eq_span _).2 ⟨e + f, hg, rfl⟩
  · intro h109 I _
    obtain ⟨D, hD, hess⟩ := h109.1 I
    exact ⟨D, hD, hess⟩

/-- **T_100291, generalized** (right side): in an Abelian ring, right CS ⟺ right
quasi-continuous. -/
theorem T_100291_right (h40 : P_40 R) : P_110.right R ↔ P_109.right R :=
  (and_congr_right_iff.mp (T_100291 (R := Rᵐᵒᵖ)) ((SymmetricRingProperty.symmetric_iff' R P_40).1 h40))

/-- **T_100291** as stated in the entry: for a commutative semiprime ring, CS on both sides ⟺
quasi-continuous on both sides (semiprimeness is not needed). -/
theorem T_100291_entry (h1 : P_1 R) (_h11 : P_11 R) :
    P_110.left R ∧ P_110.right R ↔ P_109.left R ∧ P_109.right R := by
  have h40 : P_40 R := fun e _ x => h1.is_comm.comm e x
  rw [(and_congr_right_iff.mp T_100291 h40), T_100291_right h40]

end DartLean
