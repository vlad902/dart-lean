module

public import DartLean.RingProperty
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

namespace DartLean

@[dart_property]
def P_55 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ IsAlgClosed R)
  (fun φ _ ↦ IsAlgClosed.of_ringEquiv _ _ φ)

section

universe v w

/-- Heterogeneous version of `IsAlgClosed.of_ringEquiv` (that lemma is pinned to a single
ambient universe since it reuses a `variable (k : Type u)` from earlier in its file). Verbatim
copy of its proof. -/
private theorem P55.isAlgClosed_transfer {k : Type*} {k' : Type*} [Field k] [Field k']
    (e : k ≃+* k') [IsAlgClosed k] : IsAlgClosed k' := by
  apply IsAlgClosed.of_exists_root
  intro p hmp hp
  have hpe : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]
    exact ne_of_gt (Polynomial.degree_pos_of_irreducible hp)
  rcases IsAlgClosed.exists_root (k := k) (p.map e.symm.toRingHom) hpe with ⟨x, hx⟩
  refine ⟨e x, ?_⟩
  rw [Polynomial.IsRoot] at hx
  apply e.symm.injective
  rw [map_zero, ← hx]
  clear hx hpe hp hmp
  induction p using Polynomial.induction_on <;> simp_all

/-- `P_55` (algebraically closed field) is invariant under `ULift`. -/
theorem P_55.ulift_iff : RingPropertyULifts.{v, w} P_55 P_55 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P55.isAlgClosed_transfer ULift.ringEquiv⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P55.isAlgClosed_transfer ULift.ringEquiv.symm⟩

end

end DartLean
