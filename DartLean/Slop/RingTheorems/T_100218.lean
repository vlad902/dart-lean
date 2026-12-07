module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.Annihilators.Singular
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100218` — a right Rickart ring is Abelian iff it is reduced and left Rickart

**Citation** (`T_100218/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 5.28 (1)⟺(2)⟺(3).  Statement as in the entry.

Proof (left-handed core `P_72_right_of_P_72_left_of_P_40`): if `l(x) = Re` with `e` central
and `a² = 0`, then `a ∈ l(a) = Re` gives `a = ae = ea = 0`; in the reduced ring `r(x) = l(x) =
eR`, a summand of `R_R`.  Conversely reduced ⟹ Abelian. -/

variable {R : Type u} [Ring R]

open MulOpposite

/-- Left Rickart + Abelian ⟹ reduced and right Rickart. -/
theorem P_10_and_P_72_right_of_P_72_left_of_P_40 (h72 : P_72.left R) (hab : P_40 R) :
    P_10 R ∧ P_72.right R := by
  -- `l(x) = R e` with `e` idempotent
  have hgen : ∀ x : R, ∃ e : R, IsIdempotentElem e ∧
      ∀ z : R, z * x = 0 ↔ z ∈ (Ideal.span {e} : Ideal R) := by
    intro x
    obtain ⟨p, hp⟩ := h72 x
    obtain ⟨e, he, hD⟩ := exists_isIdempotentElem_span_eq_of_isCompl hp
    exact ⟨e, he, fun z => by rw [← hD]; simp⟩
  have hred : IsReduced R := DartLean.DuoDistributive.isReduced_of_sq fun a ha => by
    obtain ⟨e, he, hae⟩ := hgen a
    have h1 : a ∈ (Ideal.span {e} : Ideal R) := (hae a).mp ha
    have h2 : e * a = 0 := (hae e).mpr (Ideal.mem_span_singleton_self e)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    have h3 : a * e = a := by rw [← hc, mul_assoc, he.eq]
    rw [← h3, ← hab e he a, h2]
  refine ⟨hred, fun y => ?_⟩
  obtain ⟨e, he, hae⟩ := hgen (unop y)
  have he' : IsIdempotentElem (op e) := by
    simpa [IsIdempotentElem, ← op_mul] using congrArg op he.eq
  refine ⟨Ideal.span {1 - op e}, ?_⟩
  convert IsIdempotentElem.isCompl_span_singleton_one_sub he'
  ext z
  simp only [LinearMap.mem_ker, LinearMap.mulRight_apply]
  rw [Ideal.mem_span_singleton']
  have hz : z * y = 0 ↔ unop z * unop y = 0 := by
    rw [← ReducedAnn.mul_eq_zero_comm, ← unop_mul, unop_eq_zero_iff]
  rw [hz, hae, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨op c, by rw [← op_mul, hab e he c, hc, op_unop]⟩
  · rintro ⟨c, hc⟩
    exact ⟨unop c, by rw [← hab e he, ← hc, unop_mul, unop_op]⟩

/-- **Tuganbaev 5.28**, left-handed: for a left Rickart ring, Abelian ⟺ reduced ∧ right
Rickart. -/
theorem T_100218_left (h72 : P_72.left R) : P_40 R ↔ P_10 R ∧ P_72.right R := by
  refine ⟨P_10_and_P_72_right_of_P_72_left_of_P_40 h72, fun ⟨hred, _⟩ e he x => ?_⟩
  have : IsReduced R := hred
  exact IsIdempotentElem.mul_comm_of_isReduced (e := e) he x

/-- **T_100218** (DaRT, given `P_72` right): Abelian ⟺ reduced ∧ left Rickart. -/
@[dart_ring_theorem]
theorem T_100218 :
    P_72.right R ∧ P_40 R ↔ P_72.right R ∧ (P_10 R ∧ P_72.left R) :=
  and_congr_right_iff.mpr fun h72 => by
  have := T_100218_left (R := Rᵐᵒᵖ) h72
  rw [← SymmetricRingProperty.symmetric_iff' R P_40, ← SymmetricRingProperty.symmetric_iff' R P_10,
    ← RingProperty.left_iff_right_op R] at this
  exact this

end DartLean
