module

public import DartLean.Slop.Injectivity.Essential
public import DartLean.Slop.Regular.VonNeumannRegular
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

/-! # Essential closures within summands of extending rings -/

namespace DartLean.HereditaryCS

private theorem span_mono {A : Type*} [Ring A] {e h : A} (hh : IsIdempotentElem h)
    (heh : e * h = e) : (Ideal.span {e} : Ideal A) ≤ Ideal.span {h} :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    ((TauCeti.mem_span_singleton_iff_mul_eq_self hh).mpr heh))

/-- An essential closure in a principal summand, with its idempotent supported there. -/
theorem exists_cs_in_summand {A : Type*} [Ring A] (hcs : IsCSRing A)
    {h : A} (hh : IsIdempotentElem h) {N : Ideal A} (hN : N ≤ Ideal.span {h}) :
    ∃ e : A, IsIdempotentElem e ∧ h * e = e ∧ e * h = e ∧
      IsEssentialIn N (Ideal.span {e}) := by
  let H : Ideal A := Ideal.span {h}
  let K : Ideal A := Ideal.span {1-h}
  obtain ⟨D, ⟨D', hD⟩, hND⟩ := hcs (N ⊔ K)
  obtain ⟨g, hg, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
  have hK : K ≤ Ideal.span {g} := le_sup_right.trans hND.le
  have hkg : (1-h) * g = 1-h :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp (hK (Ideal.mem_span_singleton_self _))
  let e := h * g * h
  have heh : e*h=e := by dsimp [e]; rw [mul_assoc (h*g), hh.eq]
  have hhe : h*e=e := by dsimp [e]; rw [← mul_assoc h, ← mul_assoc h, hh.eq]
  have heg' : e * g = e := by
    dsimp [e]
    calc h*g*h*g = h*g*g-h*g*((1-h)*g) := by noncomm_ring
      _ = h*g*h := by rw [hkg, mul_assoc h g g, hg.eq]; noncomm_ring
  have he : IsIdempotentElem e := by
    change e*e=e
    calc e*e = e*g*h := by change e * (h*g*h) = _; rw [← mul_assoc, ← mul_assoc, heh]
      _ = e := by rw [heg', heh]
  refine ⟨e, he, hhe, heh, ?_⟩
  have hEq : H ⊓ (Ideal.span {g} : Ideal A) = Ideal.span {e} := by
    apply le_antisymm
    · intro x hx
      have hxH := (TauCeti.mem_span_singleton_iff_mul_eq_self hh).mp hx.1
      have hxg := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mp hx.2
      apply (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr
      dsimp [e]
      rw [← mul_assoc, ← mul_assoc, hxH, hxg, hxH]
    · exact le_inf (span_mono hh heh) (span_mono hg heg')
  have hNK : N ⊔ K ⊓ H = N := by
    rw [(IsIdempotentElem.isCompl_span_singleton_one_sub hh).symm.inf_eq_bot, sup_bot_eq]
  change N ≤ H at hN
  have hess := hND.inf_of_le (W := H ⊓ (Ideal.span {g} : Ideal A)) inf_le_right
  have hEq' : (N ⊔ K) ⊓ (H ⊓ (Ideal.span {g} : Ideal A)) = N := by
    rw [← inf_assoc, sup_inf_assoc_of_le _ hN, hNK,
      inf_eq_left.mpr ((le_sup_left : N ≤ N ⊔ K).trans hND.le)]
  rwa [inf_comm (H ⊓ Ideal.span {g}) (N ⊔ K), hEq', hEq] at hess

end DartLean.HereditaryCS
