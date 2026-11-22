module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_100004

@[expose] public section

universe u

namespace DartLean

/-! # `T_621` — an orthogonally finite right Rickart ring is Baer

DART `LOG_000621`: *"ring is orthogonally finite AND ring is Rickart on the right ===> ring is
Baer"* (`CITE_000732`: T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999),
Theorem (7.55), p. 263, Small's theorem: in a ring with no infinite orthogonal set of nonzero
idempotents, Baer ⟺ right Rickart ⟺ left Rickart).

Side code `3` is transcribed literally as `.right`.  We also prove the full equivalence of the
source under orthogonal finiteness, with Rickart on either side (`T_621_iff`, `T_621_iff_left`);
the converse `Baer ⟹ Rickart` is already in DaRT.

All the work is `T_100004Aux.exists_isIdempotentElem_leftAnnihilator` (Small's Theorem 1,
`DartLean/Slop/Annihilators/Rickart.lean` + `T_100004.lean`). -/

variable {R : Type u} [Ring R]

/-- Left-handed form: orthogonally finite ∧ left Rickart ⟹ Baer. -/
theorem P_7_of_P_39_of_P_72_left (horth : P_39 R) (hrick : P_72.left R) : P_7 R := by
  have hR := T_100045Aux.p_72_left_iff_isLeftRickartRing.mp hrick
  refine P_7_left_iff_exists_isIdempotentElem.mpr fun X => ?_
  obtain ⟨e, he, hx⟩ := T_100004Aux.exists_isIdempotentElem_leftAnnihilator hR horth X
  exact ⟨e, he, (T_100004Aux.eq_span_singleton_iff he _).mpr fun y => hx y⟩

/-- DART `LOG_000621` (side codes `0, 3 ⟹ 0`): *orthogonally finite ∧ right Rickart ⟹ Baer*. -/
@[dart_ring_theorem]
theorem T_621 : P_39 R ∧ P_72.right R → P_7 R := by
  rintro ⟨horth, hrick⟩
  exact P_7_of_P_39_of_P_72_left horth (T_100004_right ⟨horth, hrick⟩)

/-- Baer ⟹ left Rickart (the left annihilator of `{x}` is a summand). -/
theorem P_72_left_of_P_7 (h : P_7 R) : P_72.left R := by
  intro x
  rw [ker_mulRight_eq_leftAnnihilator]
  exact h {x}

/-- Lam (7.55) in full: under orthogonal finiteness, Baer ⟺ left Rickart. -/
theorem T_621_iff_left (horth : P_39 R) : P_7 R ↔ P_72.left R :=
  ⟨P_72_left_of_P_7, P_7_of_P_39_of_P_72_left horth⟩

/-- Lam (7.55) in full: under orthogonal finiteness, Baer ⟺ right Rickart. -/
theorem T_621_iff (horth : P_39 R) : P_7 R ↔ P_72.right R :=
  ⟨fun h => P_72_left_of_P_7 (R := Rᵐᵒᵖ) ((P_7.symmetric_iff R).mp h),
    fun h => T_621 ⟨horth, h⟩⟩

end DartLean
