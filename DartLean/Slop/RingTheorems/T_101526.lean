module

public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingTheorems.T_100871
public import DartLean.Slop.RingTheorems.T_100907
public import DartLean.Slop.RingTheorems.T_100987.PIRCSDualHelpers
public import DartLean.Slop.RingTheorems.T_101503
public import DartLean.Slop.RingTheorems.T_90

@[expose] public section

/-! # Principal injectivity and self-injectivity in serial rings

In a uniserial left summand, finitely many elements lie in one of their cyclic ideals.
Principal injectivity therefore gives finite solutions of the right-multiplier equations
for a map on a subideal of the summand. Right linear compactness gives a simultaneous
solution in the entire ring. Relative injectivity adds over the orthogonal summands of
the left regular module, giving Baer's criterion. Conversely, self-injectivity gives
principal injectivity. Together with left seriality this gives right seriality
(`T_100871`), so right linear compactness follows from `T_100907_mirror`.

The relative injectivity assembly is the finite case of Anderson–Fuller,
*Rings and Categories of Modules*, Proposition 16.13. The existing literature on
serial and linearly compact rings did not yield the full equivalence.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem column_extends (hp : P_95.left R) (hc : P_170.right R)
    {e : R} (he : IsIdempotentElem e) (hcu : NoethSerial.CU e) :
    PIRCSDual.RInj (1 : R) e := by
  classical
  intro X hX g _
  have hxfix (x : X) : (x : R) * e = x :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hX x.property)
  have hc' (x : X) : ∃ c : R, g x = (x : R) * c := by
    refine (P_95_iff R).mp hp x (g x) fun t ht => ?_
    have h : t • x = 0 := Subtype.ext ht
    simpa [smul_eq_mul] using congrArg g h
  choose c hc' using hc'
  let J (x : X) := SerialUniformGraph.rightAnn (x : R)
  have hmem (x : X) (r : R) : op r - op (c x) ∈ J x ↔ (x : R) * r = g x := by
    rw [← op_sub, SerialUniformGraph.mem_rightAnn, mul_sub, sub_eq_zero, ← hc' x]
  have hspan (x y : X) :
      Ideal.span {(x : R)} ≤ Ideal.span {(y : R)} ∨
        Ideal.span {(y : R)} ≤ Ideal.span {(x : R)} := by
    rcases hcu x y (hxfix x) (hxfix y) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl (Ideal.span_singleton_le_iff_mem _ |>.mpr
        (Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩))
    · exact Or.inr (Ideal.span_singleton_le_iff_mem _ |>.mpr
        (Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩))
  obtain ⟨d, hd⟩ := hc X J (fun x => op (c x)) (by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨y, hy, hmax⟩ := s.exists_maximalFor (fun x : X => Ideal.span {(x : R)}) hs
      refine ⟨op (c y), fun x hx => (hmem x _).mpr ?_⟩
      have hle := (hspan x y).elim id (hmax hx)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hle (Ideal.mem_span_singleton_self _))
      have hxy : r • y = x := Subtype.ext hr
      have hg := congrArg g hxy
      rw [map_smul, smul_eq_mul, hc' y, ← mul_assoc, hr] at hg
      exact hg
    · exact ⟨0, fun x hx => (hs ⟨x, hx⟩).elim⟩)
  exact ⟨d.unop, fun x => ((hmem x d.unop).mp (hd x)).symm⟩

private theorem selfInjective (hs : P_77.left R) (hp : P_95.left R) (hc : P_170.right R) :
    P_80.left R := by
  classical
  obtain ⟨ι, _, e, he, hcu⟩ := NoethSerial.exists_family_left hs
  have hsum (s : Finset ι) : PIRCSDual.RInj (1 : R) (∑ i ∈ s, e i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      intro X hX g _
      refine ⟨0, fun x => ?_⟩
      have hx : x = 0 := Subtype.ext (by simpa using hX x.property)
      simp [hx]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine PIRCSDual.rInj_add (by simp [IsIdempotentElem]) (he.idem i)
        he.isIdempotentElem_sum (he.mul_sum_of_notMem hi) ?_ (column_extends hp hc (he.idem i)
          (hcu i)) ih
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => he.ortho (fun h => hi (h ▸ hj))
  have hone := hsum Finset.univ
  rw [he.complete] at hone
  refine Module.Baer.injective fun I g => ?_
  obtain ⟨c, hc⟩ := hone I (by simp) g (fun x => mul_one (g x))
  exact ⟨LinearMap.toSpanSingleton R R c, fun x hx => by
    simpa using (hc ⟨x, hx⟩).symm⟩

/-- For a left serial ring, left self-injectivity is equivalent to left principal injectivity
together with right linear compactness. -/
@[dart_ring_theorem]
theorem T_101526 : P_77.left R ∧ P_95.left R ∧ P_170.right R ↔ P_77.left R ∧ P_80.left R := by
  constructor
  · exact fun ⟨hs, hp, hc⟩ => ⟨hs, selfInjective hs hp hc⟩
  · rintro ⟨hs, hi⟩
    have hp := T_90_mirror hi
    exact ⟨hs, hp, T_100907_mirror ⟨T_100871 ⟨hs, hp⟩, hi⟩⟩

/-- Opposite-ring form of `T_101526`. -/
theorem T_101526_right : P_77.right R ∧ P_95.right R ∧ P_170.left R ↔ P_77.right R ∧ P_80.right R := by
  simpa only [← RingProperty.left_iff_right_op R] using (T_101526 (R := Rᵐᵒᵖ))

end DartLean
