module

public import DartLean.Slop.Divisibility.PIRUniformFactors
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_35.Meta
public import DartLean.Slop.RingProperties.P_77.Meta
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.RingTheorems.T_100443
public import DartLean.Slop.RingTheorems.T_101503
public import DartLean.Slop.RingTheorems.T_179
public import DartLean.Slop.RingTheorems.T_180
public import DartLean.Slop.RingTheorems.T_71
public import DartLean.Slop.RingTheorems.T_75
public import DartLean.Slop.TauCetiBridge.Semiperfect

@[expose] public section

/-! # Right seriality and the right CS property in reversible left serial rings

Reversibility makes the serial factors central. Right CS makes every local factor
right uniform. In a factor, right linear compactness gives a simultaneous best approximation
of `a` by `bR` after multiplying on the left. If `aR` and `bR` are incomparable, subtracting
the approximant, with the appropriate choice of orientation, makes their generators
incomparable after any left multiplication that kills neither. Right uniformity gives
a nonzero overlap, and reversibility translates this into a contradiction.

Conversely, an Abelian serial ring is a product of chain rings on the serial side and
hence CS on that side. No published source for the forward
implication is known.
-/

namespace DartLean

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem leftCompare (hchain : P_76.left R) (a b : R) :
    (∃ r, a = r * b) ∨ ∃ r, b = r * a := by
  rcases hchain (Ideal.span {a}) (Ideal.span {b}) with hab | hba
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hab (Ideal.mem_span_singleton_self _))
    exact Or.inl ⟨r, hr.symm⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hba (Ideal.mem_span_singleton_self _))
    exact Or.inr ⟨r, hr.symm⟩

private def approximable (hchain : P_76.left R) (a b : R) : Ideal R where
  carrier := {t | ∃ c : R, t * a = t * b * c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro t s ⟨c, hc⟩ ⟨d, hd⟩
    rcases leftCompare hchain t s with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨d, by rw [← add_one_mul, mul_assoc (r + 1), hd, ← mul_assoc, ← mul_assoc]⟩
    · exact ⟨c, by rw [← one_add_mul, mul_assoc (1 + r), hc, ← mul_assoc, ← mul_assoc]⟩
  smul_mem' := by
    rintro r t ⟨c, hc⟩
    exact ⟨c, by simp only [smul_eq_mul, mul_assoc, ← hc]⟩

private theorem bestApproximation (hchain : P_76.left R) (hc : P_170.right R) (a b : R) :
    ∃ c : R, ∀ t : R, t * (a - b * c) = 0 ↔ t ∈ approximable hchain a b := by
  classical
  let U := approximable hchain a b
  have cmp (x y : U) := hchain (Ideal.span {(x : R)}) (Ideal.span {(y : R)})
  obtain ⟨c, h⟩ := SerialUniformGraph.solvesMultipliers_of_compact hc U b a (by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨y, _, hmax⟩ := s.exists_maximalFor (fun x : U => Ideal.span {(x : R)}) hs
      obtain ⟨c, hy⟩ := y.property
      refine ⟨c, fun x hx => ?_⟩
      have hxy := (cmp x y).elim id (hmax hx)
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hxy (Ideal.mem_span_singleton_self _))
      simpa only [← hr, mul_assoc] using congrArg (r * ·) hy.symm
    · exact ⟨0, fun x hx => (hs ⟨x, hx⟩).elim⟩) cmp
  refine ⟨c, fun t => ?_⟩
  rw [mul_sub, sub_eq_zero, ← mul_assoc]
  exact ⟨fun ht => ⟨c, ht⟩, fun ht => (h t ht).symm⟩

private theorem compareRight (hchain : P_76.left R) [IsLocalRing R] (hc : P_170.right R)
    (hu : PIRUniform.RightUniform R) (hr : P_35 R) {a b : R}
    (hba : approximable hchain b a ≤ approximable hchain a b) :
    (∃ c, a = b * c) ∨ ∃ c, b = a * c := by
  by_contra! h
  obtain ⟨c, hc⟩ := bestApproximation hchain hc a b
  let d := a - b * c
  have ha : a = d + b * c := (sub_add_cancel a (b * c)).symm
  have hd : d ≠ 0 := fun hzero => h.1 c (by simpa [hzero] using ha)
  have hb : b ≠ 0 := fun hzero => h.2 0 (by simp [hzero])
  have hdflag (t g : R) (ht : t * d = t * b * g) : t * d = 0 := by
    apply (hc t).mpr
    exact ⟨g + c, by rw [ha, mul_add t, ← mul_assoc t, ht, mul_add]⟩
  have hbflag (t w : R) (ht : t * b = t * d * w) : t * b = 0 := by
    have hta : t * a = t * d * (1 + w * c) := by
      conv_lhs => rw [ha]
      rw [mul_add t, ← mul_assoc t b, ht, mul_add, mul_one, mul_assoc (t * d)]
    have hu' : IsUnit (1 + w * c) ∨ IsUnit (w * c) := by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-(w * c)) with hneg | hadd
      · exact Or.inr ((IsUnit.neg_iff _).mp hneg)
      · exact Or.inl (by simpa using hadd)
    rcases hu' with hunit | hunit
    · obtain ⟨v, hv⟩ := hunit.exists_right_inv
      have hm : t * b = t * a * (v * w) := by
        rw [hta, ← mul_assoc, mul_assoc (t * d), hv, mul_one, ht]
      have htd := (hc t).mpr (hba ⟨v * w, hm⟩)
      rw [ht, htd, zero_mul]
    · obtain ⟨v, hv⟩ := hunit.exists_right_inv
      have htd : t * d = t * b * (c * v) := by
        rw [ht, mul_assoc (t * d), ← mul_assoc w, hv, mul_one]
      rw [ht, hdflag t (c * v) htd, zero_mul]
  obtain ⟨x, y, hxy, hdx⟩ := hu d b hd hb
  rcases leftCompare hchain y x with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · have hz : (d - b * g) * x = 0 := by rw [sub_mul, hxy, mul_assoc, sub_self]
    have hxd : x * d = x * b * g := by
      have := hr _ _ hz
      rwa [mul_sub, sub_eq_zero, ← mul_assoc] at this
    exact hdx (hr _ _ (hdflag x g hxd))
  · have hz : (b - d * g) * y = 0 := by rw [sub_mul, mul_assoc, hxy, sub_self]
    have hyb : y * b = y * d * g := by
      have := hr _ _ hz
      rwa [mul_sub, sub_eq_zero, ← mul_assoc] at this
    exact hdx (hxy.trans (hr _ _ (hbflag y g hyb)))

private theorem rightChain (hchain : P_76.left R) [IsLocalRing R] (hc : P_170.right R)
    (hu : PIRUniform.RightUniform R) (hr : P_35 R) : P_76.right R := by
  have cmp (a b : R) : (∃ c, a = b * c) ∨ ∃ c, b = a * c := by
    rcases hchain (approximable hchain b a) (approximable hchain a b) with h | h
    · exact compareRight hchain hc hu hr h
    · exact (compareRight hchain hc hu hr h).symm
  intro I J
  by_cases hIJ : I ≤ J
  · exact Or.inl hIJ
  · obtain ⟨a, haI, haJ⟩ := IsConcreteLE.not_le_iff_exists.mp hIJ
    right
    intro b hbJ
    rcases cmp a.unop b.unop with ⟨c, h⟩ | ⟨c, h⟩
    · have heq : a = op c * b := congrArg op h
      exact (haJ (heq ▸ J.mul_mem_left (op c) hbJ)).elim
    · have heq : b = op c * a := congrArg op h
      exact heq ▸ I.mul_mem_left (op c) haI

private theorem nonempty_factors [Nontrivial R] {n : ℕ} {e : Fin n → R}
    (he : CompleteOrthogonalIdempotents e) : Nonempty (Fin n) := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  have hs := he.complete
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
  exact zero_ne_one hs

private theorem rightSerial_of_cs [Nontrivial R] (hs : P_77.left R) (hc : P_170.right R)
    (hr : P_35 R) (hcs : P_110.right R) : P_77.right R := by
  obtain ⟨n, e, he, hlocal⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (T_75 (Or.inl hs))
  let C (i : Fin n) := (he.idem i).Corner
  have hcent (i : Fin n) : IsMulCentral (e i) :=
    Semigroup.mem_center_iff.mpr fun r => (T_180 (T_179 hr) (e i) (he.idem i) r).symm
  let E := he.ringEquivOfIsMulCentral hcent
  let _ := nonempty_factors he
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_77 (fun i => (C i)ᵐᵒᵖ)
    ((RingEquiv.op E).trans (RingEquiv.piMulOpposite C)) fun i => ?_
  let ei := he.idem i
  obtain ⟨_, hl⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let : IsLocalRing (C i) := hl
  have hchain : P_76.left (C i) := T_71.mpr ⟨hl, MP_7_P_77 ei hs⟩
  have hcompact : P_170.right (C i) :=
    P_170.well_defined (RingRelationMeta.cornerOp ei).symm
      (MP_7_P_170 (RingRelationMeta.idemOp ei) hc)
  have hu : PIRUniform.RightUniform (C i) := PIRUniform.rightUniform_factor C
    (P_110.well_defined (RingEquiv.op E) hcs) i fun _ h => h.eq_zero_or_eq_one_of_isLocalRing
  exact (T_71.mp (rightChain hchain hcompact hu (MP_7_P_35 ei hr))).2

private theorem leftCS_of_abelian_serial [Nontrivial R] (hs : P_77.left R) (ha : P_40 R) :
    P_110.left R := by
  obtain ⟨n, e, he, hlocal⟩ :=
    DuoPInjective.exists_completeOrthogonalIdempotents_of_P_25 (T_75 (Or.inl hs))
  have hcent (i : Fin n) : IsMulCentral (e i) :=
    Semigroup.mem_center_iff.mpr fun r => (ha (e i) (he.idem i) r).symm
  let _ := nonempty_factors he
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_110
    (fun i => (he.idem i).Corner) (he.ringEquivOfIsMulCentral hcent) fun i => ?_
  obtain ⟨_, hl⟩ := isLocalIdempotent_iff.mp (hlocal i)
  let _ := hl
  have hchain := (T_71 (R := (he.idem i).Corner)).mpr ⟨hl, MP_7_P_77 (he.idem i) hs⟩
  refine fun I hI => ⟨⊤, ⟨⊥, isCompl_top_bot⟩, le_top, fun J _ hJ hIJ => ?_⟩
  rcases hchain I J with h | h
  · exact hI (by simpa [inf_eq_left.mpr h] using hIJ)
  · exact hJ (by simpa [inf_eq_right.mpr h] using hIJ)

/-- Right CS is equivalent to right seriality under left seriality, right linear compactness,
and reversibility. -/
@[dart_ring_theorem]
theorem T_101549 [Nontrivial R] :
    (P_77.left R ∧ P_170.right R ∧ P_35 R) ∧ P_110.right R ↔
      (P_77.left R ∧ P_170.right R ∧ P_35 R) ∧ P_77.right R :=
  and_congr_right_iff.mpr fun ⟨hs, hc, hr⟩ =>
    ⟨rightSerial_of_cs hs hc hr, fun h => leftCS_of_abelian_serial (R := Rᵐᵒᵖ) h
      (P_40.symmetric (T_180 (T_179 hr)))⟩

/-- Opposite-ring form of `T_101549`. -/
theorem T_101549_right [Nontrivial R] :
    (P_77.right R ∧ P_170.left R ∧ P_35 R) ∧ P_110.left R ↔
      (P_77.right R ∧ P_170.left R ∧ P_35 R) ∧ P_77.left R :=
  and_congr_right_iff.mpr fun ⟨hs, hc, hr⟩ =>
    ⟨fun h => (RingProperty.left_iff_right_op R).mpr
      (rightSerial_of_cs (R := Rᵐᵒᵖ) hs ((RingProperty.left_iff_right_op R).mp hc)
        (P_35.symmetric hr) ((RingProperty.left_iff_right_op R).mp h)), fun h => leftCS_of_abelian_serial h (T_180 (T_179 hr))⟩

end DartLean
