module

public import DartLean.Slop.CSContinuous.FIInjectiveCS
public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.Injectivity.PInjectiveC2
public import DartLean.Slop.RingProperties.P_110.Meta

@[expose] public section

universe u

namespace DartLean

/-! # `T_100750` — right FI-injective ∧ left Kasch ⟹ semiperfect ∧ right continuous

Note the mixed sides: FI on one side, Kasch on the other.

**Proof** (left-handed, `T_100750_left`).  The method of
Nicholson–Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158, CUP (2003),
Proposition 6.36, with left FI replacing right simple-injectivity.
1. *Annihilator lemma* (`FICS.eq_zero_of_mul_rightAnnihilator`): if `K ⊕ C` is essential, then
   `l(r(K) + r(C)) = 0`.  A nonzero `x` killing `r(K) + r(C)` has a nonzero multiple
   `z = k + c ∈ K ⊕ C`; FI on `K ⊕ Rc → Rc` gives `y ∈ r(K)` with `c y = c`, so `c = z y = 0`;
   likewise `k = 0`.
2. Given `P ∩ Q = 0`, enlarge to mutual complements `K ⊇ P`, `C ⊇ Q`.  If `r(K) + r(C) ≠ R`,
   it lies in a maximal right ideal `T`, and right Kasch gives `0 ≠ y` with `y T = 0`,
   contradicting this lemma.  So `r(P) + r(Q) = R` (N–Y Thm 6.31 (4),
   `FICS.isAnnSplitRing_of_P_81_right`).
3. N–Y Thm 6.31 (4) ⟹ (1): left quasi-continuous, in particular left CS (`p109_of_annSplit`).
4. Left CS ∧ right Kasch ⟹ semiperfect (N–Y Lemma 4.1 / Thm 4.10,
   `KaschCS.P_25_of_P_110_left_of_P_81_right`).
5. FI ⟹ P-injective (`T_160`) ⟹ C2 (`isC2Ring_of_P_95_left`), so left continuous.

**Citation.** None: N–Y Prop. 6.36 needs right Kasch *and* right simple-injectivity on the side
opposite to FI here; this lemma is this project's own.
-/

open MulOpposite

variable {R : Type u} [Ring R]

/-- **T_100750, left-handed version** (`2:108 ∧ 3:81 ⟹ 0:25 ∧ 2:92`), also giving left
quasi-continuity. -/
theorem T_100750_left' (h : P_108.left R) (h81 : P_81.right R) :
    P_25 R ∧ P_92.left R ∧ P_109.left R := by
  have hsplit := FICS.isAnnSplitRing_of_P_81_right h h81
  have hcs := isCSRing_of_annSplit hsplit
  exact ⟨KaschCS.P_25_of_P_110_left_of_P_81_right (P_110_of_isCSRing hcs) h81,
    ⟨hcs, isC2Ring_of_P_95_left (T_160 h)⟩, p109_of_annSplit hsplit⟩

/-- **T_100750, left-handed version** (`2:108 ∧ 3:81 ⟹ 0:25 ∧ 2:92`). -/
theorem T_100750_left : P_108.left R ∧ P_81.right R → P_25 R ∧ P_92.left R := fun ⟨h, h81⟩ =>
  ⟨(T_100750_left' h h81).1, (T_100750_left' h h81).2.1⟩

/-- **T_100750** (matching `T_100750/LOG.yaml`, side codes `3:108 ∧ 2:81 ⟹ 0:25 ∧ 3:92`):
*right FI-injective ∧ left Kasch ⟹ semiperfect ∧ right continuous.* -/
@[dart_ring_theorem]
theorem T_100750 : P_108.right R ∧ P_81.left R → P_25 R ∧ P_92.right R := by
  rintro ⟨h, h81⟩
  obtain ⟨h25, h92⟩ := T_100750_left (R := Rᵐᵒᵖ) ⟨h, RingProperty.right_op_of_left R h81⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_25).mpr h25, h92⟩

end DartLean
