module

public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.CSContinuous.KaschCSSemiperfect
public import DartLean.Slop.CSContinuous.CSKaschSocle
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingProperties.P_110.Meta
public import DartLean.Slop.RingTheorems.T_121

@[expose] public section

universe u

namespace DartLean

/-! # Left dual + right Kasch ⟹ left quasi-continuous, semiperfect, essential left socle

Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), proof of Proposition 6.36 (1) ⟹ (2), mirrored to
the left and with "right simple-injective + right Kasch" replaced by the only consequence it is
used for, `lr(T) = T` for all left ideals `T` (`P_91.left`, N-Y Proposition 6.14(1); `T_230`):

* `isAnnSplitRing_of_P_91_left_of_P_81_right`: if `P ∩ Q = 0` then
  `l(r(P) + r(Q)) = lr(P) ∩ lr(Q) = P ∩ Q = 0`, so right Kasch forces `r(P) + r(Q) = R`
  (N-Y Theorem 6.31 condition (4));
* hence left quasi-continuous (`p109_of_annSplit`, N-Y Theorem 6.31 (4) ⟹ (1)), so left CS;
* left CS + right Kasch ⟹ semiperfect (`KaschCS`, N-Y Lemma 4.1 / Theorem 4.10);
* left dual ⟹ left Kasch (`T_121`), and left CS + left Kasch ⟹ essential left socle
  (`CSKasch.p99_p101_left_of_cs_kasch`, N-Y Corollary 7.32; replaces N-Y's Theorem 6.15). -/

open MulOpposite

namespace DualKasch

variable {R : Type u} [Ring R]

/-- **Left dual + right Kasch ⟹ N-Y Theorem 6.31 (4)** (left-handed): disjoint left ideals have
right annihilators summing to `R`. -/
theorem isAnnSplitRing_of_P_91_left_of_P_81_right (h91 : P_91.left R)
    (h81 : P_81.right R) : IsAnnSplitRing R := by
  classical
  intro P Q hPQ
  -- the right ideal `r(P) + r(Q)`, as a left ideal of `Rᵐᵒᵖ`
  let A : Ideal Rᵐᵒᵖ :=
    { carrier := {z | ∃ b c : R, (∀ x ∈ P, x * b = 0) ∧ (∀ x ∈ Q, x * c = 0) ∧ z.unop = b + c}
      add_mem' := by
        rintro _ _ ⟨b, c, hb, hc, h⟩ ⟨b', c', hb', hc', h'⟩
        refine ⟨b + b', c + c', fun x hx => ?_, fun x hx => ?_, ?_⟩
        · rw [mul_add, hb x hx, hb' x hx, add_zero]
        · rw [mul_add, hc x hx, hc' x hx, add_zero]
        · rw [unop_add, h, h']; abel
      zero_mem' := ⟨0, 0, fun _ _ => mul_zero _, fun _ _ => mul_zero _, by simp⟩
      smul_mem' := by
        rintro s _ ⟨b, c, hb, hc, h⟩
        refine ⟨b * s.unop, c * s.unop, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · rw [← mul_assoc, hb x hx, zero_mul]
        · rw [← mul_assoc, hc x hx, zero_mul]
        · rw [smul_eq_mul, unop_mul, h, add_mul] }
  by_cases hA : A = ⊤
  · obtain ⟨b, c, hb, hc, h⟩ : op (1 : R) ∈ A := hA ▸ Submodule.mem_top
    exact ⟨b, c, hb, hc, by simpa using h⟩
  obtain ⟨T, hT, hAT⟩ := Ideal.exists_le_maximal A hA
  obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hT
  -- `x := y.unop` kills `r(P)` and `r(Q)` from the left, so lies in `lr(P) ∩ lr(Q) = P ∩ Q`.
  have hkill : ∀ b c : R, (∀ x ∈ P, x * b = 0) → (∀ x ∈ Q, x * c = 0) →
      y.unop * (b + c) = 0 := fun b c hb hc => by
    have := hy (op (b + c)) (hAT ⟨b, c, hb, hc, rfl⟩)
    simpa using congrArg unop this
  have hP : y.unop ∈ P := by
    have := h91 P
    rw [← SetLike.mem_coe, ← this]
    intro z hz
    simpa using hkill z 0 hz (fun _ _ => mul_zero _)
  have hQ : y.unop ∈ Q := by
    have := h91 Q
    rw [← SetLike.mem_coe, ← this]
    intro z hz
    simpa using hkill 0 z (fun _ _ => mul_zero _) hz
  have : y.unop = 0 := by
    have := hPQ.le_bot ⟨hP, hQ⟩
    simpa using this
  exact (hy0 (unop_injective (by simpa using this))).elim

/-- Left dual + right Kasch ⟹ left quasi-continuous. -/
theorem P_109_left_of_P_91_left_of_P_81_right (h91 : P_91.left R)
    (h81 : P_81.right R) : P_109.left R :=
  p109_of_annSplit (isAnnSplitRing_of_P_91_left_of_P_81_right h91 h81)

/-- Left dual + right Kasch ⟹ left CS. -/
theorem P_110_left_of_P_91_left_of_P_81_right (h91 : P_91.left R)
    (h81 : P_81.right R) : P_110.left R :=
  P_110_of_isCSRing (isCSRing_of_annSplit (isAnnSplitRing_of_P_91_left_of_P_81_right h91 h81))

/-- **Left dual + right Kasch ⟹ semiperfect, essential (and finitely generated) left socle, left
quasi-continuous.**  (N-Y Prop. 6.36 (1) ⟹ (2) mirrored, with `P_91.left` in place of
"simple-injective + Kasch".) -/
theorem P_25_P_101_left_of_P_91_left_of_P_81_right (h91 : P_91.left R)
    (h81 : P_81.right R) : P_25 R ∧ P_101.left R ∧ P_109.left R := by
  have h110 := P_110_left_of_P_91_left_of_P_81_right h91 h81
  exact ⟨KaschCS.P_25_of_P_110_left_of_P_81_right h110 h81,
    (CSKasch.p99_p101_left_of_cs_kasch h110 (T_121 h91)).2,
    P_109_left_of_P_91_left_of_P_81_right h91 h81⟩

end DualKasch

end DartLean
