module

public import DartLean.Slop.Injectivity.PerfectSimpleInjectiveCountable
public import DartLean.Slop.RingTheorems.T_106
public import DartLean.Slop.RingTheorems.T_463
public import DartLean.Slop.RingTheorems.T_618
public import DartLean.Slop.RingTheorems.T_93

@[expose] public section

universe u

namespace DartLean

/-! # `T_101346` — countable ∧ left perfect ∧ left Kasch ∧ left simple-injective ⟹ QF

Same-side companion of `T_101030` (where simple-injectivity is on the side opposite perfection).

**Proof.**
1. Left perfect ⟹ semiperfect (`T_106`).
2. **Counting** (`PerfectSICountable.exists_fg_of_countable`, applied to `R` itself): a countable,
   semiperfect, left Kasch, left simple-injective ring has `J ⊆ Σ_{x ∈ X} R x + J²` for a finite
   `X ⊆ J`.
3. **Nilpotence** (`PerfectSICountable.isNilpotent_of_fg_left`): `J` is left T-nilpotent (left
   perfect), so by König all words of some length `N` in `X` vanish
   (`PerfectSICountable.exists_words_eq_zero`), hence `J^{N+1} ⊆ J^{N+2}` by expanding
   `J^{k+1} = Σ_{|w|=k+1} R x_w + J^{k+2}`, and Nakayama for left T-nilpotent ideals gives
   `J^{N+1} = 0`.  So `R` is semiprimary (`T_93`).
4. Semiprimary ∧ left simple-injective ⟹ left self-injective (`T_463`), and a countable
   one-sided self-injective ring is QF (`T_618`, mirrored).

No citation: the literature gives the opposite-side statement
(Nicholson–Yousif, *Quasi-Frobenius Rings*, Theorem 6.53, formalized as `T_101030`), not this one.
-/

namespace PerfectSICountable

variable {R : Type u} [Ring R]

/-- The additive subgroup `Σ_{|w| = k} R x_w + J^{k+1}` (words multiplied on the left). -/
def wordSpanLeft (J : Ideal R) (X : Finset R) (k : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = k ∧ ∃ r, z = r * w.prod} ⊔
    (J ^ (k + 1)).toAddSubgroup

variable {J : Ideal R} [J.IsTwoSided] {X : Finset R}

theorem mem_wordSpanLeft (hX : ∀ x ∈ X, x ∈ J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, c x * x ∈ J ^ 2) :
    ∀ k : ℕ, ∀ y ∈ J ^ (k + 1), y ∈ wordSpanLeft J X (k + 1) := by
  have hstep : ∀ (k : ℕ) (w : List R), (∀ a ∈ w, a ∈ X) → w.length = k → ∀ j ∈ J,
      j * w.prod ∈ wordSpanLeft J X (k + 1) := by
    intro k w hw hlen j hj
    obtain ⟨c, hc⟩ := hgen j hj
    have hsplit : j * w.prod = ∑ x ∈ X, c x * (x :: w).prod +
        (j - ∑ x ∈ X, c x * x) * w.prod := by
      simp only [List.prod_cons, sub_mul, Finset.sum_mul, mul_assoc]
      abel
    rw [hsplit]
    refine add_mem (AddSubgroup.mem_sup_left (sum_mem fun x hx => AddSubgroup.subset_closure
      ⟨x :: w, ?_, by simp [hlen], c x, rfl⟩)) (AddSubgroup.mem_sup_right ?_)
    · intro a ha
      rcases List.mem_cons.mp ha with h | h
      · rw [h]; exact hx
      · exact hw a h
    · change _ ∈ J ^ (k + 1 + 1)
      have hw' : w.prod ∈ J ^ k :=
        hlen ▸ Ideal.list_prod_mem_pow (l := w) fun a ha => hX a (hw a ha)
      rw [show k + 1 + 1 = 2 + k by ring, Ideal.IsTwoSided.pow_add]
      exact Submodule.mul_mem_mul hc hw'
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [zero_add, Submodule.pow_one] at hy
    simpa using hstep 0 [] (by simp) rfl y hy
  | succ k ih =>
    intro y hy
    rw [show k + 1 + 1 = 1 + (k + 1) by ring, Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun _ _ => add_mem)
    obtain ⟨g, hg, q, hq, rfl⟩ := AddSubgroup.mem_sup.mp (ih b hb)
    rw [mul_add]
    clear hb
    refine add_mem ?_ (AddSubgroup.mem_sup_right ?_)
    · induction hg using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨w, hw, hlen, r, rfl⟩ := hz
        rw [← mul_assoc]
        exact hstep (k + 1) w hw hlen _ (Ideal.mul_mem_right r J ha)
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact neg_mem hx
    · change a * q ∈ J ^ (k + 1 + 1 + 1)
      rw [show k + 1 + 1 + 1 = 1 + (k + 1 + 1) by ring, Ideal.IsTwoSided.pow_add,
        Submodule.pow_one]
      exact Submodule.mul_mem_mul ha hq

/-- **Nilpotence from `J = F + J²`, left generators.**  A left T-nilpotent two-sided ideal `J`
with `J ⊆ Σ_{x ∈ X} R x + J²` (`X ⊆ J` finite) is nilpotent. -/
theorem isNilpotent_of_fg_left (hX : ∀ x ∈ X, x ∈ J) (hT : IsLeftTNilpotent J)
    (hgen : ∀ y ∈ J, ∃ c : R → R, y - ∑ x ∈ X, c x * x ∈ J ^ 2) : IsNilpotent J := by
  obtain ⟨N, hN⟩ := exists_words_eq_zero hX hT
  have hN1 : ∀ w : List R, (∀ a ∈ w, a ∈ X) → w.length = N + 1 → w.prod = 0 := by
    intro w hw hlen
    rw [← List.take_append_drop N w, List.prod_append,
      hN _ (fun a ha => hw a (List.mem_of_mem_take ha)) (by simp [hlen]), zero_mul]
  have hle : J ^ (N + 1) ≤ J ^ (N + 1 + 1) := by
    intro y hy
    have hy' := mem_wordSpanLeft hX hgen N y hy
    have hcl : AddSubgroup.closure {z | ∃ w : List R, (∀ a ∈ w, a ∈ X) ∧ w.length = N + 1 ∧
        ∃ r, z = r * w.prod} = ⊥ := by
      rw [AddSubgroup.closure_eq_bot_iff]
      rintro z ⟨w, hw, hlen, r, rfl⟩
      rw [hN1 w hw hlen, mul_zero]; rfl
    rw [wordSpanLeft, hcl, bot_sup_eq] at hy'
    exact hy'
  refine ⟨N + 1, ?_⟩
  rw [Submodule.zero_eq_bot]
  by_contra hne
  have : Nontrivial ↥(J ^ (N + 1)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine smul_top_ne_top_of_isLeftTNilpotent hT (M := ↥(J ^ (N + 1))) ?_
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : (z : R) ∈ J * J ^ (N + 1) := by
    rw [← Ideal.IsTwoSided.pow_succ]; exact hle z.property
  have hmulle : J * J ^ (N + 1) ≤ J ^ (N + 1) :=
    Submodule.mul_le.mpr fun a _ b hb => Ideal.mul_mem_left _ a hb
  have key : ∀ y (hy : y ∈ J * J ^ (N + 1)) (hy' : y ∈ J ^ (N + 1)),
      (⟨y, hy'⟩ : ↥(J ^ (N + 1))) ∈ J • (⊤ : Submodule R ↥(J ^ (N + 1))) := by
    intro y hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      intro _
      exact Submodule.smul_mem_smul ha (Submodule.mem_top : (⟨b, hb⟩ : ↥(J ^ (N + 1))) ∈ ⊤)
    | add x hx y hy ihx ihy =>
      intro _
      exact add_mem (ihx (hmulle hx)) (ihy (hmulle hy))
  exact key _ hz z.property

/-- Left perfect ∧ left Kasch ∧ left simple-injective ∧ countable ⟹ semiprimary. -/
theorem P_20_of_P_107_left_of_P_82_left (h149 : P_149 R) (h107 : P_107.left R)
    (h82 : P_82.left R) (h81 : P_81.left R) : P_20 R := by
  classical
  have : Countable R := h149
  have h25 : P_25 R := T_106 (Or.inl h82)
  obtain ⟨X, hXJ, hXspan⟩ := exists_fg_of_countable h107 h25 h81
  have hnil : IsNilpotent (Ring.jacobson R) := by
    refine isNilpotent_of_fg_left hXJ h82.2 fun y hy => ?_
    obtain ⟨a, ha, q, hq, haq⟩ := Submodule.mem_sup.mp (hXspan hy)
    obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp ha
    refine ⟨g, ?_⟩
    have : ∑ x ∈ X, g x * x = a := by rw [← hg]; rfl
    rw [this, ← haq, add_sub_cancel_left]
    exact hq
  exact T_93.mpr ⟨hnil, h82.1⟩

end PerfectSICountable

variable {R : Type u} [Ring R]

/-- **T_101346**: countable ∧ left perfect ∧ left Kasch ∧ left simple-injective ⟹ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_101346 : P_149 R ∧ P_82.left R ∧ P_81.left R ∧ P_107.left R → P_19 R := by
  rintro ⟨h149, h82, h81, h107⟩
  have h20 : P_20 R := PerfectSICountable.P_20_of_P_107_left_of_P_82_left h149 h107 h82 h81
  have h80 : P_80.left R := T_463 ⟨h20, h107⟩
  have h149' : P_149 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_149).mp h149
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_618 (R := Rᵐᵒᵖ) ⟨h149', (RingProperty.left_iff_right_op R).mp h80⟩)

/-- Mirror of `T_101346`: countable ∧ right perfect ∧ right Kasch ∧ right simple-injective ⟹ QF. -/
theorem T_101346_right : P_149 R ∧ P_82.right R ∧ P_81.right R ∧ P_107.right R → P_19 R := by
  rintro ⟨h149, h82, h81, h107⟩
  have h149' : P_149 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_149).mp h149
  exact (SymmetricRingProperty.symmetric_iff' R P_19).mpr (T_101346 (R := Rᵐᵒᵖ) ⟨h149', h82, h81, h107⟩)

end DartLean
