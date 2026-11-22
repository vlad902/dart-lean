module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_81.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.ChainConditions.PFSymmetry


@[expose] public section

/-! # `T_100789` — reversible ∧ left Kasch ∧ right quasi-duo ⟹ right Kasch

**Proof.**  Let `N` be a maximal right ideal.  By right quasi-duo `N` is two-sided, so `R ⧸ N` is
a ring with no nontrivial right ideals, i.e. a division ring: if `a ∉ N` then `a b ≡ 1` for some
`b ∉ N`, `b c ≡ 1` for some `c`, and `a ≡ a b c ≡ c`, so `b a ≡ 1 (mod N)`.  Hence `N` is also a
maximal *left* ideal.  Left Kasch gives `y ≠ 0` with `N y = 0`; reversibility turns this into
`y N = 0`, so `N ⊆ r(y)` and `N` is the right annihilator of a nonzero element.  By
Nicholson–Yousif, *Quasi-Frobenius Rings*, Prop. 1.44 (`p81_left_of_forall_isMaximal_ann` on
`Rᵐᵒᵖ`), `R` is right Kasch.

Semicommutativity does not suffice for the last step (it gives `y R N = 0` only from `y N = 0`,
not from `N y = 0`).  Compare Lam–Dugas, *Quasi-duo rings and stable range descent* (J. Pure Appl.
Algebra 195 (2005)), Prop. 4.11: right Kasch + semicommutative ⟹ right quasi-duo.  No statement of this rule is known, so it is
uncited.
-/

universe u

open MulOpposite

namespace DartLean

namespace ReversibleKasch

variable {R : Type u} [Ring R]

/-- **Reversible + left Kasch + right quasi-duo ⟹ right Kasch.** -/
theorem P_81_right_of (h35 : ∀ a b : R, a * b = 0 → b * a = 0) (h81 : P_81.left R)
    (h96 : P_96.right R) : P_81.right R := by
  refine p81_left_of_forall_isMaximal_ann (R := Rᵐᵒᵖ) fun m hm => ?_
  -- `N = {r | op r ∈ m}` is a maximal right ideal; right quasi-duo makes it a left ideal.
  let N : Ideal R :=
    { carrier := {r | op r ∈ m}
      add_mem' := fun {a b} ha hb => by
        change op (a + b) ∈ m
        rw [op_add]
        exact m.add_mem ha hb
      zero_mem' := by
        change op (0 : R) ∈ m
        rw [op_zero]
        exact m.zero_mem
      smul_mem' := fun c r hr => by
        change op (c * r) ∈ m
        rw [op_mul]
        exact h96 m hm _ hr _ }
  have hmemN : ∀ r, r ∈ N ↔ op r ∈ m := fun _ => Iff.rfl
  have hNr : ∀ r s, r ∈ N → r * s ∈ N := fun r s hr => by
    rw [hmemN, op_mul]
    exact m.mul_mem_left _ hr
  have hinv : ∀ a, a ∉ N → ∃ b, a * b - 1 ∈ N := by
    intro a ha
    obtain ⟨y, i, hi, hyi⟩ := hm.exists_inv (x := op a) ha
    refine ⟨y.unop, ?_⟩
    have e : a * y.unop - 1 = -i.unop := by
      have := congrArg unop hyi
      rw [unop_add, unop_mul, unop_op, unop_one] at this
      rw [← this]
      abel
    rw [e]
    exact N.neg_mem ((hmemN _).2 (by simpa using hi))
  have hNmax : N.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    have h1N : (1 : R) ∉ N := fun h1 =>
      hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa [hmemN] using h1))
    refine ⟨h1N, fun J a hNJ haN haJ => ?_⟩
    obtain ⟨b, hb⟩ := hinv a haN
    have hbN : b ∉ N := fun hbN => h1N (by
      have e : (1 : R) = a * b - (a * b - 1) := by abel
      rw [e]
      exact N.sub_mem (N.mul_mem_left _ hbN) hb)
    obtain ⟨c, hc⟩ := hinv b hbN
    have hba : b * a - 1 ∈ N := by
      have e : b * a - 1 = b * (-(a * (b * c - 1)) + (a * b - 1) * c) + (b * c - 1) := by
        noncomm_ring
      rw [e]
      exact N.add_mem (N.mul_mem_left _ (N.add_mem (N.neg_mem (N.mul_mem_left _ hc))
        (hNr _ _ hb))) hc
    have e : (1 : R) = b * a - (b * a - 1) := by abel
    rw [e]
    exact J.sub_mem (J.mul_mem_left _ haJ) (hNJ hba)
  obtain ⟨y, hy0, hy⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hNmax
  refine ⟨op y, by simpa using hy0, fun x hx => ?_⟩
  have hyx : y * x.unop = 0 := h35 _ _ (hy x.unop ((hmemN _).2 (by simpa using hx)))
  rw [← op_unop x, ← op_mul, hyx, op_zero]

end ReversibleKasch

variable {R : Type u} [Ring R]

/-- **T_100789** (matching `T_100789/LOG.yaml`, side codes `0:35 ∧ 2:81 ∧ 3:96 ⟹ 3:81`):
*reversible ∧ left Kasch ∧ right quasi-duo ⟹ right Kasch.* -/
@[dart_ring_theorem]
theorem T_100789 : P_35 R ∧ P_81.left R ∧ P_96.right R → P_81.right R :=
  fun ⟨h35, h81, h96⟩ => ReversibleKasch.P_81_right_of h35 h81 h96

/-- **T_100789, mirror** (`0:35 ∧ 3:81 ∧ 2:96 ⟹ 2:81`): *reversible ∧ right Kasch ∧ left quasi-duo ⟹
left Kasch.* -/
theorem T_100789_mirror : P_35 R ∧ P_81.right R ∧ P_96.left R → P_81.left R := by
  rintro ⟨h35, h81, h96⟩
  have := T_100789 (R := Rᵐᵒᵖ)
    ⟨P_35.symmetric h35, h81, RingProperty.right_op_of_left R h96⟩
  exact (RingProperty.left_iff_right_op R).2 this

end DartLean
