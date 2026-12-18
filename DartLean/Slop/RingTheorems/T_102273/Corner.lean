module

public import DartLean.Slop.RingTheorems.T_102273.Duals
public import DartLean.Slop.RingProperties.P_70.Meta
public import DartLean.Slop.Framework.ProdRingProperty
public import DartLean.Slop.Framework.RingRelationMeta
public import TauCeti.RingTheory.Jacobson.Basic

/-! # The endomorphism ring of a left ideal of a hereditary Ore domain

Part of the formalization of `T_102273`, in the A-form of `Duals.lean`: `A` is a left Ore domain
with division ring of left fractions `Q A`, and `P` is a nonzero finitely generated left ideal.

`endo P = {q ∈ Q | P q ⊆ P}` is a subring of `Q` isomorphic to `End_A(P)ᵐᵒᵖ` (every endomorphism
of `P` is a right multiplication, `exists_mul_eq_of_linearMap`). This file proves:

* `endo_P_69_left`: `endo P` is a left Ore domain. For `x, s ∈ endo P`, `s ≠ 0`, a common left
  multiple comes from `v (x s⁻¹) ∈ endo P` for `v = ι (b d p)`, where `0 ≠ p ∈ P`, `ι d` clears
  the denominator of `p x s⁻¹` and `b` is a left Ore multiplier against `p`.
* `endo_P_70_right`: `endo P` is right hereditary. With a dual basis `∑ q_k p_k = 1` of `P`, the
  matrix `E = (p_k q_l)` is idempotent in `Mₙ(A)` and `c ↦ (p_k c q_l)` is a ring isomorphism
  `endo P ≃+* E Mₙ(A) E` (`endoEquivCorner`), so this follows from `MP_2_P_70` (matrix rings) and
  `MP_7_P_70` (corners), both applied in the opposite ring.
* `mem_jacobson_endo`: if `P c ⊆ J(A) P` then `c ∈ J(endo P)`. For every `y`, `d = y c` also
  satisfies `P d ⊆ J(A) P`, so `P = P (1 + d) + J(A) P`, and Nakayama's lemma gives
  `P = P (1 + d)`; hence `(1 + d)⁻¹ ∈ endo P`.

The hereditary transfer is the classical fact that the endomorphism ring of a finitely generated
projective module over a hereditary ring is hereditary (a corner of a matrix ring), see
T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, (2.35)/(18.33).
-/

@[expose] public section

universe u

namespace DartLean.HeredOre

open OreLocalization MulOpposite

variable {A : Type u} [Ring A] [OreLocalization.OreSet (nonZeroDivisors A)]

/-- The endomorphism ring `{q ∈ Q | P q ⊆ P}` of a left ideal `P` (it is `End_A(P)ᵐᵒᵖ`). -/
def endo (P : Ideal A) : Subring (Q A) where
  carrier := {q | ∀ p ∈ P, ι p * q ∈ ι '' (P : Set A)}
  one_mem' p hp := ⟨p, hp, by simp⟩
  mul_mem' {a b} ha hb p hp := by
    obtain ⟨x, hx, hxe⟩ := ha p hp
    obtain ⟨y, hy, hye⟩ := hb x hx
    exact ⟨y, hy, by rw [← mul_assoc, ← hxe, hye]⟩
  zero_mem' p _ := ⟨0, P.zero_mem, by simp⟩
  add_mem' {a b} ha hb p hp := by
    obtain ⟨x, hx, hxe⟩ := ha p hp
    obtain ⟨y, hy, hye⟩ := hb p hp
    exact ⟨x + y, P.add_mem hx hy, by rw [map_add, hxe, hye, mul_add]⟩
  neg_mem' {a} ha p hp := by
    obtain ⟨x, hx, hxe⟩ := ha p hp
    exact ⟨-x, P.neg_mem hx, by rw [map_neg, hxe, mul_neg]⟩

namespace Descent

theorem mem_endo {P : Ideal A} {q : Q A} :
    q ∈ endo P ↔ ∀ p ∈ P, ι p * q ∈ ι '' (P : Set A) := Iff.rfl

variable {P : Ideal A}

/-- `q p ∈ endo P` for `q ∈ dual P` and `p ∈ P`. -/
theorem dual_mul_mem_endo {q : Q A} (hq : q ∈ dual P) {p : A} (hp : p ∈ P) :
    q * ι p ∈ endo P := fun p' hp' => by
  obtain ⟨x, hx⟩ := hq p' hp'
  exact ⟨x * p, P.mul_mem_left x hp, by rw [map_mul, hx, mul_assoc]⟩

theorem ι_mem_endo {p : A} (hp : p ∈ P) : ι p ∈ endo P := by
  simpa using dual_mul_mem_endo (one_mem_dual P) hp

/-- `q a p ∈ endo P` for `q ∈ dual P`, `a ∈ A` and `p ∈ P`. -/
theorem dual_mul_mul_mem_endo {q : Q A} (hq : q ∈ dual P) (a : A) {p : A} (hp : p ∈ P) :
    q * ι a * ι p ∈ endo P :=
  dual_mul_mem_endo (mul_mem_dual hq a) hp

/-- `p c q ∈ A` for `p ∈ P`, `c ∈ endo P` and `q ∈ dual P`. -/
theorem mul_mul_dual_mem {c : Q A} (hc : c ∈ endo P) {p : A} (hp : p ∈ P) {q : Q A}
    (hq : q ∈ dual P) : ι p * c * q ∈ Set.range ι := by
  obtain ⟨x, hx, hxe⟩ := hc p hp
  rw [← hxe]
  exact hq x hx

/-- The element `q a p` of `endo P`. -/
def qap {q : Q A} (hq : q ∈ dual P) (a : A) {p : A} (hp : p ∈ P) : endo P :=
  ⟨q * ι a * ι p, dual_mul_mul_mem_endo hq a hp⟩

@[simp] theorem qap_val {q : Q A} (hq : q ∈ dual P) (a : A) {p : A} (hp : p ∈ P) :
    (qap hq a hp : Q A) = q * ι a * ι p := rfl

/-- Sandwiching by a dual basis: `∑ₖ ∑ₗ q_k (p_k c q_l) p_l = c`. -/
theorem sum_sum_sandwich {n : ℕ} {p : Fin n → A} {q : Fin n → Q A}
    (hpq : ∑ k, q k * ι (p k) = 1) (c : Q A) :
    ∑ k, ∑ l, q k * (ι (p k) * c * q l) * ι (p l) = c := by
  have : ∑ k, ∑ l, q k * (ι (p k) * c * q l) * ι (p l) =
      (∑ k, q k * ι (p k)) * c * (∑ l, q l * ι (p l)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [this, hpq, one_mul, mul_one]

/-- Every element of `Q` becomes integral after a nonzero left factor. -/
theorem exists_ι_mul_eq [Nontrivial A] (z : Q A) : ∃ d r : A, d ≠ 0 ∧ ι d * z = ι r := by
  induction z using OreLocalization.ind with
  | _ r s => exact ⟨s, r, nonZeroDivisors.coe_ne_zero s, OreLocalization.mul_cancel⟩

end Descent

open Descent

namespace Descent

variable {P : Ideal A} {n : ℕ} {p : Fin n → A} {q : Fin n → Q A}

/-- The idempotent matrix `E = (p_k q_l)` of a dual basis. -/
theorem exists_idemMatrix (hp : ∀ k, p k ∈ P) (hq : ∀ k, q k ∈ dual P)
    (hpq : ∑ k, q k * ι (p k) = 1) :
    ∃ E : Matrix (Fin n) (Fin n) A, (∀ k l, ι (E k l) = ι (p k) * q l) ∧ IsIdempotentElem E := by
  choose e he using fun k l => hq l (p k) (hp k)
  refine ⟨Matrix.of e, he, ?_⟩
  ext i j
  apply ι_injective
  rw [Matrix.mul_apply, map_sum]
  simp only [Matrix.of_apply, map_mul, he]
  calc ∑ m, ι (p i) * q m * (ι (p m) * q j) = ι (p i) * (∑ m, q m * ι (p m)) * q j := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [hpq, mul_one]

/-- **`endo P ≃+* E Mₙ(A) E`** for the idempotent matrix `E` of a dual basis. -/
noncomputable def endoEquivCorner (hp : ∀ k, p k ∈ P) (hq : ∀ k, q k ∈ dual P)
    (hpq : ∑ k, q k * ι (p k) = 1) {E : Matrix (Fin n) (Fin n) A}
    (hE : ∀ k l, ι (E k l) = ι (p k) * q l) (hEi : IsIdempotentElem E) :
    endo P ≃+* hEi.Corner :=
  have hF : ∀ (c : endo P) k l, ∃ a, ι a = ι (p k) * (c : Q A) * q l :=
    fun c k l => mul_mul_dual_mem c.property (hp k) (hq l)
  let F : endo P → Matrix (Fin n) (Fin n) A := fun c => Matrix.of fun k l => (hF c k l).choose
  have hFs : ∀ c k l, ι (F c k l) = ι (p k) * (c : Q A) * q l := fun c k l => (hF c k l).choose_spec
  have hmem : ∀ c, F c ∈ Subsemigroup.corner E := fun c => by
    refine (Subsemigroup.mem_corner_iff hEi).mpr ⟨?_, ?_⟩
    · ext i j
      apply ι_injective
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul, hE, hFs]
      calc ∑ m, ι (p i) * q m * (ι (p m) * c * q j)
          = ι (p i) * (∑ m, q m * ι (p m)) * (c * q j) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by rw [hpq, mul_one, mul_assoc]
    · ext i j
      apply ι_injective
      rw [Matrix.mul_apply, map_sum]
      simp only [map_mul, hE, hFs]
      calc ∑ m, ι (p i) * c * q m * (ι (p m) * q j)
          = ι (p i) * c * (∑ m, q m * ι (p m)) * q j := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by rw [hpq, mul_one]
  have hG : ∀ X : Matrix (Fin n) (Fin n) A,
      ∑ k, ∑ l, q k * ι (X k l) * ι (p l) ∈ endo P := fun X =>
    Subring.sum_mem _ fun k _ => Subring.sum_mem _ fun l _ => dual_mul_mul_mem_endo (hq k) _ (hp l)
  { toFun := fun c => ⟨F c, hmem c⟩
    invFun := fun X => ⟨∑ k, ∑ l, q k * ι (X.val k l) * ι (p l), hG X.val⟩
    left_inv := fun c => by
      apply Subtype.ext
      change ∑ k, ∑ l, q k * ι (F c k l) * ι (p l) = (c : Q A)
      simp only [hFs]
      exact sum_sum_sandwich hpq c
    right_inv := fun X => by
      obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff hEi).mp X.property
      apply Subtype.ext
      change F _ = X.val
      ext i j
      apply ι_injective
      rw [hFs]
      change ι (p i) * (∑ k, ∑ l, q k * ι (X.val k l) * ι (p l)) * q j = _
      conv_rhs => rw [← h2, ← h1]
      rw [Matrix.mul_apply, map_sum]
      simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul, hE, Finset.mul_sum,
        mul_assoc]
      rw [Finset.sum_comm]
    map_mul' := fun c c' => by
      apply Subtype.ext
      change F (c * c') = F c * F c'
      ext i j
      apply ι_injective
      rw [hFs, Matrix.mul_apply, map_sum]
      simp only [map_mul, hFs, Subring.coe_mul]
      calc ι (p i) * (c * c') * q j = ι (p i) * c * (∑ m, q m * ι (p m)) * c' * q j := by
            rw [hpq, mul_one, mul_assoc (ι (p i)) (c : Q A)]
        _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    map_add' := fun c c' => by
      apply Subtype.ext
      change F (c + c') = F c + F c'
      ext i j
      apply ι_injective
      simp only [hFs, Matrix.add_apply, map_add, Subring.coe_add, mul_add, add_mul] }

end Descent

section Domain

variable [IsDomain A]

/-- **`endo P` is a left Ore domain.** -/
theorem endo_P_69_left {P : Ideal A} (hP : P ≠ ⊥) : P_69.left (endo P) := by
  refine ⟨inferInstance, OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors.mpr
    fun r s => ?_⟩
  have hs : (s : endo P) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have hs' : ((s : endo P) : Q A) ≠ 0 := fun h => hs (Subtype.ext h)
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  set z : Q A := (r : Q A) * ((s : endo P) : Q A)⁻¹
  obtain ⟨d, x, hd, hx⟩ := exists_ι_mul_eq (ι p * z)
  obtain ⟨b, c, hb, hbc⟩ := exists_ore x hp0
  have hv0 : b * d * p ≠ 0 := mul_ne_zero (mul_ne_zero hb hd) hp0
  let v : endo P := ⟨ι (b * d * p), ι_mem_endo (P.mul_mem_left _ hp)⟩
  have hvz : (v : Q A) * z = ι (c * p) := by
    change ι (b * d * p) * z = _
    simp only [map_mul, mul_assoc]
    rw [hx, ← map_mul, hbc, map_mul]
  let w : endo P := ⟨ι (c * p), ι_mem_endo (P.mul_mem_left _ hp)⟩
  refine ⟨w, ⟨v, mem_nonZeroDivisors_of_ne_zero fun h => hv0 (ι_eq_zero.mp
    (congrArg Subtype.val h))⟩, Subtype.ext ?_⟩
  change (v : Q A) * r = (w : Q A) * ((s : endo P) : Q A)
  rw [show (w : Q A) = ι (c * p) from rfl, ← hvz, mul_assoc, inv_mul_cancel_right₀ hs']

/-- **`endo P` is right hereditary**: it is a corner of a matrix ring over `A`. -/
theorem endo_P_70_right (h70 : P_70.right A) {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) :
    P_70.right (endo P) := by
  have h71 : P_71.left A := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  obtain ⟨n, p, q, hp, hq, hpq⟩ := exists_dualBasis h71 hfg hP
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hpq
    · exact h
  obtain ⟨E, hE, hEi⟩ := exists_idemMatrix hp hq hpq
  exact P_70.well_defined (RingEquiv.op (endoEquivCorner hp hq hpq hE hEi).symm)
    (RingProperty.right_corner_of_MP_7 MP_7_P_70 hEi
      (RingProperty.right_matrix_of_MP_2 MP_2_P_70 n hn h70))

namespace Descent

/-- `1 + d` is a unit of `endo P` when `P d ⊆ J(A) P` (Nakayama). -/
private theorem isUnit_one_add {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) {d : endo P}
    (hd : ∀ p ∈ P, ∃ x ∈ Ring.jacobson A • P, ι p * d = ι x) : IsUnit (1 + d) := by
  set e : Q A := ((1 + d : endo P) : Q A) with he
  have he' : e = 1 + (d : Q A) := rfl
  let Pe : Ideal A :=
    { carrier := {a | ∃ p ∈ P, ι a = ι p * e}
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨p', hp', hb⟩
        exact ⟨p + p', P.add_mem hp hp', by rw [map_add, ha, hb, map_add, add_mul]⟩
      zero_mem' := ⟨0, P.zero_mem, by simp⟩
      smul_mem' := by
        rintro r a ⟨p, hp, ha⟩
        exact ⟨r * p, P.mul_mem_left r hp, by rw [smul_eq_mul, map_mul, ha, map_mul, mul_assoc]⟩ }
  have hJP : Ring.jacobson A • P ≤ P := Submodule.smul_le_right
  have hle : P ≤ Pe ⊔ Ring.jacobson A • P := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := hd p hp
    have : p + x ∈ Pe := ⟨p, hp, by rw [map_add, he', mul_add, mul_one, hpx]⟩
    have h1 : p + x ∈ Pe ⊔ Ring.jacobson A • P := Submodule.mem_sup_left this
    have h2 : x ∈ Pe ⊔ Ring.jacobson A • P := Submodule.mem_sup_right hx
    simpa using Submodule.sub_mem _ h1 h2
  have hN : Submodule.map Pe.mkQ P = ⊥ := by
    refine Submodule.FG.eq_bot_of_le_jacobson_smul (Submodule.FG.map Pe.mkQ hfg) ?_
    calc Submodule.map Pe.mkQ P ≤ Submodule.map Pe.mkQ (Pe ⊔ Ring.jacobson A • P) :=
          Submodule.map_mono hle
      _ = Ring.jacobson A • Submodule.map Pe.mkQ P := by
        rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_smul'']
  have hPe : ∀ p ∈ P, p ∈ Pe := fun p hp => by
    have : Pe.mkQ p ∈ Submodule.map Pe.mkQ P := Submodule.mem_map_of_mem hp
    rw [hN, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    exact this
  obtain ⟨p₀, hp₀, hp₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have he0 : e ≠ 0 := by
    intro h
    obtain ⟨p, _, hp⟩ := hPe p₀ hp₀
    rw [h, mul_zero, ι_eq_zero] at hp
    exact hp₀0 hp
  have hinv : e⁻¹ ∈ endo P := fun p hp => by
    obtain ⟨p', hp', hpe⟩ := hPe p hp
    exact ⟨p', hp', by rw [hpe, mul_inv_cancel_right₀ he0]⟩
  exact ⟨⟨1 + d, ⟨e⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ he0),
    Subtype.ext (inv_mul_cancel₀ he0)⟩, rfl⟩

/-- **Radical criterion**: if `P c ⊆ J(A) P` then `c ∈ J(endo P)`. -/
theorem mem_jacobson_endo {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) {c : endo P}
    (hc : ∀ p ∈ P, ∃ x ∈ Ring.jacobson A • P, ι p * c = ι x) :
    c ∈ Ring.jacobson (endo P) := by
  refine TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y => ?_
  refine isUnit_one_add hfg hP fun p hp => ?_
  obtain ⟨p', hp', hpy⟩ := y.property p hp
  obtain ⟨x, hx, hpx⟩ := hc p' hp'
  exact ⟨x, hx, by rw [Subring.coe_mul, ← mul_assoc, ← hpy, hpx]⟩

/-- `q j p ∈ J(endo P)` for `q ∈ dual P`, `j ∈ J(A)` and `p ∈ P`. -/
theorem qap_mem_jacobson {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) {q : Q A} (hq : q ∈ dual P)
    {j : A} (hj : j ∈ Ring.jacobson A) {p : A} (hp : p ∈ P) :
    qap hq j hp ∈ Ring.jacobson (endo P) := by
  refine mem_jacobson_endo hfg hP fun p' hp' => ?_
  obtain ⟨a, ha⟩ := hq p' hp'
  refine ⟨a * j * p, Submodule.smul_mem_smul (Ideal.mul_mem_left _ a hj) hp, ?_⟩
  rw [qap_val, map_mul, map_mul, ha]
  simp only [mul_assoc]

end Descent

end Domain

end DartLean.HeredOre
