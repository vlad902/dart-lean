module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_84.Def
public import Mathlib.GroupTheory.Index

@[expose] public section

universe u

namespace DartLean

/-! # `T_100347` — a finite ring is left duo iff it is right duo

**Citation** (`T_100347/CITE.yaml`): W. Xue, *Structure of minimal noncommutative duo rings and
minimal strongly bounded non-duo rings*, Comm. Algebra 20 (1992) 2777–2788, remark after Prop. 1
(p. 2779), restating W. Xue, *On strongly right bounded finite rings*, Bull. Austral. Math. Soc. 44
(1991) 353–355: a finite ring is right duo iff it is left duo.

**Statement vs. entry.**  Same as the entry.  The proof is a new elementary counting argument (not
Xue's): if `R` is finite and left duo then `x R ⊆ R x` for every `x`, so `|r(x)| ≥ |l(x)|` (first
isomorphism theorem for `a ↦ x a` and `a ↦ a x`); but `Σₓ |l(x)| = #{(a, x) : a x = 0} =
Σₐ |r(a)|`, so all these are equalities, `|x R| = |R x|`, hence `x R = R x` and `R` is right duo.
-/

namespace FiniteDuo

variable {R : Type u} [Ring R]

open Finset

/-- Counting core: in a finite ring with `x R ⊆ R x` for all `x`, also `R x ⊆ x R` for all `x`. -/
theorem exists_mul_eq_of_finite [Finite R] (h : ∀ x r : R, ∃ r' : R, r' * x = x * r) (a r : R) :
    ∃ y : R, r * a = a * y := by
  classical
  have : Fintype R := Fintype.ofFinite R
  -- `fL x : a ↦ a x` (range `R x`, kernel `l(x)`), `fR x : a ↦ x a` (range `x R`, kernel `r(x)`)
  let fL : R → R →+ R := fun x => AddMonoidHom.mulRight x
  let fR : R → R →+ R := fun x => AddMonoidHom.mulLeft x
  have hle : ∀ x, (fR x).range ≤ (fL x).range := by
    rintro x _ ⟨s, rfl⟩
    obtain ⟨r', hr'⟩ := h x s
    exact ⟨r', hr'⟩
  have hN : ∀ f : R →+ R, Nat.card f.ker * Nat.card f.range = Nat.card R := fun f => by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  have hker : ∀ f : R →+ R, Nat.card f.ker = #{b | f b = 0} := fun f => by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    rfl
  have hpos : 0 < Nat.card R := Nat.card_pos
  -- `|l(x)| ≤ |r(x)|`
  have hkle : ∀ x, Nat.card (fL x).ker ≤ Nat.card (fR x).ker := fun x => by
    have h1 := hN (fL x)
    have h2 := hN (fR x)
    have h3 : Nat.card (fR x).range ≤ Nat.card (fL x).range :=
      AddSubgroup.card_le_of_le (hle x)
    by_contra hc
    rw [not_le] at hc
    have : Nat.card (fR x).ker * Nat.card (fR x).range <
        Nat.card (fL x).ker * Nat.card (fL x).range := by
      have hp : 0 < Nat.card (fR x).range := Nat.card_pos
      calc Nat.card (fR x).ker * Nat.card (fR x).range
          < Nat.card (fL x).ker * Nat.card (fR x).range := Nat.mul_lt_mul_of_pos_right hc hp
        _ ≤ _ := Nat.mul_le_mul_left _ h3
    omega
  -- double counting: `Σₓ |l(x)| = Σₓ |r(x)|`
  have hsum : ∑ x, Nat.card (fL x).ker = ∑ x, Nat.card (fR x).ker := by
    simp only [hker, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    rfl
  have heq : ∀ x, Nat.card (fL x).ker = Nat.card (fR x).ker :=
    fun x => ((sum_eq_sum_iff_of_le fun x _ => hkle x).mp hsum) x (mem_univ x)
  -- so the ranges have equal size, and `R a = a R`
  have hrange : (fR a).range = (fL a).range := by
    refine AddSubgroup.eq_of_le_of_card_ge (hle a) ?_
    have h1 := hN (fL a)
    have h2 := hN (fR a)
    have hk : 0 < Nat.card (fL a).ker := Nat.card_pos
    rw [heq a] at h1 hk
    exact (Nat.eq_of_mul_eq_mul_left hk (h1.trans h2.symm)).le
  have hmem : r * a ∈ (fR a).range := hrange ▸ ⟨r, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy.symm⟩

/-- Finite + left duo ⟹ right duo. -/
theorem P_84_right_of_left [Finite R] (h : P_84.left R) : P_84.right R := by
  have hx : ∀ x r : R, ∃ r' : R, r' * x = x * r := fun x r => by
    have := h (Ideal.span {x})
    exact Ideal.mem_span_singleton'.mp
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x))
  intro I
  refine ⟨fun {z} c hz => ?_⟩
  obtain ⟨y, hy⟩ := exists_mul_eq_of_finite hx (MulOpposite.unop z) (MulOpposite.unop c)
  have : z * c = MulOpposite.op y * z := by
    apply MulOpposite.unop_injective; simp [hy]
  rw [this]
  exact I.smul_mem _ hz

end FiniteDuo

/-- **T_100347**: a finite ring (`PROP_000043`) is left duo iff it is right duo (`PROP_000084`). -/
@[dart_ring_theorem]
theorem T_100347 {R : Type u} [Ring R] :
    P_43 R ∧ P_84.left R ↔ P_43 R ∧ P_84.right R :=
  and_congr_right_iff.mpr fun hf => by
  have : Finite R := hf
  refine ⟨FiniteDuo.P_84_right_of_left, fun h => ?_⟩
  have : Finite Rᵐᵒᵖ := Finite.of_injective _ MulOpposite.unop_injective
  exact (RingProperty.left_iff_right_op R).mpr (FiniteDuo.P_84_right_of_left (R := Rᵐᵒᵖ) h)

end DartLean
