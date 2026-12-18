module

public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.RingTheorems.T_58
public import DartLean.Slop.RingTheorems.T_263
public import DartLean.Slop.RingTheorems.T_273
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.Ideal.Operations

/-! # Duals of left ideals in a left Ore domain

Part of the formalization of `T_102273` (left hereditary right quasi-continuous rings are right
semi-Noetherian). The core argument is carried out in the opposite ring `A := Rᵐᵒᵖ`, so here `A`
is a **left** Ore domain (Mathlib's `OreLocalization.OreSet`), `Q A` is its left classical ring of
quotients (a division ring) and `ι : A →+* Q A` is the numerator embedding.

For a left ideal `P` of `A`:

* `dual P = {q ∈ Q | P q ⊆ A}`: by `exists_mul_eq_of_linearMap`, every `A`-linear functional
  `P → A` is right multiplication by an element of `dual P` (compare at one nonzero element using
  the left Ore condition);
* a nonzero projective `P` has a finite *dual basis* `p_k ∈ P`, `q_k ∈ dual P` with
  `∑ q_k p_k = 1` in `Q` (`exists_dualBasis_of_projective`), the Kaplansky-style form of the
  dual basis lemma for rank-one modules;
* finitely generated left ideals are reflexive (`mem_of_forall_dual`) and their trace ideals
  `trace P = P · dual P` are idempotent (`trace_le_mul_self`).

Finitely generated left ideals are projective (`P_71_left_of`) by Small's theorem
(L. W. Small, *Semihereditary rings*, Bull. AMS 73 (1967), 656–658, Theorem 3; here `T_263`)
applied to the right hereditary left Ore domain `A`.
-/

@[expose] public section

universe u

namespace DartLean.HeredOre

open OreLocalization MulOpposite

/-- The left classical ring of quotients of `A` (a division ring when `A` is a left Ore domain). -/
abbrev Q (A : Type u) [Ring A] [OreLocalization.OreSet (nonZeroDivisors A)] : Type u :=
  OreLocalization (nonZeroDivisors A) A

variable {A : Type u} [Ring A]

/-- Small's theorem in A-form: a right hereditary left Ore domain is left semihereditary. -/
theorem P_71_left_of (h70 : P_70.right A) (h69 : P_69.left A) : P_71.left A :=
  T_263 ⟨Or.inl ((RingProperty.left_iff_right_op A).mpr
    (T_273.mp (RingProperty.right_op_of_left A h69)).2), T_58 h70⟩

section Ore

variable [OreLocalization.OreSet (nonZeroDivisors A)]

/-- The numerator embedding `A → Q A`. -/
abbrev ι : A →+* Q A := OreLocalization.numeratorRingHom

theorem ι_injective : Function.Injective (ι (A := A)) :=
  OreLocalization.numeratorHom_inj (R := A) (S := nonZeroDivisors A) (fun x hx => by
    rw [mem_nonZeroDivisorsLeft_iff]; intro y hy; exact (mem_nonZeroDivisors_iff.mp hx).1 y hy)

@[simp] theorem ι_eq_zero {a : A} : ι a = 0 ↔ a = 0 :=
  ⟨fun h => ι_injective (h.trans (map_zero _).symm), fun h => by simp [h]⟩

theorem ι_ne_zero {a : A} (ha : a ≠ 0) : ι a ≠ 0 := fun h => ha (ι_eq_zero.mp h)

/-- The dual `{q ∈ Q | P q ⊆ A}` of a left ideal `P`. -/
def dual (P : Ideal A) : Set (Q A) := {q | ∀ p ∈ P, ι p * q ∈ Set.range ι}

theorem one_mem_dual (P : Ideal A) : (1 : Q A) ∈ dual P := fun p _ => ⟨p, by simp⟩

theorem zero_mem_dual (P : Ideal A) : (0 : Q A) ∈ dual P := fun _ _ => ⟨0, by simp⟩

theorem add_mem_dual {P : Ideal A} {q q' : Q A} (hq : q ∈ dual P) (hq' : q' ∈ dual P) :
    q + q' ∈ dual P := fun p hp => by
  obtain ⟨x, hx⟩ := hq p hp
  obtain ⟨y, hy⟩ := hq' p hp
  exact ⟨x + y, by rw [map_add, hx, hy, mul_add]⟩

theorem mul_mem_dual {P : Ideal A} {q : Q A} (hq : q ∈ dual P) (r : A) :
    q * ι r ∈ dual P := fun p hp => by
  obtain ⟨x, hx⟩ := hq p hp
  exact ⟨x * r, by rw [map_mul, hx, mul_assoc]⟩

theorem dual_anti {P P' : Ideal A} (h : P ≤ P') : dual P' ⊆ dual P :=
  fun _ hq p hp => hq p (h hp)

/-- The trace ideal `P · dual P` of a left ideal `P` (a two-sided ideal). -/
def trace (P : Ideal A) : Ideal A :=
  Ideal.span {x | ∃ p ∈ P, ∃ q ∈ dual P, ι x = ι p * q}

instance (P : Ideal A) : (trace P).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, q, hq, hx⟩ := hx
      exact Ideal.subset_span ⟨p, hp, q * ι b, mul_mem_dual hq b, by
        rw [map_mul, hx, mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx

theorem le_trace (P : Ideal A) : P ≤ trace P := fun p hp =>
  Ideal.subset_span ⟨p, hp, 1, one_mem_dual P, by simp⟩

theorem mem_dual_of_linearMap {P : Ideal A} (f : P →ₗ[A] A) {q : Q A}
    (hq : ∀ p : P, ι (f p) = ι (p : A) * q) : q ∈ dual P :=
  fun p hp => ⟨f ⟨p, hp⟩, hq ⟨p, hp⟩⟩

section Domain

variable [IsDomain A]

/-- The left Ore condition against a nonzero element. -/
theorem exists_ore (p : A) {a : A} (ha : a ≠ 0) : ∃ u v : A, u ≠ 0 ∧ u * p = v * a := by
  let s : nonZeroDivisors A := ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
  refine ⟨oreDenom p s, oreNum p s, nonZeroDivisors.coe_ne_zero _, ore_eq p s⟩

/-- Every functional on a left ideal is right multiplication by an element of `Q`. -/
theorem exists_mul_eq_of_linearMap {P : Ideal A} (f : P →ₗ[A] A) :
    ∃ q : Q A, ∀ p : P, ι (f p) = ι (p : A) * q := by
  by_cases h : ∃ a : P, (a : A) ≠ 0
  · obtain ⟨a, ha⟩ := h
    refine ⟨(ι (a : A))⁻¹ * ι (f a), fun p => ?_⟩
    obtain ⟨u, v, hu, huv⟩ := exists_ore (p : A) ha
    have hP : u • p = v • a := Subtype.ext (by simpa using huv)
    have hf : u * f p = v * f a := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← f.map_smul, ← f.map_smul, hP]
    have e1 : ι u * ι (f p) = ι v * ι (f a) := by rw [← map_mul, hf, map_mul]
    have e2 : ι u * ι (p : A) = ι v * ι (a : A) := by rw [← map_mul, huv, map_mul]
    refine mul_left_cancel₀ (ι_ne_zero hu) ?_
    calc ι u * ι (f p) = ι v * ι (f a) := e1
      _ = ι v * ι (a : A) * ((ι (a : A))⁻¹ * ι (f a)) := by
        rw [mul_assoc, ← mul_assoc (ι (a : A)), mul_inv_cancel₀ (ι_ne_zero ha), one_mul]
      _ = ι u * (ι (p : A) * ((ι (a : A))⁻¹ * ι (f a))) := by rw [← e2, mul_assoc]
  · push Not at h
    refine ⟨0, fun p => ?_⟩
    have hp : p = 0 := Subtype.ext (h p)
    simp [hp]

/-- **Dual basis** of a nonzero projective left ideal: `∑ q_k p_k = 1` in `Q`. -/
theorem exists_dualBasis_of_projective {P : Ideal A} [Module.Projective A P] (hP : P ≠ ⊥) :
    ∃ (n : ℕ) (p : Fin n → A) (q : Fin n → Q A),
      (∀ k, p k ∈ P) ∧ (∀ k, q k ∈ dual P) ∧ ∑ k, q k * ι (p k) = 1 := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A P)
  have hf : ∀ y : P, ∃ q : Q A, ∀ x : P, ι (s x y) = ι (x : A) * q := fun y =>
    exists_mul_eq_of_linearMap (Finsupp.lapply y ∘ₗ s)
  choose qf hqf using hf
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  set F := (s ⟨a, haP⟩).support
  have hsum : ∑ y ∈ F, qf y * ι (y : A) = 1 := by
    have h1 : (⟨a, haP⟩ : P) = ∑ y ∈ F, s ⟨a, haP⟩ y • y := by
      conv_lhs => rw [← hs ⟨a, haP⟩]
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      rfl
    have h2 : ι a = ι a * ∑ y ∈ F, qf y * ι (y : A) := by
      conv_lhs => rw [show a = ((⟨a, haP⟩ : P) : A) from rfl, h1]
      rw [Submodule.coe_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Submodule.coe_smul, smul_eq_mul, map_mul, hqf, mul_assoc]
    exact (mul_left_cancel₀ (ι_ne_zero ha) (h2.symm.trans (mul_one _).symm))
  let e := F.equivFin
  refine ⟨F.card, fun k => ((e.symm k : P) : A), fun k => qf (e.symm k),
    fun k => (e.symm k).val.property,
    fun k => mem_dual_of_linearMap (Finsupp.lapply (e.symm k : P) ∘ₗ s) (hqf (e.symm k : P)), ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort F]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

theorem exists_dualBasis (h71 : P_71.left A) {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) :
    ∃ (n : ℕ) (p : Fin n → A) (q : Fin n → Q A),
      (∀ k, p k ∈ P) ∧ (∀ k, q k ∈ dual P) ∧ ∑ k, q k * ι (p k) = 1 :=
  have : Module.Projective A P := h71 P hfg
  exists_dualBasis_of_projective hP

/-- **Reflexivity** of nonzero projective left ideals: `P = {x | x · dual P ⊆ A}`. -/
theorem mem_of_forall_dual_of_projective {P : Ideal A} [Module.Projective A P] (hP : P ≠ ⊥)
    {x : A} (hx : ∀ q ∈ dual P, ι x * q ∈ Set.range ι) : x ∈ P := by
  obtain ⟨n, p, q, hp, hq, hpq⟩ := exists_dualBasis_of_projective hP
  choose c hc using fun k => hx (q k) (hq k)
  have : x = ∑ k, c k * p k := ι_injective (by
    rw [map_sum, ← mul_one (ι x), ← hpq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hc, mul_assoc])
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hp k)

/-- **Reflexivity** of nonzero finitely generated left ideals. -/
theorem mem_of_forall_dual (h71 : P_71.left A) {P : Ideal A} (hfg : P.FG) (hP : P ≠ ⊥) {x : A}
    (hx : ∀ q ∈ dual P, ι x * q ∈ Set.range ι) : x ∈ P :=
  have : Module.Projective A P := h71 P hfg
  mem_of_forall_dual_of_projective hP hx

/-- The trace ideal of a finitely generated left ideal is idempotent. -/
theorem trace_le_mul_self (h71 : P_71.left A) {P : Ideal A} (hfg : P.FG) :
    trace P ≤ trace P * trace P := by
  refine Ideal.span_le.mpr fun x ⟨p, hp, q, hq, hx⟩ => ?_
  rcases eq_or_ne P ⊥ with rfl | hP
  · rw [(Submodule.mem_bot A).mp hp, map_zero, zero_mul, ι_eq_zero] at hx
    simp [hx]
  obtain ⟨n, p', q', hp', hq', hpq⟩ := exists_dualBasis h71 hfg hP
  choose a ha using fun k => hq' k p hp
  choose b hb using fun k => hq (p' k) (hp' k)
  have : x = ∑ k, a k * b k := ι_injective (by
    rw [hx, map_sum, ← mul_one (ι p), ← hpq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ha, hb, mul_assoc, mul_assoc, mul_assoc])
  rw [SetLike.mem_coe, this]
  exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul
    (Ideal.subset_span ⟨p, hp, q' k, hq' k, ha k⟩)
    (Ideal.subset_span ⟨p' k, hp' k, q, hq, hb k⟩)

end Domain

end Ore

end DartLean.HeredOre
