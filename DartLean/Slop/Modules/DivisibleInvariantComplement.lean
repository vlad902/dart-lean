module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

namespace DartLean

/-! # Divisible modules over a PID are injective; divisible invariant subspaces split

* `DivisibleComplement.baer_of_divisible_pid`: over a principal ideal domain, a divisible module (every nonzero
  `r` acts surjectively) satisfies Baer's criterion, hence is injective.  (Mathlib has only the
  case `R = ℤ`, `Module.Baer.of_divisible`.)
* `DivisibleComplement.exists_isCompl_invariant`: if `D` is an endomorphism of a `k`-vector space
  `V` and `P` is a `D`-invariant subspace on which every `p(D)`, `p ≠ 0`, acts surjectively, then
  `P` has a `D`-invariant complement.  (Apply the above to the `k[X]`-module `AEval' D`.)

Used for `R_58` (it has no anti-automorphism). -/

open Polynomial

namespace DivisibleComplement

/-- **Divisible ⟹ Baer over a PID.** -/
theorem baer_of_divisible_pid {R Q : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q]
    (h : ∀ r : R, r ≠ 0 → ∀ q : Q, ∃ q', r • q' = q) : Module.Baer R Q := by
  intro I g
  set r := Submodule.IsPrincipal.generator I
  have hrI : r ∈ I := Submodule.IsPrincipal.generator_mem I
  have hI : ∀ x ∈ I, ∃ a : R, a • r = x := fun x hx => by
    rw [← Submodule.IsPrincipal.span_singleton_generator I] at hx
    exact Submodule.mem_span_singleton.mp hx
  by_cases hr : r = 0
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := hI x hx
    have h0 : (⟨a • r, hx⟩ : I) = 0 := Subtype.ext (by simp [hr])
    rw [h0, map_zero, LinearMap.zero_apply]
  · obtain ⟨q', hq'⟩ := h r hr (g ⟨r, hrI⟩)
    refine ⟨LinearMap.toSpanSingleton R Q q', fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := hI x hx
    rw [LinearMap.toSpanSingleton_apply, smul_assoc, hq',
      show (⟨a • r, hx⟩ : I) = a • ⟨r, hrI⟩ from rfl, map_smul]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem aeval_mem_of_invariant {D : Module.End k V} {P : Submodule k V}
    (hP : ∀ x ∈ P, D x ∈ P) (f : k[X]) {x : V} (hx : x ∈ P) : aeval D f x ∈ P := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact P.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
    refine P.smul_mem a ?_
    clear a
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hP _ ih

/-- **A divisible `D`-invariant subspace has a `D`-invariant complement.** -/
theorem exists_isCompl_invariant {D : Module.End k V} {P : Submodule k V}
    (hP : ∀ x ∈ P, D x ∈ P)
    (hdiv : ∀ r : k[X], r ≠ 0 → ∀ x ∈ P, ∃ y ∈ P, aeval D r y = x) :
    ∃ Y : Submodule k V, IsCompl P Y ∧ ∀ y ∈ Y, D y ∈ Y := by
  -- `P` as a `k[X]`-submodule of `AEval' D`
  let P' : Submodule k[X] (Module.AEval' D) :=
    { carrier := {m | (Module.AEval'.of D).symm m ∈ P}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact P.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun f m hm => by
        simp only [Set.mem_ofPred_eq, Module.AEval.of_symm_smul] at hm ⊢
        exact aeval_mem_of_invariant hP f hm }
  have hP'mem : ∀ v : V, Module.AEval'.of D v ∈ P' ↔ v ∈ P := fun v => by
    change (Module.AEval'.of D).symm (Module.AEval'.of D v) ∈ P ↔ v ∈ P
    rw [LinearEquiv.symm_apply_apply]
  have hBaer : Module.Baer k[X] P' := by
    refine baer_of_divisible_pid fun r hr q => ?_
    obtain ⟨y, hy, hyq⟩ := hdiv r hr _ q.property
    refine ⟨⟨Module.AEval'.of D y, (hP'mem y).mpr hy⟩, Subtype.ext ?_⟩
    change Module.AEval'.of D (aeval D r y) = (q : Module.AEval' D)
    rw [hyq]
    rfl
  obtain ⟨ρ, hρ⟩ := hBaer.extension_property P'.subtype Subtype.val_injective LinearMap.id
  have hρP : ∀ m : P', ρ m = m := fun m => LinearMap.congr_fun hρ m
  let Y : Submodule k V :=
    { carrier := {v | ρ (Module.AEval'.of D v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [Set.mem_ofPred_eq] at hv ⊢
        rw [map_smul, ← Module.AEval.C_smul, map_smul, hv, smul_zero] }
  refine ⟨Y, IsCompl.of_eq ?_ ?_, fun y hy => ?_⟩
  · refine (Submodule.eq_bot_iff _).mpr fun v ⟨hvP, hvY⟩ => ?_
    have h1 := hρP ⟨Module.AEval'.of D v, (hP'mem v).mpr hvP⟩
    have h2 : ρ (Module.AEval'.of D v) = 0 := hvY
    have h3 : (⟨Module.AEval'.of D v, (hP'mem v).mpr hvP⟩ : P') = 0 := by
      rw [← h1]; exact h2
    have := congrArg Subtype.val h3
    exact (Module.AEval'.of D).injective (by simpa using this)
  · refine eq_top_iff.mpr fun v _ => ?_
    set w : V := (Module.AEval'.of D).symm (ρ (Module.AEval'.of D v) : Module.AEval' D)
    have hw : w ∈ P := (ρ (Module.AEval'.of D v)).property
    refine Submodule.mem_sup.mpr ⟨w, hw, v - w, ?_, add_sub_cancel w v⟩
    change ρ (Module.AEval'.of D (v - w)) = 0
    have hof : Module.AEval'.of D w = (ρ (Module.AEval'.of D v) : Module.AEval' D) := by
      simp [w]
    rw [map_sub, map_sub, hof, hρP, sub_self]
  · change ρ (Module.AEval'.of D (D y)) = 0
    rw [← Module.AEval'.X_smul_of, map_smul]
    rw [show ρ (Module.AEval'.of D y) = 0 from hy, smul_zero]

end DivisibleComplement

end DartLean
