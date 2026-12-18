module

public import DartLean.Slop.Radicals.TwoSidedSpan
public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.CSContinuous.QuasiContinuousNonIBN
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init

@[expose] public section

/-! # Traces on finitely generated submodules of an injective hull -/

namespace DartLean.FPFHullTrace

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

/-- Endomorphisms agreeing on the regular module have the same class in the hull quotient. -/
theorem eq_class_of_agree {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    {f g : Module.End R E} (h : ∀ r, f (ι r) = g (ι r)) :
    Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) f =
      Ideal.Quotient.mk (QCNonIBN.singularIdeal R E) g :=
  Ideal.Quotient.eq.mpr (QCNonIBN.mem_singularIdeal.mpr (hι.essential_range.mono (by
    rintro _ ⟨r, rfl⟩
    exact sub_eq_zero.mpr (h r))))

/-- For an FPF ring the trace of any finite submodule of its injective hull containing R
writes 1 as a finite sum of evaluations. Each of the corresponding homomorphisms to R
extends to an endomorphism of the hull. -/
theorem exists_trace {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h79 : P_79.left R)
    (N : Submodule R E) (hN : LinearMap.range ι ≤ N) [Module.Finite R N] :
    ∃ (n : ℕ) (g : Fin n → Module.End R E) (v : Fin n → N),
      (∀ i x, x ∈ N → g i x ∈ LinearMap.range ι) ∧ ∑ i, g i (v i) = ι 1 := by
  classical
  let j := ι.codRestrict N (fun r => hN (LinearMap.mem_range_self ι r))
  have hj : Function.Injective j := fun r s hrs =>
    hι.injective_map (congrArg Subtype.val hrs)
  obtain ⟨n, f, hf⟩ := h79 N inferInstance (FPFDeltaStar.faithfulSMul_of_injective hj)
  obtain ⟨v, hv⟩ := hf 1
  let maps (i : Fin n) : N →ₗ[R] E :=
    ι ∘ₗ f ∘ₗ LinearMap.single R (fun _ : Fin n => N) i
  choose g hg using fun i => hι.injective_module.out N.subtype N.injective_subtype (maps i)
  refine ⟨n, g, v, ?_, ?_⟩
  · intro i x hx
    have := hg i ⟨x, hx⟩
    change g i x = ι (f (Pi.single i (⟨x, hx⟩ : N))) at this
    exact ⟨_, this.symm⟩
  calc
    ∑ i, g i (v i) = ∑ i, ι (f (Pi.single i (v i))) :=
      Finset.sum_congr rfl fun i _ => hg i (v i)
    _ = ι 1 := by rw [← map_sum, ← map_sum, Finset.univ_sum_single, hv]

open MulOpposite

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)

/-- An extension of right multiplication on the left regular module. -/
noncomputable def multiplier (r : Rᵐᵒᵖ) : A :=
  (hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R r.unop)).choose

theorem multiplier_apply (r : Rᵐᵒᵖ) (x : R) :
    multiplier hι r (ι x) = ι (x * r.unop) :=
  (hι.injective_module.out ι hι.injective_map (ι ∘ₗ LinearMap.mulRight R r.unop)).choose_spec x

/-- The canonical homomorphism from the opposite of the ring into the hull endomorphism
quotient. -/
noncomputable def multiplierClass : Rᵐᵒᵖ →+* Q where
  toFun r := π (multiplier hι r)
  map_one' := by
    rw [← map_one π]
    apply eq_class_of_agree hι
    simp [multiplier_apply]
  map_mul' r s := by
    rw [← map_mul]
    apply eq_class_of_agree hι
    intro x
    simp [multiplier_apply, mul_assoc]
  map_zero' := by
    rw [← map_zero π]
    apply eq_class_of_agree hι
    simp [multiplier_apply]
  map_add' r s := by
    rw [← map_add]
    apply eq_class_of_agree hι
    simp [multiplier_apply, mul_add]

/-- The class of an endomorphism belongs to the multiplier image if its value at 1
belongs to the regular module. -/
theorem eq_multiplierClass_of_apply {g : A} {r : R} (h : g (ι 1) = ι r) :
    π g = multiplierClass hι (op r) := by
  apply eq_class_of_agree hι
  intro x
  rw [multiplier_apply, unop_op, ← smul_eq_mul, map_smul, ← h, ← map_smul, ← map_smul,
    smul_eq_mul, mul_one]

/-- A trace can be taken simultaneously on any finite list of hull endomorphisms. -/
theorem exists_simultaneous_trace (h79 : P_79.left R) {k : ℕ} (H : Fin k → A) :
    ∃ (n : ℕ) (g : Fin n → A) (a : Fin n → Option (Fin k) → Rᵐᵒᵖ),
      (∀ i, π (g i) ∈ (multiplierClass hι).range) ∧
      (∀ i j, π (g i * H j) ∈ (multiplierClass hι).range) ∧
      (∑ i, ∑ j, π (g i * j.elim 1 H) * multiplierClass hι (a i j)) = 1 := by
  classical
  let L (j : Option (Fin k)) : A := j.elim 1 H
  let z (j : Option (Fin k)) : E := L j (ι 1)
  let N := Submodule.span R (Set.range z)
  have hz (j : Option (Fin k)) : z j ∈ N := Submodule.subset_span ⟨j, rfl⟩
  have hN : LinearMap.range ι ≤ N := by
    rintro _ ⟨r, rfl⟩
    simpa [z, L, ← map_smul, smul_eq_mul] using N.smul_mem r (hz none)
  let : Module.Finite R N := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range z))
  obtain ⟨n, g, v, hg, hv⟩ := exists_trace hι h79 N hN
  have hcoeff (i : Fin n) : ∃ c : Option (Fin k) → R, ∑ j, c j • z j = v i := by
    have hi : (v i : E) ∈ (Fintype.linearCombination R z).range := by
      rw [Fintype.range_linearCombination]
      exact (v i).property
    obtain ⟨c, hc⟩ := hi
    exact ⟨c, hc⟩
  choose c hc using hcoeff
  refine ⟨n, g, fun i j => op (c i j), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨r, hr⟩ := hg i _ (hN ⟨1, rfl⟩)
    exact ⟨op r, (eq_multiplierClass_of_apply hι hr.symm).symm⟩
  · intro i j
    obtain ⟨r, hr⟩ := hg i _ (hz (some j))
    exact ⟨op r, (eq_multiplierClass_of_apply hι hr.symm).symm⟩
  · change (∑ i, ∑ j, π (g i * L j) * π (multiplier hι (op (c i j)))) = 1
    simp_rw [← map_mul, ← map_sum]
    rw [← map_one π]
    apply eq_class_of_agree hι
    intro x
    change (∑ i, ∑ j, g i * L j * multiplier hι (op (c i j))) (ι x) = ι x
    have h_at_one : (∑ i, ∑ j, g i * L j * multiplier hι (op (c i j))) (ι 1) = ι 1 := by
      calc
        _ = ∑ i, g i (∑ j, c i j • z j) := by
          simp only [LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change g i (L j (multiplier hι (op (c i j)) (ι 1))) = g i (c i j • z j)
          rw [multiplier_apply, unop_op, one_mul]
          change g i (L j (ι (c i j))) = g i (c i j • L j (ι 1))
          rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
        _ = _ := by simp_rw [hc]; exact hv
    have hx : ι x = x • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx, map_smul, h_at_one]

/-- The multiplier image contains every central idempotent of the hull quotient. -/
theorem center_idempotent_mem_range (h79 : P_79.left R) {f : Q}
    (hf : IsIdempotentElem f) (hfc : f ∈ Set.center Q) :
    f ∈ (multiplierClass hι).range := by
  classical
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨n, g, a, hg, hgF, hsum⟩ := exists_simultaneous_trace hι h79
    (fun _ : Fin 1 => F)
  have hc := Semigroup.mem_center_iff.mp hfc
  rw [← one_mul (π F), ← hsum, Finset.sum_mul]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [Finset.sum_mul]
  refine Subring.sum_mem _ fun j _ => ?_
  rw [mul_assoc, hc, ← mul_assoc]
  refine Subring.mul_mem _ ?_ ⟨_, rfl⟩
  cases j with
  | none => simpa [← map_mul, mul_assoc] using hgF i 0
  | some j =>
    have hF : π F * π F = π F := hf.eq
    simpa [map_mul, mul_assoc, hF] using hgF i j

/-- If the left multiples of q by the multiplier image lie in a right ideal T,
then every central element in the two-sided ideal generated by q lies in T. -/
theorem central_mem_right_ideal (h79 : P_79.left R) (T : Ideal Qᵐᵒᵖ) {q f : Q}
    (hT : ∀ s : Rᵐᵒᵖ, op (multiplierClass hι s * q) ∈ T)
    (hfc : f ∈ Set.center Q) (hf : f ∈ TwoSidedIdeal.span {q}) : op f ∈ T := by
  classical
  obtain ⟨k, l, r, h⟩ := TwoSidedSpan.exists_sum_of_mem_span hf
  choose L hL using fun j => Ideal.Quotient.mk_surjective (l j)
  obtain ⟨n, g, a, hg, hgL, hsum⟩ := exists_simultaneous_trace hι h79 L
  have hc := Semigroup.mem_center_iff.mp hfc
  have hgf (i : Fin n) : op (π (g i) * f) ∈ T := by
    rw [h, Finset.mul_sum, ← opAddEquiv_apply, map_sum]
    refine T.sum_mem fun j _ => ?_
    have hj : π (g i) * l j ∈ (multiplierClass hι).range := by
      simpa only [map_mul, hL] using hgL i j
    obtain ⟨s, hs⟩ := hj
    rw [← mul_assoc, ← mul_assoc, ← hs, opAddEquiv_apply, op_mul]
    exact T.mul_mem_left _ (hT s)
  rw [← one_mul f, ← hsum, Finset.sum_mul, ← opAddEquiv_apply, map_sum]
  refine T.sum_mem fun i _ => ?_
  rw [Finset.sum_mul, map_sum]
  refine T.sum_mem fun j _ => ?_
  rw [opAddEquiv_apply, mul_assoc, hc, ← mul_assoc, op_mul]
  apply T.mul_mem_left
  rw [map_mul, mul_assoc, hc (π (j.elim 1 L)), ← mul_assoc]
  rw [op_mul]
  exact T.mul_mem_left _ (hgf i)

end DartLean.FPFHullTrace
