module

public import DartLean.Slop.RingTheorems.T_102269.Clearing
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.FPF.FPFHullDimension

@[expose] public section

/-! # A diagonal principal chain in the hull of a left FPF ring

If a left FPF ring has infinite left uniform dimension, then its hull produces a strictly
ascending chain of principal left ideals.

Infinite uniform dimension gives orthogonal nonzero central idempotents `pₙ` of the hull
quotient `Q`; lift them to orthogonal idempotents `Pₙ` of `End E`. For each `n` the clearing
lemma `exists_unit_nonradical` gives an automorphism `Fₙ` and `xₙ ∈ R ∩ Fₙ Pₙ E` such that
`1 + xₙ` has no left inverse at `pₙ`. The submodules `Uₙ = Fₙ Pₙ E` are independent. On
`⨁ Uₙ` prescribe `Y = 1 + x₀ + ⋯ + xₙ` (right multipliers) on `Uₙ`, extend to `E`, and put
`yₖ = (Y - ∑_{j<k} Xⱼ) 1`. Then `yₙ = (1 + xₙ) yₙ₊₁`, all `yₖ` lie in `R y₀ + R`, and the class
computation at the central idempotent `pₙ` shows `yₙ₊₁ ∉ R yₙ`. One automorphism of `E`
clears `1` and `y₀` into `R`, giving a strictly ascending chain of principal left ideals.
-/

namespace DartLean.FPFACCP

open MulOpposite FPFHullTrace

universe u

/-! ## Units built from central orthogonal idempotents -/

section Algebra

variable {B : Type*} [Ring B]

theorem one_add_mul_mul {p : B} (hp : IsIdempotentElem p) (hc : p ∈ Set.center B) (c d : B) :
    (1 + c * p) * (1 + d * p) = 1 + (c + d + c * d) * p := by
  have hcm : d * p = p * d := Semigroup.mem_center_iff.mp hc d
  have h : c * p * (d * p) = c * d * p := by
    rw [hcm, ← mul_assoc, mul_assoc c p p, hp.eq, mul_assoc c p d, ← hcm, ← mul_assoc]
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, h]
  noncomm_ring

theorem isUnit_one_sub_add_mul {p a : B} (hp : IsIdempotentElem p) (hc : p ∈ Set.center B)
    (ha : IsUnit a) : IsUnit (1 - p + a * p) := by
  obtain ⟨v, rfl⟩ := ha
  have e1 : (1 : B) - p + v * p = 1 + ((v : B) - 1) * p := by noncomm_ring
  rw [e1]
  refine isUnit_iff_exists.mpr ⟨1 + ((↑v⁻¹ : B) - 1) * p, ?_, ?_⟩
  · rw [one_add_mul_mul hp hc]
    have : (v : B) - 1 + (↑v⁻¹ - 1) + (↑v - 1) * (↑v⁻¹ - 1) = (v : B) * ↑v⁻¹ - 1 := by
      noncomm_ring
    rw [this, Units.mul_inv, sub_self, zero_mul, add_zero]
  · rw [one_add_mul_mul hp hc]
    have : (↑v⁻¹ : B) - 1 + (↑v - 1) + (↑v⁻¹ - 1) * (↑v - 1) = (↑v⁻¹ : B) * ↑v - 1 := by
      noncomm_ring
    rw [this, Units.inv_mul, sub_self, zero_mul, add_zero]

/-- A unit on each of finitely many central orthogonal pieces, and the identity elsewhere. -/
theorem isUnit_one_sub_sum_add {p a : ℕ → B} (hp : OrthogonalIdempotents p)
    (hc : ∀ i, p i ∈ Set.center B) (ha : ∀ i, IsUnit (a i)) (s : Finset ℕ) :
    IsUnit (1 - ∑ j ∈ s, p j + ∑ j ∈ s, a j * p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hpe : p i * ∑ j ∈ s, p j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => hp.ortho (by rintro rfl; exact hi hj)
    have hpY : p i * ∑ j ∈ s, a j * p j = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [← mul_assoc, ← Semigroup.mem_center_iff.mp (hc i) (a j), mul_assoc,
        hp.ortho (by rintro rfl; exact hi hj), mul_zero]
    set X := 1 - ∑ j ∈ s, p j + ∑ j ∈ s, a j * p j with hX
    have hpX : p i * X = p i := by
      rw [hX, mul_add, mul_sub, hpe, hpY, mul_one, sub_zero, add_zero]
    have heq : 1 - ∑ j ∈ insert i s, p j + ∑ j ∈ insert i s, a j * p j =
        (1 - p i + a i * p i) * X := by
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, sub_mul, one_mul, mul_assoc, hpX,
        hX]
      noncomm_ring
    rw [heq]
    exact (isUnit_one_sub_add_mul (hp.idem i) (hc i) (ha i)).mul ih

end Algebra

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
include hι

/-- Infinite left uniform dimension of a left FPF ring gives infinitely many orthogonal
nonzero central idempotents in the hull quotient. -/
theorem exists_central_orthogonal (hf : P_79.left R) (h85 : ¬ P_85.left R) :
    ∃ p : ℕ → Q, OrthogonalIdempotents p ∧ (∀ i, p i ≠ 0) ∧ ∀ i, p i ∈ Set.center Q := by
  by_contra hno
  apply h85
  apply FPFHullDimension.P_85_left_of_orthogonallyFinite hι
  apply (P_39.symmetric_iff Q).mpr
  have hE := hι.injective_module
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hE)
  refine FPFHullDimension.orthogonallyFinite_of_no_shared_cover ?_
    (fun p _ h0 => FPFHullDimension.exists_cover_of_isCSRing hreg
      (InjectiveEndQuotient.isCSRing_op hE) h0) ?_
  · rintro ⟨p, hp, h0⟩
    let f (i : ℕ) : Q := ((p i).val : Qᵐᵒᵖ).unop
    have hfOrth : OrthogonalIdempotents f :=
      ⟨fun i => congrArg (fun z : Subring.center Qᵐᵒᵖ => z.val.unop) (hp.idem i).eq,
        fun i j hij => congrArg (fun z : Subring.center Qᵐᵒᵖ => z.val.unop) (hp.ortho hij.symm)⟩
    have hne (i : ℕ) : f i ≠ 0 := fun h =>
      h0 i (Subtype.ext (MulOpposite.unop_injective h))
    exact hno ⟨f, hfOrth, hne, fun i => MulOpposite.unop_mem_center_iff.mpr (p i).property⟩
  · intro p d hp hd hdc hd0 hfull
    exact FPFHullTrace.false_of_orthogonal_full_support hι hf hd hdc hd0 p
      (fun i => ⟨hp.idem i, hfull i⟩) (fun _ _ hij => hp.ortho hij)

/-- Images of orthogonal idempotents with central classes under automorphisms remain
independent. -/
theorem iSupIndep_range {P : ℕ → A} (hP : OrthogonalIdempotents P)
    (hc : ∀ i, π (P i) ∈ Set.center Q) {F : ℕ → A} (hF : ∀ i, IsUnit (F i)) :
    iSupIndep (fun i => LinearMap.range (F i * P i)) := by
  classical
  have hPP (j k : ℕ) (v : E) : P k (P j v) = if k = j then P j v else 0 := by
    split_ifs with h
    · subst h
      exact LinearMap.congr_fun (hP.idem k).eq v
    · exact LinearMap.congr_fun (hP.ortho h) v
  rw [iSupIndep_iff_supIndep]
  intro s
  rw [Finset.supIndep_iff_disjoint_erase]
  intro i hi
  let T : A := 1 - ∑ j ∈ s, P j + ∑ j ∈ s, F j * P j
  have hT : IsUnit T := by
    apply isUnit_of_isUnit_class hι
    have hpo : OrthogonalIdempotents fun j => π (P j) :=
      ⟨fun j => (hP.idem j).map π, fun j k hjk => by
        change π (P j) * π (P k) = 0
        rw [← map_mul, hP.ortho hjk, map_zero]⟩
    have := isUnit_one_sub_sum_add hpo hc (fun j => (hF j).map π) s
    simpa [T, map_sub, map_add, map_sum, map_mul] using this
  have hTinj : Function.Injective T := ((Module.End.isUnit_iff T).mp hT).1
  have hTP (j : ℕ) (hj : j ∈ s) (v : E) : T (P j v) = F j (P j v) := by
    simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
      mul_apply_eq_comp, one_apply_eq_self, hPP, Finset.sum_ite_eq', hj, ↓reduceIte,
      apply_ite (F _), map_zero]
    abel
  rw [Submodule.disjoint_def]
  rintro z ⟨v, rfl⟩ hz
  rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at hz
  obtain ⟨μ, hμ⟩ := hz
  choose w hw using fun j => (μ j).property
  have hsum : P i v = ∑ j ∈ s.erase i, P j (w j) := by
    apply hTinj
    rw [map_sum, hTP i hi]
    rw [Finset.sum_congr rfl fun j hj => hTP j (Finset.mem_of_mem_erase hj) (w j)]
    simp only [mul_apply_eq_comp] at hw hμ ⊢
    rw [← hμ]
    exact Finset.sum_congr rfl fun j _ => (hw j).symm
  have h0 : P i v = 0 := by
    have := congrArg (P i) hsum
    rw [hPP, map_sum] at this
    simp only [↓reduceIte] at this
    rw [this]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hPP]
    simp [(Finset.ne_of_mem_erase hj).symm]
  simp [mul_apply_eq_comp, h0]

/-- **The diagonal chain.** A left FPF ring with ACC on principal left ideals has no infinite
orthogonal family of nonzero central idempotents in its hull quotient. -/
theorem false_of_central_orthogonal (h79 : P_79.left R) (h88 : P_88.left R) {p : ℕ → Q}
    (hp : OrthogonalIdempotents p) (hp0 : ∀ i, p i ≠ 0) (hpc : ∀ i, p i ∈ Set.center Q) :
    False := by
  classical
  let f := multiplierClass hι
  obtain ⟨P, hP, hπ⟩ := InjectiveEndQuotient.exists_orthogonal_lift hι.injective_module hp
  have hPc (i : ℕ) : π (P i) ∈ Set.center Q := hπ i ▸ hpc i
  have hP0 (i : ℕ) : π (P i) ≠ 0 := hπ i ▸ hp0 i
  have hcomm (i : ℕ) (q : Q) : q * π (P i) = π (P i) * q := Semigroup.mem_center_iff.mp (hPc i) q
  choose F b y hF hFb hy using fun i =>
    exists_unit_nonradical hι h79 (hP.idem i) (hPc i) (hP0 i)
  let x : ℕ → R := fun n => y n * b n
  let U : ℕ → Submodule R E := fun n => LinearMap.range (F n * P n)
  have hxU (n : ℕ) : ι (x n) ∈ U n :=
    ⟨y n • ι 1, by rw [mul_apply_eq_comp, map_smul, map_smul, hFb, ← map_smul, smul_eq_mul]⟩
  have hind : iSupIndep U := iSupIndep_range hι hP hPc hF
  let X : ℕ → A := fun j => multiplier hι (op (x j))
  let Aop : ℕ → A := fun n => 1 + ∑ j ∈ Finset.range (n + 1), X j
  obtain ⟨Y, hY⟩ := hι.injective_module.out _ hind.dfinsupp_lsum_injective
    (DFinsupp.lsum ℕ fun n => Aop n ∘ₗ (U n).subtype)
  have hYU (n : ℕ) (v : E) (hv : v ∈ U n) : Y v = Aop n v := by
    simpa using hY (DFinsupp.single n ⟨v, hv⟩)
  let Yk : ℕ → A := fun k => Y - ∑ j ∈ Finset.range k, X j
  let yv : ℕ → E := fun k => Yk k (ι 1)
  have hYk_id (n : ℕ) (v : E) (hv : v ∈ U n) : Yk (n + 1) v = v := by
    simp only [Yk, LinearMap.sub_apply, hYU n v hv, Aop, LinearMap.add_apply,
      one_apply_eq_self]
    abel
  have hsmul (k : ℕ) (r : R) : Yk k (ι r) = r • yv k := by
    rw [show ι r = r • ι 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul]
  have hX1 (j : ℕ) : X j (ι 1) = ι (x j) := by simp [X, multiplier_apply]
  have hYsucc (n : ℕ) : Yk n = Yk (n + 1) + X n := by
    simp only [Yk, Finset.sum_range_succ]
    abel
  have hstep (n : ℕ) : yv n = yv (n + 1) + ι (x n) := by
    simp only [yv, hYsucc n, LinearMap.add_apply, hX1]
  have hrel (n : ℕ) : yv n = (1 + x n) • yv (n + 1) := by
    rw [add_smul, one_smul, ← hsmul, hYk_id n _ (hxU n), hstep]
  have hstrict (n : ℕ) (r : R) : yv (n + 1) ≠ r • yv n := by
    intro hr
    have hag : π (Yk (n + 1)) = π (Yk n) * f (op r) := by
      rw [show f (op r) = π (multiplier hι (op r)) from rfl, ← map_mul]
      apply eq_class_of_agree hι
      intro s
      rw [mul_apply_eq_comp, multiplier_apply, unop_op, hsmul, hsmul, hr, smul_smul]
    have hcov : π (Yk (n + 1)) * π (P n) = π (P n) := by
      have h1 : Yk (n + 1) * (F n * P n) = F n * P n :=
        LinearMap.ext fun v => hYk_id n _ ⟨v, rfl⟩
      have h2 := congrArg π h1
      rw [map_mul, map_mul] at h2
      have hFu : IsUnit (π (F n)) := (hF n).map π
      apply hFu.mul_left_inj.mp
      rw [mul_assoc, ← hcomm n (π (F n)), h2, hcomm n (π (F n))]
    have hYn : π (Yk n) = π (Yk (n + 1)) + f (op (x n)) := by
      rw [hYsucc n, map_add]
      rfl
    apply hy n r
    calc f (op (r * (1 + y n * b n))) * π (P n)
        = (1 + f (op (x n))) * f (op r) * π (P n) := by
          rw [op_mul, map_mul, op_add, map_add, op_one, map_one]
      _ = (π (P n) + f (op (x n)) * π (P n)) * f (op r) := by
          rw [mul_assoc, hcomm n (f (op r)), ← mul_assoc, add_mul, one_mul]
      _ = (π (Yk (n + 1)) * π (P n) + f (op (x n)) * π (P n)) * f (op r) := by rw [hcov]
      _ = (π (Yk (n + 1)) + f (op (x n))) * f (op r) * π (P n) := by
          rw [← add_mul, mul_assoc, ← hcomm n (f (op r)), ← mul_assoc]
      _ = π (Yk (n + 1)) * π (P n) := by rw [← hYn, ← hag]
      _ = π (P n) := hcov
  obtain ⟨G, hG, hG1, hGv⟩ := exists_unit_clearing hι h79 ![yv 0]
  have hyv (k : ℕ) : yv k = yv 0 - ∑ j ∈ Finset.range k, ι (x j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ← ih, hstep k, add_sub_cancel_right]
  have hGk (k : ℕ) : G (yv k) ∈ LinearMap.range ι := by
    rw [hyv, map_sub, map_sum]
    refine Submodule.sub_mem _ (hGv 0) (Submodule.sum_mem _ fun j _ => ?_)
    rw [show ι (x j) = x j • ι 1 by rw [← map_smul, smul_eq_mul, mul_one], map_smul]
    exact Submodule.smul_mem _ _ hG1
  choose cc hcc using hGk
  have hGinj : Function.Injective G := ((Module.End.isUnit_iff G).mp hG).1
  have hcrel (n : ℕ) : cc n = (1 + x n) * cc (n + 1) := by
    apply hι.injective_map
    rw [hcc, hrel, map_smul, ← hcc, ← map_smul, smul_eq_mul]
  have hcstrict (n : ℕ) : cc (n + 1) ∉ Ideal.span {cc n} := by
    rw [Ideal.mem_span_singleton']
    rintro ⟨r, hr⟩
    apply hstrict n r
    apply hGinj
    rw [map_smul, ← hcc, ← hcc, ← hr, ← map_smul, smul_eq_mul]
  let I : ℕ → {I : Ideal R // I.IsPrincipal} := fun k => ⟨Ideal.span {cc k}, ⟨cc k, rfl⟩⟩
  have hmono : StrictMono I := strictMono_nat_of_lt_succ fun n => by
    change Ideal.span {cc n} < Ideal.span {cc (n + 1)}
    refine lt_of_le_of_ne ?_ fun h => hcstrict n (h ▸ Ideal.mem_span_singleton_self _)
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
    exact ⟨1 + x n, (hcrel n).symm⟩
  have : WellFoundedGT {I : Ideal R // I.IsPrincipal} := h88
  exact not_strictMono_of_wellFoundedGT I hmono

omit hι in
/-- **Left FPF rings with left ACC on principal ideals have finite left uniform dimension.** -/
theorem P_85_left_of_P_88_left (h79 : P_79.left R) (h88 : P_88.left R) : P_85.left R := by
  by_contra h85
  obtain ⟨E', _, _, ι', hι'⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨p, hp, hp0, hpc⟩ := exists_central_orthogonal hι' h79 h85
  exact false_of_central_orthogonal hι' h79 h88 hp hp0 hpc

end DartLean.FPFACCP
