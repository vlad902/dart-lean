module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Regular.RegularCountablyGenerated
public import DartLean.Slop.Injectivity.SelfInjectiveSocle
public import DartLean.Slop.Modules.ProjectiveQuotientTransfer
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.RingTheorems.T_620

@[expose] public section

universe u

open MulOpposite

namespace DartLean

/-! # `T_101118` — hereditary (L) ∧ continuous (R) ∧ nonzero socle (R) ⟹ IBN

No citation: the Osofsky-type statements on heredity together with continuity have different
conclusions; the proof is this project's.

**Proof** (written for the mirror, where continuity and the socle are on the left, so that the
CS theory of `R ⧸ J(R)` is native; heredity is then on the right).  `R` is right hereditary and
left continuous.  Write `A = Rᵐᵒᵖ` (left hereditary) and `J = J(A)`.

1. *Utumi*: `S = R ⧸ J(R)` is von Neumann regular and left CS, hence Baer (`DartLean.P_7_of_P_110_left_of_P_73_left`);
   so `A ⧸ J ≅ Sᵐᵒᵖ` is regular and Baer.
2. *The trace ideal* `τ = Σ_{f : J →ₗ[A] A} f(J)` (`T101118.trace`) is two-sided, contains `J`, and
   `τ ⊆ τ²`: by the dual basis lemma (`J` is projective) every `f(y)` is `Σ φ_p(y) f(p)` with
   `φ_p(y), f(p) ∈ τ` (`T101118.mem_idemSpan`).
3. So `C = A ⧸ τ` is left hereditary (`ProjQuot.forall_projective_of_surjective`); it is a
   quotient of the regular Baer ring `A ⧸ J`, so it is orthogonally finite
   (`OrthLift.P_39_of_surjective`) and regular, hence semisimple.
4. If `τ ≠ A`, `C` is a nonzero semisimple ring, so it has IBN, and IBN pulls back along
   `A → C`; IBN is left-right symmetric.
5. If `τ = A`: any `r ∈ A` with `r J = 0` has `r f(y) = f(r y) = 0`, so `r τ = 0`
   (`T101118.mul_eq_zero_of_mem_trace`) and `r = 0`.  Reading this in `R`: `J(R) s = 0` forces
   `s = 0`.  Since `J(R)` kills the left socle (`jacobson_mul_socle_eq_zero`), `soc(_R R) = 0`,
   contradicting the hypothesis (`T101118.socle_eq_bot_of_one_mem_trace`).

Step 5 uses neither continuity nor heredity.  The proof shows that in a ring with `J(Rᵐᵒᵖ)`
projective and `R ⧸ J(R)` regular and Baer, IBN fails only when `r_R(J(R)) = 0`. -/

namespace T101118

variable {A : Type u} [Ring A]

/-- The trace ideal of the Jacobson radical, viewed as a left module: the left ideal generated
by all `f y` with `f : J(A) →ₗ[A] A` and `y ∈ J(A)`. -/
def trace (A : Type u) [Ring A] : Ideal A :=
  Submodule.span A {x | ∃ (f : Ring.jacobson A →ₗ[A] A) (y : Ring.jacobson A), x = f y}

theorem jacobson_le_trace : Ring.jacobson A ≤ trace A := fun y hy =>
  Submodule.subset_span ⟨(Ring.jacobson A).subtype, ⟨y, hy⟩, rfl⟩

/-- The trace ideal is two-sided: `f(y) b = (f ⬝ (· * b))(y)`. -/
instance : (trace A).IsTwoSided := by
  constructor
  intro a b ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, y, rfl⟩ := hx
    exact Submodule.subset_span ⟨(LinearMap.mulRight A b).comp f, y, rfl⟩
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact (trace A).mul_mem_left r hx

/-- **The trace ideal is idempotent** (`J(A)` projective, dual basis lemma): the kernel of
`A → A ⧸ τ` lies in the span of products of two kernel elements. -/
theorem mem_idemSpan (hP : Module.Projective A (Ring.jacobson A)) :
    ∀ k, Ideal.Quotient.mk (trace A) k = 0 →
      k ∈ ProjQuot.idemSpan (Ideal.Quotient.mk (trace A)) := by
  classical
  intro k hk
  rw [Ideal.Quotient.eq_zero_iff_mem] at hk
  obtain ⟨s, hs⟩ := Module.projective_def.mp hP
  have hT : ∀ x ∈ trace A, Ideal.Quotient.mk (trace A) x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  induction hk using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, y, rfl⟩ := hx
    have hy : y = (s y).sum fun p c => c • p := (hs y).symm
    rw [hy, map_finsuppSum]
    refine Submodule.sum_mem _ fun p _ => ?_
    change f (s y p • p) ∈ _
    rw [map_smul, smul_eq_mul]
    refine Submodule.subset_span ⟨s y p, f p, hT _ ?_, hT _ ?_, rfl⟩
    · exact Submodule.subset_span ⟨(Finsupp.lapply p).comp s, y, rfl⟩
    · exact Submodule.subset_span ⟨f, p, rfl⟩
  | zero => exact zero_mem _
  | add x z _ _ hx hz => exact add_mem hx hz
  | smul r x _ hx => exact Submodule.smul_mem _ r hx

/-- **`l(J) ⊆ l(τ)`**: `r f(y) = f(r y)`. -/
theorem mul_eq_zero_of_mem_trace {x : A} (hx : x ∈ trace A) :
    ∀ r : A, (∀ y ∈ Ring.jacobson A, r * y = 0) → r * x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, y, rfl⟩ := hx
    intro r hr
    have : r • y = 0 := Subtype.ext (hr _ y.property)
    rw [← smul_eq_mul, ← map_smul, this, map_zero]
  | zero => intro r _; rw [mul_zero]
  | add x z _ _ hx hz => intro r hr; rw [mul_add, hx r hr, hz r hr, add_zero]
  | smul a x _ hx =>
    intro r hr
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (r * a) fun y hy => by
      rw [mul_assoc]; exact hr _ ((Ring.jacobson A).mul_mem_left a hy)

/-- **If the trace ideal of `J(Rᵐᵒᵖ)` is everything, the left socle of `R` vanishes.** -/
theorem socle_eq_bot_of_one_mem_trace (R : Type u) [Ring R] (h : (1 : Rᵐᵒᵖ) ∈ trace Rᵐᵒᵖ) :
    Ring.socle R = ⊥ := by
  refine eq_bot_iff.mpr fun s hs => (Submodule.mem_bot R).mpr ?_
  have key := mul_eq_zero_of_mem_trace h (op s) fun y hy => by
    induction y using MulOpposite.rec' with
    | _ y =>
      rw [← op_mul, op_eq_zero_iff]
      exact jacobson_mul_socle_eq_zero (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp hy) hs
  simpa using key

end T101118

open T101118 in
/-- Mirror of **T_101118**: hereditary (R) ∧ continuous (L) ∧ nonzero socle (L) ⟹ IBN. -/
theorem T_101118_mirror {R : Type u} [Ring R] :
    P_70.right R ∧ P_92.left R ∧ P_100.left R → P_44 R := by
  rintro ⟨h70, h92, h100⟩
  obtain ⟨hcs, hC2⟩ := (p92_left_iff R).mp h92
  have hreg : IsVonNeumannRegular (R ⧸ Ring.jacobson R) :=
    isVonNeumannRegular_quotient_of_isSemiregularRing
      (isSemiregularRing_of_isCSRing_of_isC2 hcs hC2)
  have hcsS := CleanContinuous.isCSRing_quotient_jacobson hcs hC2
  have h7 : P_7 (R ⧸ Ring.jacobson R) := DartLean.P_7_of_P_110_left_of_P_73_left (fun I _ => hcsS I)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg)
  let e := TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv R
  have hreg' : IsVonNeumannRegular (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    DartLean.IsVonNeumannRegular.of_ringEquiv e.symm (DartLean.isVonNeumannRegular_op hreg)
  have h7' : P_7 (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    P_7.well_defined e.symm ((SymmetricRingProperty.symmetric_iff' _ P_7).mp h7)
  have hher : ∀ I : Ideal (Rᵐᵒᵖ ⧸ trace Rᵐᵒᵖ), Module.Projective _ I :=
    ProjQuot.forall_projective_of_surjective _ Ideal.Quotient.mk_surjective
      (mem_idemSpan (h70 _)) h70
  let ψ : Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ →+* Rᵐᵒᵖ ⧸ trace Rᵐᵒᵖ :=
    Ideal.Quotient.factor jacobson_le_trace
  have hψ : Function.Surjective ψ := Ideal.Quotient.factor_surjective jacobson_le_trace
  have h39 := OrthLift.P_39_of_surjective hreg' h7' ψ hψ hher
  have hregC := DartLean.isVonNeumannRegular_of_surjective ψ hψ hreg'
  have hss : IsSemisimpleRing (Rᵐᵒᵖ ⧸ trace Rᵐᵒᵖ) :=
    OrthLift.isSemisimpleRing_of_orthogonallyFinite hregC h39
  by_cases h1 : (1 : Rᵐᵒᵖ) ∈ trace Rᵐᵒᵖ
  · exact absurd (socle_eq_bot_of_one_mem_trace R h1) h100
  · have : Nontrivial (Rᵐᵒᵖ ⧸ trace Rᵐᵒᵖ) :=
      Ideal.Quotient.nontrivial_iff.mpr ((Ideal.ne_top_iff_one _).mpr h1)
    have : InvariantBasisNumber Rᵐᵒᵖ :=
      invariantBasisNumber_of_ringHom (Ideal.Quotient.mk (trace Rᵐᵒᵖ))
    exact (SymmetricRingProperty.symmetric_iff' R P_44).mpr this

/-- **T_101118**: hereditary (L) ∧ continuous (R) ∧ nonzero socle (R) ⟹ IBN. -/
@[dart_ring_theorem]
theorem T_101118 {R : Type u} [Ring R] :
    P_70.left R ∧ P_92.right R ∧ P_100.right R → P_44 R := by
  rintro ⟨h70, h92, h100⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_44).mpr (T_101118_mirror (R := Rᵐᵒᵖ)
    ⟨(RingProperty.left_iff_right_op R).mp h70, h92, h100⟩)

end DartLean
