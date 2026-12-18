module

public import DartLean.Slop.FPF.FPFOneSidedHereditary
public import DartLean.Slop.FPF.LeftPIRFPF
public import DartLean.Slop.FPF.LeftPIRRightFPFPrime
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.Slop.RingTheorems.T_100353
public import DartLean.Slop.RingTheorems.T_101215
public import DartLean.Slop.RingTheorems.T_102366
public import DartLean.Slop.RingTheorems.T_102373
public import DartLean.Slop.RingTheorems.T_221
public import DartLean.Slop.RingTheorems.T_49
public import DartLean.Slop.RingTheorems.T_606
public import DartLean.Slop.RingTheorems.T_13

@[expose] public section

universe u

namespace DartLean

/-! # Left principal ideal FPF rings with right coherence and ACCP are right FPF

Right coherence and ACC on principal right ideals suffice in place of right Noetherianity.
The coherent left PIR decomposition has prime and two-sided Artinian factors. The Artinian
factors are quasi-Frobenius. A prime factor is right Goldie by left FPF, so Robson's
Bézout symmetry and right ACCP make it a right PIR. Each nonzero two-sided ideal then
has a regular right generator, so it generates the right module category. The
Faith–Page trace and hereditary criteria give right FPF in this prime factor.

The proof combines existing results. Faith–Page, *FPF Ring Theory*, Theorems 4.6 and 4.7,
cover the prime argument. No published source for this rule with the
principal ideal ring and coherence hypotheses is known. -/

namespace LeftPIRFPFSymmetry

open MulOpposite

/-- ACC on principal ideals passes from a product to each coordinate. -/
private theorem P_88_left_of_pi {ι : Type u} {B : ι → Type u} [∀ i, Ring (B i)]
    (h : P_88.left (∀ i, B i)) (i : ι) : P_88.left (B i) := by
  classical
  have hprin (I : Ideal (B i)) (hI : I.IsPrincipal) :
      (PiSocle.singleI (R := B) i I).IsPrincipal := by
    obtain ⟨a, rfl⟩ := hI
    refine ⟨Pi.single i a, ?_⟩
    change PiSocle.singleI i (Ideal.span {a}) = Ideal.span {Pi.single i a}
    rw [PiIdeal.span_singleton_eq_pi]
    ext x
    rw [PiSocle.mem_singleI, Ideal.mem_pi]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst j; simpa using hx.1
      · simp [hji, hx.2 _ hji]
    · intro hx
      exact ⟨by simpa using hx i, fun j hj => by simpa [hj] using hx j⟩
  let E : {I : Ideal (B i) // I.IsPrincipal} → {I : Ideal (∀ j, B j) // I.IsPrincipal} :=
    fun I => ⟨PiSocle.singleI i I.val, hprin I.val I.property⟩
  have hle (I J : {I : Ideal (B i) // I.IsPrincipal}) : E I ≤ E J ↔ I ≤ J :=
    ⟨fun hij => by
      intro x hx
      have hx' := hij (PiSocle.piSingle_mem_singleI (R := B) hx)
      simpa using (PiSocle.mem_singleI.mp hx').1, fun hIJ => PiSocle.singleI_mono i hIJ⟩
  let e : (fun (x y : {I : Ideal (B i) // I.IsPrincipal}) => y < x) ↪r
      (fun (x y : {I : Ideal (∀ j, B j) // I.IsPrincipal}) => y < x) :=
    ⟨⟨E, fun _ _ he => le_antisymm ((hle _ _).mp he.le) ((hle _ _).mp he.ge)⟩,
      fun {a b} => by
        change E b < E a ↔ b < a
        rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle, hle]⟩
  let _ : WellFoundedGT {I : Ideal (∀ j, B j) // I.IsPrincipal} := h
  exact RelEmbedding.wellFounded' e

variable {R : Type u} [Ring R]

/-- A nonzero two-sided ideal of a prime principal left ideal ring is a left generator. -/
private theorem generator_of_isTwoSided [IsPrincipalIdealRing R] (hp : P_9 R)
    (I : Ideal R) [I.IsTwoSided] (hI : I ≠ ⊥) :
    ∃ (n : ℕ) (f : (Fin n → I) →ₗ[R] R), Function.Surjective f := by
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  obtain ⟨b, hb, hbr⟩ := LPIRFPFPrime.exists_regular hp I hI
  have har : a ∈ nonZeroDivisors R := by
    rw [ha] at hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    exact LPIRFPFPrime.regular_of_mul hp hbr
  have haI : a ∈ I := ha ▸ Ideal.mem_span_singleton_self a
  let f : R →ₗ[R] I := LinearMap.codRestrict I (LinearMap.toSpanSingleton R R a)
    (fun r => I.mul_mem_left r haI)
  have hf : Function.Bijective f := by
    constructor
    · intro r s heq
      have h := congrArg Subtype.val heq
      change r * a = s * a at h
      exact sub_eq_zero.mp (har.2 _ (by rw [sub_mul, h, sub_self]))
    · intro x
      have hx : (x : R) ∈ Ideal.span {a} := ha ▸ x.property
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx
      exact ⟨r, Subtype.ext hr⟩
  let e := LinearEquiv.ofBijective f hf
  exact ⟨1, e.symm.toLinearMap ∘ₗ LinearMap.proj 0, fun r => ⟨fun _ => e r, by simp⟩⟩

/-- A prime left PIR that is left FPF and satisfies right ACCP is right FPF. -/
theorem P_79_right_of_prime (h66 : P_66.left R) (h79 : P_79.left R) (h88 : P_88.right R)
    (hp : P_9 R) : P_79.right R := by
  rcases subsingleton_or_nontrivial R with ht | hn
  · exact LeftPIRFPF.fpf_of_subsingleton.2
  have hp' := P_9.symmetric hp
  have h79' : P_79.right Rᵐᵒᵖ := P_79.well_defined (RingEquiv.opOp R) h79
  have h86 := (T_606 (R := Rᵐᵒᵖ) ⟨hp', h79'⟩).1
  obtain ⟨h64, h67⟩ := (T_49 (R := R)).mp h66
  have h67' : P_67.right Rᵐᵒᵖ := P_67.well_defined (RingEquiv.opOp R) h67
  have h66' : P_66.left Rᵐᵒᵖ := (T_221 (R := Rᵐᵒᵖ)).mpr
    ⟨h88, T_100353 ⟨T_29 hp', h86, h67'⟩⟩
  have h64' := ((T_49 (R := Rᵐᵒᵖ)).mp h66').1
  have h64opop : P_64.right Rᵐᵒᵖ := P_64.well_defined (RingEquiv.opOp R) h64
  have : IsNoetherianRing Rᵐᵒᵖᵐᵒᵖ := h64opop
  have : IsNoetherianRing Rᵐᵒᵖ := h64'
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66'
  have hher := FPFNoetherianPrime.hereditary_of_rightFPF_of_leftGenerator
    (R := Rᵐᵒᵖ) h79' h64' h64opop hp'
    (fun I hI => letI := hI; generator_of_isTwoSided hp' I)
  let _ := GoldieQuotient.oreSet (Goldie.semiprime_of_prime hp')
  exact FPFHereditaryTrace.leftFPF_of_rightFPF_of_hereditary hp' h79' hher.1

end LeftPIRFPFSymmetry

variable {R : Type u} [Ring R]

/-- Left PIR and left FPF imply right FPF under right coherence and right ACCP. -/
@[dart_ring_theorem]
theorem T_101391 :
    P_66.left R ∧ P_79.left R ∧ P_87.right R ∧ P_88.right R → P_79.right R := by
  rintro ⟨h66, h79, h87, h88⟩
  rcases subsingleton_or_nontrivial R with ht | hn
  · exact LeftPIRFPF.fpf_of_subsingleton.2
  have : IsPrincipalIdealRing R := h66
  obtain ⟨ι, _, _, B, _, ⟨φ⟩, hB⟩ := LeftPIRCoherent.exists_decomposition h87
  have h79B := LeftPIRCoherent.left_of_pi MP_100001_P_79 (P_79.well_defined φ h79)
  have h88B : ∀ i, P_88.right (B i) := fun i =>
    LeftPIRFPFSymmetry.P_88_left_of_pi
      (B := fun i => (B i)ᵐᵒᵖ)
      (P_88.well_defined (LeftPIRCoherent.opPiEquiv B)
        (LeftPIRCoherent.right_of_ringEquiv φ h88)) i
  refine LeftPIRCoherent.right_of_ringEquiv φ.symm
    (LeftPIRCoherent.right_pi MP_5_P_79 fun i => ?_)
  obtain ⟨h66i, hi | hi⟩ := hB i
  · exact LeftPIRFPFSymmetry.P_79_right_of_prime h66i (h79B i) (h88B i) hi
  · exact (LeftPIRFPF.fpf_of_P_19 (T_256.mpr ⟨hi.2, h79B i⟩)).2

/-- The original right Noetherian hypothesis gives both right FPF and right PIR. -/
theorem T_101391_of_noetherian :
    P_66.left R ∧ P_79.left R ∧ P_64.right R → P_79.right R ∧ P_66.right R := by
  rintro ⟨h66, h79, h64⟩
  have hf := T_101391 ⟨h66, h79, T_11 (R := Rᵐᵒᵖ) h64, T_13 (R := Rᵐᵒᵖ) h64⟩
  have h110 := T_102366_right ⟨hf, (T_102373 ⟨((T_49 (R := R)).mp h66).1, hf⟩).2.2⟩
  exact ⟨hf, (T_49 (R := Rᵐᵒᵖ)).mpr ⟨h64, T_101215 ⟨h66, h110⟩⟩⟩

/-- The opposite-ring form gives left FPF. -/
theorem T_101391_right :
    P_66.right R ∧ P_79.right R ∧ P_87.left R ∧ P_88.left R → P_79.left R := by
  rintro ⟨h66, h79, h87, h88⟩
  exact P_79.well_defined (RingEquiv.opOp R).symm
    (T_101391 (R := Rᵐᵒᵖ) ⟨h66, h79, P_87.well_defined (RingEquiv.opOp R) h87,
      P_88.well_defined (RingEquiv.opOp R) h88⟩)

end DartLean
