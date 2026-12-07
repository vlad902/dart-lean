module

public import DartLean.Slop.FPF.FPFOneSidedHereditary
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.FPF.LeftPIRFPF
public import DartLean.Slop.PI.CauchonFBN
public import DartLean.Slop.PI.PISemiprimeNoetherian
public import DartLean.Slop.RingTheorems.T_100015
public import DartLean.Slop.Socle.Brauer
public import DartLean.Slop.Divisibility.PIRBlocksHelpers
public import DartLean.Slop.RingProperties.P_11.Meta
public import DartLean.Slop.Socle.SemiArtinianSquareZero
public import DartLean.Slop.FPF.FPFRadicalAbsorption
public import DartLean.Slop.FPF.FPFTriangularSplit

@[expose] public section

/-! # PI right Noetherian right FPF rings are left Noetherian and left FPF

The nilpotent prime radical is supported on the semisimple summand of the radical quotient.
Kaplansky's theorem ensures this support condition for the simple quotients of the radical.
The resulting triangular decomposition splits off a quasi-Frobenius factor. The semiprime
PI factor satisfies the opposite-side Noetherian and FPF conclusions by the prime
decomposition and the bounded-prime FPF theorem.

The works of Faith–Page and Faticoni and the literature on Noetherian PI rings give the
ingredients above. No published statement with these hypotheses is known. -/

universe u

/-! ## Opposite-side FPF for semiprime Noetherian PI rings

The semiprime PI theorem gives opposite-side Noetherianity directly.
For a prime factor, essential left ideals contain nonzero central elements, so the existing
bounded-prime one-sided FPF theorems give hereditariness and opposite-side FPF. -/

namespace DartLean.PIFPFNoetherian

variable {R : Type u} [Ring R]

/-- Every essential left ideal of a prime Noetherian PI ring contains a nonzero two-sided ideal. -/
theorem leftBounded_of_prime_PI [Nontrivial R] [IsNoetherianRing R]
    (hp : P_9 R) (hpi : P_51 R) (L : Ideal R) (hL : IsEssential L) :
    ∃ B : Ideal R, B.IsTwoSided ∧ B ≠ ⊥ ∧ B ≤ L := by
  obtain ⟨z, hzL, hz0, hz⟩ := CauchonFBN.exists_central_mem_of_isEssential hp hpi hL
  let B : Ideal R := Ideal.span {z}
  have hzB : z ∈ B := Ideal.subset_span (by simp)
  have hB : B.IsTwoSided := ⟨fun {a} r ha => by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨s * r, by rw [mul_assoc, Subring.mem_center_iff.mp hz, mul_assoc]⟩⟩
  refine ⟨B, hB, fun h => hz0 ((Submodule.mem_bot R).mp (h ▸ hzB)), ?_⟩
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzL)

/-- A prime PI right Noetherian right FPF ring is left FPF. -/
theorem leftFPF_of_prime (hp : P_9 R) (hpi : P_51 R)
    (hNr : P_64.right R) (hFr : P_79.{u}.right R) : P_79.{u}.left R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact LeftPIRFPF.fpf_of_subsingleton.1
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  have hNl : IsNoetherianRing R := PISemiprimeNoetherian.isNoetherianRing_of_right_of_P_9 hp hpi
  have hh := FPFNoetherianPrime.hereditary_of_rightFPF_of_leftBounded hFr
    (R := R) hNl hNr hp (leftBounded_of_prime_PI hp hpi)
  let := GoldieQuotient.oreSet (Goldie.semiprime_of_prime hp)
  exact FPFHereditaryTrace.leftFPF_of_rightFPF_of_hereditary hp hFr hh.1

/-- A semiprime PI left Noetherian left FPF ring is right FPF. -/
theorem rightFPF_of_semiprime (hsp : P_11 R) (hpi : P_51 R)
    (hNl : P_64.left R) (hFl : P_79.{u}.left R) : P_79.{u}.right R := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact LeftPIRFPF.fpf_of_subsingleton.2
  have : IsNoetherianRing R := hNl
  open FPFNoetherianSemiprime in
  obtain ⟨s, hs, hortho, hsum⟩ := exists_blocks_le (1 : R) IsIdempotentElem.one Set.one_mem_center
  have hco : CompleteOrthogonalIdempotents (fun i : s => (i : R)) :=
    { idem := fun i => (hs i i.property).1.1
      ortho := fun i j hij => hortho i i.property j j.property (fun h => hij (Subtype.ext h))
      complete := by rw [Finset.sum_coe_sort s (fun x => x)]; exact hsum }
  have : Nonempty s := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h.false ⟨x, hx⟩
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let Φ := hco.ringEquivOfIsMulCentral (fun i => (hs i i.property).1.2.1)
  have hcorner : ∀ i : s, P_79.{u}.right (hco.idem i).Corner := by
    intro i
    have hb := (hs i i.property).1
    have he := hco.idem i
    have hcent := hb.2.1
    have hsp' := MP_7_P_11 he hsp
    have hFl' := FPFNoetherianSemiprime.P_79_left_corner he hcent hFl
    have hp := FPFGoldie.P_9_of_fpf_of_P_38 hsp' hFl'
      (FPFNoetherianSemiprime.P_38_corner he hcent hb.2.2.2)
    have hpi' := P51.P_51_of_surjective (PIRegularSI.cproj he hcent)
      (fun x => ⟨x.val, PIRegularSI.cproj_corner he hcent x⟩) hpi
    exact leftFPF_of_prime (P_9.symmetric hp) (P_51.symmetric hpi')
      ((RingProperty.left_iff_right_op _).mp (MP_7_P_64 he hNl))
      ((RingProperty.left_iff_right_op _).mp hFl')
  exact LeftPIRCoherent.right_of_ringEquiv Φ.symm
    (LeftPIRCoherent.right_pi MP_5_P_79 hcorner)

/-- A semiprime PI right Noetherian right FPF ring is left Noetherian and left FPF. -/
theorem symmetry_of_semiprime (hsp : P_11 R) (hpi : P_51 R)
    (hNr : P_64.right R) (hFr : P_79.{u}.right R) : P_64.left R ∧ P_79.{u}.left R := by
  have : IsNoetherianRing Rᵐᵒᵖ := hNr
  exact ⟨PISemiprimeNoetherian.isNoetherianRing_of_right hsp hpi,
    (RingProperty.left_iff_right_op R).mpr
      (rightFPF_of_semiprime (P_11.symmetric hsp) (P_51.symmetric hpi) hNr hFr)⟩

end DartLean.PIFPFNoetherian

/-! ## Simple quotients of the prime radical of a one-sided Noetherian FPF ring -/

namespace DartLean.PIFPFNoetherian

variable {R : Type u} [Ring R]

/-- The annihilator of a simple quotient of a nilpotent ideal, modulo that ideal, cannot
be essential. Otherwise Goldie gives a regular element in the image of the annihilator
and radical absorption forces the simple quotient to be zero. -/
theorem not_isEssential_map_annihilator_of_simple_quotient [IsNoetherianRing R]
    (hf : P_79.{u}.left R) (N : Ideal R) [N.IsTwoSided] {n : ℕ} (hn : N ^ n = ⊥)
    (hsp : P_11 (R ⧸ N)) {T : Type u} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    (g : N →ₗ[R] T) (hg : Function.Surjective g) :
    ¬ IsEssential ((Module.annihilator R T).map (Ideal.Quotient.mk N)) := by
  intro hess
  let p := Ideal.Quotient.mk N
  have : IsNoetherianRing (R ⧸ N) :=
    isNoetherianRing_of_surjective R _ p Ideal.Quotient.mk_surjective
  obtain ⟨z, hz, hzreg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential_of_isNoetherianRing hsp inferInstance hess
  obtain ⟨c, hc, rfl⟩ := Ideal.mem_map_iff_of_surjective p Ideal.Quotient.mk_surjective |>.mp hz
  have hsemi (a : R) (ha : ∀ r : R, a * r * a ∈ N) : a ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hsp (p a)
    intro w
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha r)
  have hcN (a : R) (ha : c * a ∈ N) : a ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (mem_nonZeroDivisors_iff.mp hzreg).1
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have habs := FPFRadicalAbsorption.eq_span_mul_of_nilpotent hf N hn hsemi c hcN
  have hgzero : ∀ a : N, g a = 0 := by
    let L : Ideal R := (LinearMap.ker g).map N.subtype
    have hL : N ≤ L := by
      nth_rw 1 [habs]
      apply Ideal.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨c • (⟨a, ha⟩ : N), ?_, rfl⟩
      change g (c • (⟨a, ha⟩ : N)) = 0
      rw [map_smul]
      exact Module.mem_annihilator.mp hc (g ⟨a, ha⟩)
    intro a
    obtain ⟨b, hb, heq⟩ := hL a.property
    exact (Subtype.ext heq : b = a) ▸ hb
  have : Nontrivial T := IsSimpleModule.nontrivial R T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  obtain ⟨a, rfl⟩ := hg t
  exact ht (hgzero a)

/-- A simple module stays simple and becomes faithful over the quotient by its annihilator. -/
theorem primitive_quotient_annihilator {T : Type u} [AddCommGroup T] [Module R T]
    [IsSimpleModule R T] : P_74.left (R ⧸ Module.annihilator R T) := by
  let I := Module.annihilator R T
  have ht := Module.isTorsionBySet_annihilator R T
  let _ : Module (R ⧸ I) T := ht.module
  have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  have hs : IsSimpleModule (R ⧸ I) T :=
    (ht.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
  refine ⟨T, inferInstance, inferInstance, hs, ⟨fun {a b} h => ?_⟩⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Module.mem_annihilator.mpr fun t => by
    change (a - b) • t = 0
    rw [sub_smul]
    exact sub_eq_zero.mpr (h t))

/-- A simple module over a PI ring has a semisimple quotient by its annihilator. -/
theorem semisimple_quotient_annihilator_of_PI (hpi : P_51 R) {T : Type u}
    [AddCommGroup T] [Module R T] [IsSimpleModule R T] :
    IsSemisimpleRing (R ⧸ Module.annihilator R T) := by
  have hpi' := P51.P_51_of_surjective (Ideal.Quotient.mk (Module.annihilator R T))
    Ideal.Quotient.mk_surjective hpi
  obtain ⟨hS, hArt⟩ := Kaplansky.P_4_of_P_74_of_P_51
    (primitive_quotient_annihilator (T := T)) hpi'
  infer_instance

/-- If the annihilator of a simple module is not essential and the quotient by it is
semisimple, a central identity of the socle acts as the identity on the module. -/
theorem acts_as_one_of_not_isEssential_annihilator {T : Type u}
    [AddCommGroup T] [Module R T] [IsSimpleModule R T]
    (hess : ¬ IsEssential (Module.annihilator R T))
    (hss : IsSemisimpleRing (R ⧸ Module.annihilator R T))
    {e : R} (heid : IsIdempotentElem e) (he : e ∈ Set.center R) (hs : Ring.socle R = Ideal.span {e}) :
    ∀ x : T, e • x = x := by
  let I := Module.annihilator R T
  have h := not_forall.mp hess
  obtain ⟨L, hL⟩ := h
  obtain ⟨hL0, hdis'⟩ := not_imp.mp hL
  have hdis : I ⊓ L = ⊥ := not_ne_iff.mp hdis'
  have htor : Module.IsTorsionBySet R L I := by
    rintro ⟨x, hx⟩ ⟨a, ha⟩
    apply Subtype.ext
    have hm : a * x ∈ I ⊓ L := ⟨I.mul_mem_right x ha, L.smul_mem a hx⟩
    rw [hdis] at hm
    exact (Submodule.mem_bot R).mp hm
  let _ : Module (R ⧸ I) L := htor.module
  have hLsemi : IsSemisimpleModule R L := htor.isSemisimpleModule_iff.mp inferInstance
  have hLs := le_socle_of_isSemisimpleModule L
  have heN : e ∉ I := by
    intro heI
    have hLI : L ≤ I := hLs.trans (hs ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heI))
    exact hL0 (le_bot_iff.mp (hdis ▸ le_inf hLI le_rfl))
  let m : Module.End R T :=
    { toFun := fun x => (1 - e) • x
      map_add' := smul_add _
      map_smul' := fun a x => by
        change (1 - e) • (a • x) = a • ((1 - e) • x)
        rw [← mul_smul, ← mul_smul, sub_mul, mul_sub, one_mul, mul_one,
          Semigroup.mem_center_iff.mp he] }
  have hsk : LinearMap.ker m = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.ker m) with hbot | htop
    · exfalso
      apply heN
      apply Module.mem_annihilator.mpr
      intro x
      apply (LinearMap.ker_eq_bot.mp hbot)
      change (1 - e) • (e • x) = (1 - e) • 0
      rw [← mul_smul, sub_mul, one_mul, heid.eq, sub_self, zero_smul, smul_zero]
    · exact htop
  intro x
  have hz : (1 - e) • x = 0 := LinearMap.mem_ker.mp (hsk ▸ Submodule.mem_top)
  exact (sub_eq_zero.mp (by simpa only [sub_smul, one_smul] using hz)).symm

/-- If the simple quotients of a nilpotent ideal all belong to semisimple factors of the
semiprime quotient, the complementary idempotent annihilates that ideal. -/
theorem complementary_mul_zero [IsNoetherianRing R] (hf : P_79.{u}.left R)
    (N : Ideal R) [N.IsTwoSided] {n : ℕ} (hn : N ^ n = ⊥)
    (hsp : P_11 (R ⧸ N))
    (hfac : ∀ (T : Type u) [AddCommGroup T] [Module (R ⧸ N) T]
      [IsSimpleModule (R ⧸ N) T],
      IsSemisimpleRing ((R ⧸ N) ⧸ Module.annihilator (R ⧸ N) T))
    {e : R} (he : IsIdempotentElem e) (hcen : Ideal.Quotient.mk N e ∈ Set.center (R ⧸ N))
    (hs : Ring.socle (R ⧸ N) = Ideal.span {Ideal.Quotient.mk N e}) :
    ∀ a ∈ N, (1 - e) * a = 0 := by
  classical
  let p := Ideal.Quotient.mk N
  let f := 1 - e
  have hfidem : IsIdempotentElem f := he.one_sub
  have hfcomm (r : R) : f * r - r * f ∈ N := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    have hc := Semigroup.mem_center_iff.mp hcen (p r)
    change p f * p r = p r * p f
    simp only [f, map_sub, map_one, sub_mul, mul_sub, one_mul, mul_one]
    rw [hc]
  have hsimple {T : Type u} [AddCommGroup T] [Module R T] [IsSimpleModule R T]
      (g : N →ₗ[R] T) (hg : Function.Surjective g) : ∀ t : T, f • t = 0 := by
    have hJ : N ≤ Ring.jacobson R :=
      CenterTopRegular.le_jacobson_of_forall_isNilpotent fun _ hx =>
        FPFNoeth.isNilpotent_of_mem hn hx
    have htor : Module.IsTorsionBySet R T N := fun t a =>
      Module.mem_annihilator.mp ((IsSemisimpleModule.jacobson_le_annihilator R T) (hJ a.property)) t
    let _ : Module (R ⧸ N) T := htor.module
    have : RingHomSurjective p := ⟨Ideal.Quotient.mk_surjective⟩
    have : IsSimpleModule (R ⧸ N) T :=
      (htor.semilinearMap.isSimpleModule_iff_of_bijective Function.bijective_id).mp inferInstance
    have heq : Module.annihilator (R ⧸ N) T = (Module.annihilator R T).map p := by
      ext t
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [Ideal.mem_map_iff_of_surjective p Ideal.Quotient.mk_surjective]
      constructor
      · intro h
        exact ⟨a, Module.mem_annihilator.mpr (fun x => Module.mem_annihilator.mp h x), rfl⟩
      · rintro ⟨b, hb, hbq⟩
        rw [← hbq]
        exact Module.mem_annihilator.mpr (fun x => Module.mem_annihilator.mp hb x)
    have hne : ¬ IsEssential (Module.annihilator (R ⧸ N) T) := by
      rw [heq]
      exact not_isEssential_map_annihilator_of_simple_quotient hf N hn hsp g hg
    have heid : IsIdempotentElem (p e) := he.map p
    have hact := acts_as_one_of_not_isEssential_annihilator hne (hfac T) heid hcen hs
    intro t
    change (1 - e) • t = 0
    rw [sub_smul, one_smul, show e • t = t from hact t, sub_self]
  let L : Submodule R N := Submodule.comap N.subtype ((N : Ideal R) ^ (2 : ℕ))
  let q : N →ₗ[R] N ⧸ L := L.mkQ
  let μ : N →ₗ[R] N ⧸ L :=
    { toFun := fun a => q (f • a)
      map_add' := fun a b => by rw [smul_add, map_add]
      map_smul' := fun r a => by
        rw [← map_smul, ← mul_smul, ← mul_smul, RingHom.id_apply]
        rw [← sub_eq_zero, ← map_sub, ← sub_smul]
        apply (Submodule.Quotient.mk_eq_zero L).mpr
        change (f * r - r * f) * (a : R) ∈ N ^ 2
        rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
        exact Ideal.mul_mem_mul (hfcomm r) a.property }
  let W := LinearMap.range μ
  have hW : W = ⊥ := by
    by_contra hW0
    have hWT : (⊥ : Submodule R W) ≠ ⊤ := by
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      intro h
      have hh : (⟨w, hw⟩ : W) ∈ (⊥ : Submodule R W) := h ▸ Submodule.mem_top
      exact hw0 (congrArg Subtype.val ((Submodule.mem_bot R).mp hh))
    obtain ⟨D, hD, hmax⟩ := wellFounded_gt.has_min {D : Submodule R W | D ≠ ⊤} ⟨⊥, hWT⟩
    have hco : IsCoatom D := ⟨hD, fun K hDK => by
      by_contra hK
      exact hmax K hK hDK⟩
    have : IsSimpleModule R (W ⧸ D) := isSimpleModule_iff_isCoatom.mpr hco
    let g : N →ₗ[R] W ⧸ D := D.mkQ ∘ₗ μ.rangeRestrict
    have hg : Function.Surjective g := D.mkQ_surjective.comp μ.surjective_rangeRestrict
    have hfix (a : N) : f • g a = g a := by
      rw [← map_smul]
      change D.mkQ (μ.rangeRestrict (f • a)) = D.mkQ (μ.rangeRestrict a)
      congr 1
      apply Subtype.ext
      change q (f • (f • a)) = q (f • a)
      rw [← mul_smul, hfidem.eq]
    have htr : Nontrivial (W ⧸ D) := IsSimpleModule.nontrivial R _
    obtain ⟨t, ht⟩ := exists_ne (0 : W ⧸ D)
    obtain ⟨a, rfl⟩ := hg t
    exact ht ((hfix a).symm.trans (hsimple g hg (g a)))
  have hstep (a : R) (ha : a ∈ N) : f * a ∈ N ^ 2 := by
    have hm : μ ⟨a, ha⟩ ∈ W := LinearMap.mem_range_self _ _
    rw [hW, Submodule.mem_bot] at hm
    exact (Submodule.Quotient.mk_eq_zero L).mp hm
  have hp (k : ℕ) (hk : k ≥ 1) (a : R) (ha : a ∈ N ^ k) : f * a ∈ N ^ (k + 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm 1 j, Ideal.IsTwoSided.pow_succ] at ha
    rw [show 1 + j + 1 = 2 + j by omega, Ideal.IsTwoSided.pow_add]
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Ideal.mul_mem_mul (hstep a ha) hb
    · intro a b ha hb
      rw [mul_add]
      exact Ideal.add_mem _ ha hb
  intro a ha
  have hpow (k : ℕ) : f * a ∈ N ^ (k + 1) := by
    induction k with
    | zero => rw [Submodule.pow_one]; exact N.mul_mem_left f ha
    | succ k ih =>
      have h := hp (k + 1) (by omega) _ ih
      rwa [← mul_assoc, hfidem.eq] at h
  have hn' := hpow n
  rw [Submodule.pow_succ, hn, Submodule.bot_mul, Submodule.mem_bot] at hn'
  exact hn'

end DartLean.PIFPFNoetherian

/-! ## The semiprime and quasi-Frobenius factors of a Noetherian FPF ring -/

namespace DartLean.PIFPFNoetherian

open FPFTriangular

variable {R : Type u} [Ring R]

/-- The left socle of a semiprime left Noetherian ring is a central summand. -/
theorem exists_central_socle_idempotent [IsNoetherianRing R] (hsp : P_11 R) :
    ∃ e : R, IsIdempotentElem e ∧ e ∈ Set.center R ∧ Ring.socle R = Ideal.span {e} := by
  obtain ⟨e, he, hs⟩ := exists_isIdempotentElem_socle hsp (IsNoetherian.noetherian _)
  have heSoc : e ∈ Ring.socle R := hs ▸ Submodule.mem_span_singleton_self e
  have hes (r : R) : e * r * e = e * r := by
    apply (DartLean.AraExchange.mem_span_idem he).mp
    rw [← hs]
    exact (Ring.socle R).mul_mem_right r heSoc
  have hfe (r : R) : (1 - e) * r * e = 0 := by
    apply hsp
    intro s
    have hz : e * s * (1 - e) = 0 := by rw [mul_sub, mul_one, hes, sub_self]
    calc
      ((1 - e) * r * e) * s * ((1 - e) * r * e) =
          (1 - e) * r * (e * s * (1 - e)) * r * e := by noncomm_ring
      _ = 0 := by rw [hz]; simp
  refine ⟨e, he, ?_, hs⟩
  rw [Semigroup.mem_center_iff]
  intro r
  exact ((hes r).symm.trans (by rw [mul_assoc, ere hfe])).symm

/-- A central corner whose left ideal is the socle is semisimple. -/
theorem socle_corner_isSemisimple {e : R} (he : IsIdempotentElem e)
    (hs : Ring.socle R = Ideal.span {e}) : IsSemisimpleRing he.Corner := by
  have hM : IsSemisimpleModule R ↥(Ideal.span ({e} : Set R)) := hs ▸ isSemisimpleModule_socle R
  have hF : Module.Finite R ↥(Ideal.span ({e} : Set R)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton _)
  have h1 : IsSemisimpleRing (Module.End R ↥(Ideal.span ({e} : Set R))) :=
    IsSemisimpleRing.moduleEnd R _
  have := isSemisimpleRing_mulOpposite_iff.mpr h1
  exact (Corner.equivEndOp he).symm.isSemisimpleRing

/-- The map of corners induced by a surjective quotient map. -/
def cornerMap {S : Type u} [Ring S] (p : R →+* S) {e : R} (he : IsIdempotentElem e) :
    he.Corner →+* (he.map p).Corner where
  toFun x := ⟨p x.val, (Subsemigroup.mem_corner_iff (he.map p)).mpr (by
    obtain ⟨h₁, h₂⟩ := (Subsemigroup.mem_corner_iff he).mp x.property
    exact ⟨by rw [← map_mul, h₁], by rw [← map_mul, h₂]⟩)⟩
  map_zero' := Subtype.ext (map_zero p)
  map_one' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext (map_add p _ _)
  map_mul' _ _ := Subtype.ext (map_mul p _ _)

theorem cornerMap_surjective {S : Type u} [Ring S] (p : R →+* S)
    (hp : Function.Surjective p) {e : R} (he : IsIdempotentElem e) :
    Function.Surjective (cornerMap p he) := by
  intro x
  obtain ⟨a, ha⟩ := hp x.val
  obtain ⟨h₁, h₂⟩ := (Subsemigroup.mem_corner_iff (he.map p)).mp x.property
  refine ⟨⟨e * a * e, (Subsemigroup.mem_corner_iff he).mpr ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [← mul_assoc, ← mul_assoc, he.eq]
  · rw [mul_assoc _ e e, he.eq]
  · change p (e * a * e) = x.val
    rw [map_mul, map_mul, ha, h₁, h₂]

/-- A Noetherian ring with semisimple quotient and nil kernel is Artinian. -/
theorem isArtinianRing_of_nil_ker [IsNoetherianRing R] {S : Type u} [Ring S]
    (p : R →+* S) (hp : Function.Surjective p) (hS : IsSemisimpleRing S)
    (hn : ∀ a ∈ RingHom.ker p, IsNilpotent a) : IsArtinianRing R := by
  have hker : RingHom.ker p = Ring.jacobson R := by
    apply le_antisymm (CenterTopRegular.le_jacobson_of_forall_isNilpotent hn)
    have h := Ideal.comap_jacobson_of_surjective (f := p) hp (K := (⊥ : Ideal S))
    rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot, ← RingHom.ker_eq_comap_bot] at h
    rw [← Ideal.jacobson_bot]
    exact (Ideal.jacobson_mono bot_le).trans h.ge
  have hA : IsArtinianRing (R ⧸ Ring.jacobson R) := by
    have : IsArtinianRing (R ⧸ RingHom.ker p) :=
      RingEquiv.isArtinianRing (RingHom.quotientKerEquivOfSurjective (f := p) hp).symm
    have hs : Function.Surjective (Ideal.Quotient.factor hker.le) := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    exact hs.isArtinianRing
  exact PIRBlocks.isArtinianRing_of_nil hA (hker ▸ hn)

/-- A Noetherian left FPF ring whose simple residual modules have semisimple annihilator quotients
is a product of a quasi-Frobenius ring and a semiprime ring. The criterion applies to PI and
semilocal rings. -/
theorem exists_qf_semiprime_split [IsNoetherianRing R] (hFPF : P_79.{u}.left R)
    (hfac : ∀ (T : Type u) [AddCommGroup T] [Module (R ⧸ Small.nilRad R) T]
      [IsSimpleModule (R ⧸ Small.nilRad R) T],
      IsSemisimpleRing ((R ⧸ Small.nilRad R) ⧸ Module.annihilator (R ⧸ Small.nilRad R) T)) :
    ∃ (e : R) (he : IsIdempotentElem e), e ∈ Set.center R ∧
      P_19 he.Corner ∧ P_11 (he.one_sub).Corner := by
  let N := Small.nilRad R
  let p := Ideal.Quotient.mk N
  obtain ⟨n, hn⟩ := Small.exists_pow_nilRad_eq_bot R
  have hsp : P_11 (R ⧸ N) := Small.semiprime_quotient_nilRad R
  have : IsNoetherianRing (R ⧸ N) := Small.isNoetherianRing_quotient ‹IsNoetherianRing R›
  obtain ⟨q, hq, hqc, hs⟩ := exists_central_socle_idempotent hsp
  obtain ⟨e, he, heq⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent p
    (fun a ha => FPFNoeth.isNilpotent_of_mem hn (Ideal.Quotient.eq_zero_iff_mem.mp ha))
    q (Ideal.Quotient.mk_surjective q) hq
  have hcen : p e ∈ Set.center (R ⧸ N) := heq ▸ hqc
  have hs' : Ring.socle (R ⧸ N) = Ideal.span {p e} := by rwa [heq]
  have hz := complementary_mul_zero hFPF N hn hsp hfac he hcen hs'
  have hfe (r : R) : (1 - e) * r * e = 0 := by
    have hx : (1 - e) * r * e ∈ N := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p ((1 - e) * r * e) = 0
      rw [map_mul, map_mul, map_sub, map_one, mul_assoc,
        Semigroup.mem_center_iff.mp hcen (p r), ← mul_assoc, sub_mul,
        one_mul, (he.map p).eq, sub_self, zero_mul]
    have h := hz _ hx
    rwa [← mul_assoc (1 - e), ← mul_assoc (1 - e), he.one_sub.eq] at h
  have hss : IsSemisimpleRing (he.map p).Corner :=
    socle_corner_isSemisimple (he.map p) hs'
  let B := he.Corner
  have hBnoeth : IsNoetherianRing B :=
    isNoetherianRing_of_surjective R B (first he hfe) (first_surjective he hfe)
  have hArt : IsArtinianRing B := isArtinianRing_of_nil_ker (cornerMap p he)
    (cornerMap_surjective p Ideal.Quotient.mk_surjective he) hss (fun x hx => by
      have hN : x.val ∈ N := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx)
      obtain ⟨k, hk⟩ := FPFNoeth.isNilpotent_of_mem hn hN
      refine ⟨k + 1, Subtype.ext ?_⟩
      have hxpow : ∀ j : ℕ, (x ^ (j + 1)).val = x.val ^ (j + 1) := by
        intro j
        induction j with
        | zero => rw [Nat.zero_add, pow_one, pow_one]
        | succ j ih =>
          rw [pow_succ, pow_succ]
          change (x ^ (j + 1)).val * x.val = _
          rw [ih]
          exact (pow_succ x.val (j + 1)).symm
      change (x ^ (k + 1)).val = 0
      rw [hxpow, pow_succ, hk, zero_mul])
  have hQF : P_19 B := ⟨hBnoeth, T_231
    ⟨first_FPF he hfe hFPF, T256.p22_of_isArtinianRing hArt, T256.p25_of_isArtinianRing hArt⟩⟩
  have hCog : P_102.{u}.left B := (T_87.mp (T_81 hQF).1).2
  have hc := mem_center_of_cogenerator he hfe hFPF hCog
  let C := (he.one_sub).Corner
  have hπ : Function.Injective (cornerMap p he.one_sub) := by
    intro x y hxy
    apply sub_eq_zero.mp
    let m := cornerMap p he.one_sub
    have hxy' : m x = m y := hxy
    have h : m (x - y) = 0 := (m.map_sub x y).trans (sub_eq_zero.mpr hxy')
    apply Subtype.ext
    have hN : (x - y).val ∈ N := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun w : (he.one_sub.map p).Corner => w.val) h)
    exact (((Subsemigroup.mem_corner_iff he.one_sub).mp (x - y).property).1).symm.trans
      (hz _ hN)
  have hC : P_11 C := P_11.well_defined
    (RingEquiv.ofBijective (cornerMap p he.one_sub) ⟨hπ,
      cornerMap_surjective p Ideal.Quotient.mk_surjective he.one_sub⟩).symm
    (MP_7_P_11 (he.one_sub.map p) hsp)
  exact ⟨e, he, hc, hQF, hC⟩

end DartLean.PIFPFNoetherian

namespace DartLean

namespace PIFPFNoetherian

open FPFTriangular

variable {R : Type u} [Ring R]

/-- Binary products satisfy any property preserved by finite products. -/
theorem prod_of_MP_5 {P : RingProperty.{u}} (h : MP_5.{u} P)
    {A B : Type u} [Ring A] [Ring B] (hA : P.left A) (hB : P.left B) :
    P.left (A × B) := by
  let C : Fin 2 → Type u := Fin.cases A (fun _ => B)
  let hC : ∀ i, Ring (C i) :=
    Fin.cases (motive := fun i => Ring (C i)) ‹Ring A› (fun _ => ‹Ring B›)
  let D : ULift.{u} (Fin 2) → Type u := fun i => C i.down
  let hD : ∀ i, Ring (D i) := fun i => hC i.down
  have hp : P.left (∀ i, D i) := h D (fun i =>
    Fin.cases (motive := fun j => P.left (C j)) hA (fun _ => hB) i.down)
  exact P.well_defined ((RingEquiv.piCongrLeft C Equiv.ulift).trans (RingEquiv.piFinTwo C)) hp

/-- A central idempotent and its complement give a binary product decomposition. -/
noncomputable def splitCentral {e : R} (he : IsIdempotentElem e) (hc : e ∈ Set.center R) :
    R ≃+* he.Corner × (he.one_sub).Corner := by
  have hfe (r : R) : (1 - e) * r * e = 0 := by
    rw [mul_assoc, Semigroup.mem_center_iff.mp hc, ← mul_assoc, fe he, zero_mul]
  let p := (first he hfe).prod (second he hfe)
  refine RingEquiv.ofBijective p ⟨?_, ?_⟩
  · intro a b hab
    have ha := congrArg (fun w : he.Corner × (he.one_sub).Corner => w.1.val + w.2.val) hab
    change a * e + (1 - e) * a = b * e + (1 - e) * b at ha
    rw [Semigroup.mem_center_iff.mp hc a, Semigroup.mem_center_iff.mp hc b,
      ← add_mul, ← add_mul, add_sub_cancel, one_mul, one_mul] at ha
    exact ha
  · rintro ⟨a, b⟩
    obtain ⟨ha', ha⟩ := (Subsemigroup.mem_corner_iff he).mp a.property
    obtain ⟨hb, hb'⟩ := (Subsemigroup.mem_corner_iff he.one_sub).mp b.property
    have hbe : b.val * e = 0 := by rw [← hb', mul_assoc, fe he, mul_zero]
    have haf : (1 - e) * a.val = 0 := by rw [← ha', ← mul_assoc, fe he, zero_mul]
    refine ⟨a.val + b.val, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (a.val + b.val) * e = a.val
      rw [add_mul, ha, hbe, add_zero]
    · change (1 - e) * (a.val + b.val) = b.val
      rw [mul_add, haf, hb, zero_add]

/-- Combine opposite-side Noetherianity and FPF from the two complementary corners. -/
theorem right_of_split {e : R} (he : IsIdempotentElem e) (hc : e ∈ Set.center R)
    (hQF : P_19 he.Corner) (hN : P_64.right (he.one_sub).Corner)
    (hF : P_79.{u}.right (he.one_sub).Corner) : P_64.right R ∧ P_79.{u}.right R := by
  let φ := (RingEquiv.op (splitCentral he hc)).trans
    (SemiArtinianSqZero.prodOpEquiv he.Corner (he.one_sub).Corner)
  have hQF' := P_19.symmetric hQF
  exact ⟨P_64.well_defined φ.symm (prod_of_MP_5 MP_5_P_64 hQF'.1 hN),
    P_79.well_defined φ.symm (prod_of_MP_5 MP_5_P_79 (T_256.mp hQF').2 hF)⟩

/-- Left-handed proof of the symmetry theorem. -/
theorem right_of_left (hpi : P_51 R) (hN : P_64.left R) (hF : P_79.{u}.left R) :
    P_64.right R ∧ P_79.{u}.right R := by
  have : IsNoetherianRing R := hN
  have hpi' := P51.P_51_of_surjective (Ideal.Quotient.mk (Small.nilRad R))
    Ideal.Quotient.mk_surjective hpi
  obtain ⟨e, he, hc, hQF, hsp⟩ :=
    exists_qf_semiprime_split hF (fun T => semisimple_quotient_annihilator_of_PI hpi' (T := T))
  have hcc : 1 - e ∈ Set.center R := by
    rw [Semigroup.mem_center_iff]
    intro r
    rw [mul_sub, sub_mul, mul_one, one_mul, Semigroup.mem_center_iff.mp hc]
  let C := (he.one_sub).Corner
  have hNC : IsNoetherianRing C := MP_7_P_64 he.one_sub hN
  have hFC := FPFNoetherianSemiprime.P_79_left_corner he.one_sub hcc hF
  let p := PIRegularSI.cproj he.one_sub hcc
  have hpiC := P51.P_51_of_surjective p
    (fun x => ⟨x.val, PIRegularSI.cproj_corner he.one_sub hcc x⟩) hpi
  have : IsNoetherianRing Cᵐᵒᵖᵐᵒᵖ := isNoetherianRing_of_ringEquiv C (RingEquiv.opOp C)
  have hNC' : P_64.right C :=
    PISemiprimeNoetherian.isNoetherianRing_of_right (P_11.symmetric hsp) (P_51.symmetric hpiC)
  exact right_of_split he hc hQF hNC' (rightFPF_of_semiprime hsp hpiC hNC hFC)

end PIFPFNoetherian

variable {R : Type u} [Ring R]

/-- A PI right Noetherian right FPF ring is left Noetherian and left FPF. -/
@[dart_ring_theorem]
theorem T_101441 :
    P_51 R ∧ P_64.right R ∧ P_79.{u}.right R → P_64.left R ∧ P_79.{u}.left R := by
  rintro ⟨hpi, hN, hF⟩
  have h := PIFPFNoetherian.right_of_left (P_51.symmetric hpi) hN hF
  exact ⟨(RingProperty.left_iff_right_op R).mpr h.1, (RingProperty.left_iff_right_op R).mpr h.2⟩

/-- Mirror of `T_101441`. -/
theorem T_101441_mirror :
    P_51 R ∧ P_64.left R ∧ P_79.{u}.left R → P_64.right R ∧ P_79.{u}.right R :=
  fun ⟨hpi, hN, hF⟩ => PIFPFNoetherian.right_of_left hpi hN hF

end DartLean
