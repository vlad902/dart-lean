module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import DartLean.Slop.RingTheorems.T_101512.KrullSections
public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.CommutativeAlgebra.FiniteIntegralClosureOfLocal
public import TauCeti.RingTheory.Etale.IntegralClosure
public import Mathlib.RingTheory.TensorProduct.Finite
public import DartLean.Slop.RingTheorems.T_102172.FormalCurve
public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing

@[expose] public section

/-! # The finite-cover certificate -/

section

/-! ## Denominators in finite module images

A functional to the fraction field that fixes scalars sends the image of a finite module
into a submodule with a common denominator. If the powers of an element have zero
intersection, such an image cannot contain all the inverse powers of that element.
Over a Krull domain, a relation on two entries with disjoint prime divisors has a
unique scalar coefficient over the domain.
-/

namespace DartLean.J2JapaneseDenominators

section Pair

variable {B : Type*} [CommRing B]

/-- The relations on the row with entries `a` and `b`. -/
def pairKernel (a b : B) : Submodule B (B × B) :=
  LinearMap.ker (a • LinearMap.fst B B B + b • LinearMap.snd B B B)

theorem mem_pairKernel {a b : B} {x : B × B} :
    x ∈ pairKernel a b ↔ a * x.1 + b * x.2 = 0 :=
  Iff.rfl

variable [IsDomain B]

private theorem scalar_of_pair_relation (hB : IsKrullDomainPred B) {a b x y : B} (ha : a ≠ 0)
    (hdisj : ∀ P : KrullSections.HeightOne B, a ∉ P.val ∨ b ∉ P.val)
    (hxy : a * x + b * y = 0) : ∃ c : B, x = -b * c ∧ y = a * c := by
  have hay : a ∣ y := KrullSections.exists_of_local_dvd hB ha fun P => by
    let g := algebraMap B (KrullSections.Loc P)
    rcases hdisj P with h | h
    · exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ a).mpr h).dvd
    · have hby : b * y = a * (-x) := by
        rw [mul_neg]
        exact eq_neg_of_add_eq_zero_right hxy
      have hgdvd : g a ∣ g b * g y := ⟨g (-x), by rw [← map_mul, hby, map_mul]⟩
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ _ b).mpr h).dvd_mul_left.mp hgdvd
  obtain ⟨c, rfl⟩ := hay
  refine ⟨c, mul_left_cancel₀ ha ?_, rfl⟩
  rw [← mul_assoc, mul_neg, mul_comm a b, neg_mul, mul_assoc]
  exact eq_neg_of_add_eq_zero_left hxy

/-- The relation module is free on `(-b,a)` when the prime divisors of the
two entries are disjoint. -/
noncomputable def pairKernelEquiv (hB : IsKrullDomainPred B) {a b : B} (ha : a ≠ 0)
    (hdisj : ∀ P : KrullSections.HeightOne B, a ∉ P.val ∨ b ∉ P.val) :
    B ≃ₗ[B] pairKernel a b :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨(-b * c, a * c), mem_pairKernel.mpr (by ring)⟩
      map_add' := fun c d => Subtype.ext (Prod.ext (mul_add _ _ _) (mul_add _ _ _))
      map_smul' := fun r c => Subtype.ext (Prod.ext (mul_left_comm _ _ _) (mul_left_comm _ _ _)) }
    ⟨fun c d h => mul_left_cancel₀ ha (congrArg (fun z : pairKernel a b => z.val.2) h),
      fun z => by
        obtain ⟨c, hx, hy⟩ := scalar_of_pair_relation hB ha hdisj (mem_pairKernel.mp z.property)
        exact ⟨c, Subtype.ext (Prod.ext hx.symm hy.symm)⟩⟩

@[simp]
theorem pairKernelEquiv_apply (hB : IsKrullDomainPred B) {a b : B} (ha : a ≠ 0)
    (hdisj : ∀ P : KrullSections.HeightOne B, a ∉ P.val ∨ b ∉ P.val) (c : B) :
    (pairKernelEquiv hB ha hdisj c).val = (-b * c, a * c) :=
  rfl

end Pair

/-- Dividing both entries of a row by the `(2*n)`-th power modulo an ideal gives a
relation whose product with the `n`-th power is the original pair relation. -/
theorem exists_pair_multiple_mod_ideal {B : Type*} [CommRing B] (I : Ideal B) {a b y : B}
    (ha : ∀ n : ℕ, (Ideal.Quotient.mk I y) ^ n ∣ Ideal.Quotient.mk I a)
    (hb : ∀ n : ℕ, (Ideal.Quotient.mk I y) ^ n ∣ Ideal.Quotient.mk I b) (n : ℕ) :
    ∃ x z : B, a * x + b * z ∈ I ∧ y ^ n * x + b ∈ I ∧ y ^ n * z - a ∈ I := by
  let π := Ideal.Quotient.mk I
  obtain ⟨a', ha'⟩ := ha (n + n)
  obtain ⟨b', hb'⟩ := hb (n + n)
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b'
  change π a = (π y) ^ (n + n) * π a₀ at ha'
  change π b = (π y) ^ (n + n) * π b₀ at hb'
  rw [pow_add] at ha' hb'
  refine ⟨-(y ^ n * b₀), y ^ n * a₀, ?_, ?_, ?_⟩
  all_goals
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π _ = 0
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, ha', hb']
    ring

/-- A specialization that lifts the relations modulo a cut ideal hits a multiple of
the standard pair relation with each prescribed denominator. -/
theorem pairKernel_hits_of_lifts {A B M : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [AddCommGroup M] [Module A M] (I : Ideal A) {a b y : A}
    (hI : I ≤ RingHom.ker (algebraMap A B))
    (ha : ∀ n : ℕ, (Ideal.Quotient.mk I y) ^ n ∣ Ideal.Quotient.mk I a)
    (hb : ∀ n : ℕ, (Ideal.Quotient.mk I y) ^ n ∣ Ideal.Quotient.mk I b)
    (hB : IsKrullDomainPred B) (haB : algebraMap A B a ≠ 0)
    (hdisj : ∀ P : KrullSections.HeightOne B, algebraMap A B a ∉ P.val ∨ algebraMap A B b ∉ P.val)
    (f : M →ₗ[A] pairKernel (algebraMap A B a) (algebraMap A B b))
    (hlift : ∀ x z : A, a * x + b * z ∈ I →
      ∃ m, (f m).val = (algebraMap A B x, algebraMap A B z)) (n : ℕ) :
    ∃ m, (algebraMap A B y) ^ n • f m = pairKernelEquiv hB haB hdisj 1 := by
  let g := algebraMap A B
  obtain ⟨x, z, hxz, hx, hz⟩ := exists_pair_multiple_mod_ideal I ha hb n
  obtain ⟨m, hm⟩ := hlift x z hxz
  have hx' : g (y ^ n * x + b) = 0 := hI hx
  have hz' : g (y ^ n * z - a) = 0 := hI hz
  rw [map_add, map_mul, map_pow] at hx'
  rw [map_sub, map_mul, map_pow] at hz'
  refine ⟨m, Subtype.ext ?_⟩
  change (g y) ^ n • (f m).val = (pairKernelEquiv hB haB hdisj 1).val
  rw [hm, pairKernelEquiv_apply, mul_one, mul_one]
  exact Prod.ext (eq_neg_of_add_eq_zero_left hx') (sub_eq_zero.mp hz')

variable {A D F E M : Type*} [CommRing A] [CommRing D] [IsDomain D] [Field F] [Field E]
  [Algebra A D] [Algebra D F] [Algebra A F] [IsScalarTower A D F] [IsFractionRing D F]
  [Algebra F E] [Algebra A E] [IsScalarTower A F E] [AddCommGroup M] [Module A M]
  [Module.Finite A M]

/-- Inverse powers of a nonzero element with separated powers escape every finite module image. -/
theorem not_forall_inv_pow_mem_range (y : D) (hy : y ≠ 0)
    (hsep : ∀ d : D, (∀ n : ℕ, y ^ n ∣ d) → d = 0) (f : M →ₗ[A] E) :
    ¬ ∀ n : ℕ, (((algebraMap F E) (algebraMap D F y)) ^ n)⁻¹ ∈ LinearMap.range f := by
  intro h
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : E) ≠ 0)
  have hp_map (z : F) : p (algebraMap F E z) = z := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hp, smul_eq_mul, mul_one]
  let g : M →ₗ[A] F := (p.restrictScalars A).comp f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors D) s g
  have hclears (x : M) : IsLocalization.IsInteger D (algebraMap D F (d : D) * g x) := by
    have hx : x ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => simpa only [Algebra.smul_def] using hd x hx
    | zero => simpa only [map_zero, mul_zero] using IsLocalization.isInteger_zero (R := D) (S := F)
    | add x z _ _ hx hz =>
      rw [map_add, mul_add]
      exact IsLocalization.isInteger_add hx hz
    | smul a x _ hx =>
      rw [map_smul, ← IsScalarTower.algebraMap_smul D a, Algebra.smul_def, mul_left_comm,
        ← Algebra.smul_def]
      exact IsLocalization.isInteger_smul hx
  have hyF : algebraMap D F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr hy
  have hd0 : (d : D) ≠ 0 := nonZeroDivisors.coe_ne_zero d
  apply hd0
  apply hsep
  intro n
  obtain ⟨x, hx⟩ := h n
  have hg : g x = ((algebraMap D F y) ^ n)⁻¹ := by
    change p (f x) = _
    rw [hx, ← map_pow, ← map_inv₀, hp_map]
  obtain ⟨a, ha⟩ := hclears x
  refine ⟨a, IsFractionRing.injective D F ?_⟩
  rw [map_mul, map_pow, ha, hg, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n hyF), mul_one]

end DartLean.J2JapaneseDenominators

end

section

/-! ## Integral elements of a finite étale local order

Over a Japanese base, the integral elements in a finite étale order over a normal
localization form a finite module over the original base. The generic field factors
of the order give the finiteness through their integral closures.
-/

open scoped TensorProduct

namespace DartLean.J2JapaneseDenominators

universe u

section HeightOne

variable {A : Type u} [CommRing A] [IsDomain A]

/-- Realize a height-one localization inside the fraction field. -/
noncomputable def heightOneEmbedding (P : KrullSections.HeightOne A) :
    KrullSections.Loc P →ₐ[A] FractionRing A := by
  let M := P.val.primeCompl
  let V := KrullSections.Loc P
  let : Algebra V (FractionRing A) := IsLocalization.localizationAlgebraOfSubmonoidLe
    V (FractionRing A) M (nonZeroDivisors A) P.val.primeCompl_le_nonZeroDivisors
  let : IsScalarTower A V (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le
      V (FractionRing A) M (nonZeroDivisors A) P.val.primeCompl_le_nonZeroDivisors
  exact IsScalarTower.toAlgHom A V (FractionRing A)

/-- The valuation subalgebra defined by a height-one prime. -/
noncomputable def heightOneOrder (P : KrullSections.HeightOne A) :
    Subalgebra A (FractionRing A) :=
  (heightOneEmbedding P).range

/-- The height-one orders of a Krull domain are PIDs. -/
theorem isPrincipalIdealRing_heightOneOrder (hA : IsKrullDomainPred A)
    (P : KrullSections.HeightOne A) : IsPrincipalIdealRing (heightOneOrder P) := by
  let V := KrullSections.Loc P
  let : IsDiscreteValuationRing V := hA.1 _ P.property.1 P.property.2
  have hd : Function.Injective (heightOneEmbedding P) := by
    let M := P.val.primeCompl
    let : Algebra V (FractionRing A) := IsLocalization.localizationAlgebraOfSubmonoidLe
      V (FractionRing A) M (nonZeroDivisors A) P.val.primeCompl_le_nonZeroDivisors
    let : IsScalarTower A V (FractionRing A) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le
        V (FractionRing A) M (nonZeroDivisors A) P.val.primeCompl_le_nonZeroDivisors
    let : IsFractionRing V (FractionRing A) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M V (FractionRing A)
    exact IsFractionRing.injective V (FractionRing A)
  let e := AlgEquiv.ofInjective (heightOneEmbedding P) hd
  exact IsPrincipalIdealRing.of_surjective e e.surjective

/-- If all height-one orders contain a fraction, the base ring contains it. -/
theorem mem_base_range_of_mem_heightOneOrders (hA : IsKrullDomainPred A)
    {x : FractionRing A} (hx : ∀ P : KrullSections.HeightOne A, x ∈ heightOneOrder P) :
    x ∈ (algebraMap A (FractionRing A)).range := by
  apply hA.2.1
  intro P hp hht
  let Q : KrullSections.HeightOne A := ⟨P, hp, hht⟩
  obtain ⟨y, rfl⟩ := hx Q
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj Q.val.primeCompl y
  refine ⟨a, s, s.property, ?_⟩
  change heightOneEmbedding Q y * _ = _
  simpa only [map_mul, AlgHom.commutes] using congrArg (heightOneEmbedding Q) h

/-- Integrality of an algebraic element over a Krull domain follows from integrality over its
height-one orders. -/
theorem isIntegral_of_heightOneOrders (hA : IsKrullDomainPred A)
    {L : Type*} [Field L] [Algebra A L] [Algebra (FractionRing A) L]
    [IsScalarTower A (FractionRing A) L] [Algebra.IsIntegral (FractionRing A) L]
    {x : L} (hx : ∀ P : KrullSections.HeightOne A, IsIntegral (heightOneOrder P) x) :
    IsIntegral A x := by
  let (P : KrullSections.HeightOne A) : IsPrincipalIdealRing (heightOneOrder P) :=
    isPrincipalIdealRing_heightOneOrder hA P
  exact isIntegral_of_forall_isIntegral heightOneOrder
    (fun _ hz => mem_base_range_of_mem_heightOneOrders hA hz) hx

end HeightOne

variable {A S : Type u} [CommRing A] [IsDomain A] [CommRing S] [Algebra A S]

/-- In a finite étale order over a normal intermediate ring in the fraction field, the
elements integral over a Japanese base form a finite module. -/
theorem finite_integralClosure_of_etale (R : Type u) [CommRing R]
    [Algebra A R] [Algebra R (FractionRing A)] [IsScalarTower A R (FractionRing A)]
    [IsIntegrallyClosedIn R (FractionRing A)] [Algebra R S] [IsScalarTower A R S]
    [Algebra.Etale R S] [Module.Finite R S] (hJap : P138.IsJapanese A) :
    Module.Finite A (integralClosure A S) := by
  let K := FractionRing A
  let G := K ⊗[R] S
  let : Module.Finite K G := inferInstance
  let : IsArtinianRing G := isArtinian_of_tower K inferInstance
  let (m : MaximalSpectrum G) : Field (G ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let (m : MaximalSpectrum G) : Module.Finite A (integralClosure A (G ⧸ m.asIdeal)) :=
    hJap (G ⧸ m.asIdeal) inferInstance
  let e := TauCeti.IsIntegralClosure.equivPiIntegralClosureQuotient A R K S (integralClosure A S)
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

end DartLean.J2JapaneseDenominators

end

section

/-! ## The transverse surface and the finite-cover certificate

The transverse surface retains the required ideal powers after cutting. The finite
cover supplies integral relation lifts over that surface, which contradict the
finiteness of the integral elements over a Japanese base.
-/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing

universe u

variable {A : Type u} [CommRing A]

open J2JapaneseDenominators

/-- A finite cover together with the pair-relation projection after specialization.
The projection takes the elements of the local étale order integral over the original
base to a relation module over a Krull domain. The scalar of a relation can then be reduced
to the residue field, where the base parameter has separated powers in the contracted domain. -/
structure CoverCertificate (A : Type u) [CommRing A] where
  R : Type u
  [commR : CommRing R]
  [algR : Algebra A R]
  [algRK : Algebra R (FractionRing A)]
  [towerARK : IsScalarTower A R (FractionRing A)]
  [closedR : IsIntegrallyClosedIn R (FractionRing A)]
  S : Type u
  [commS : CommRing S]
  [algS : Algebra A S]
  [algRS : Algebra R S]
  [towerARS : IsScalarTower A R S]
  [etaleS : Algebra.Etale R S]
  [finiteS : Module.Finite R S]
  D : Type u
  [commD : CommRing D]
  [domD : IsDomain D]
  [algD : Algebra A D]
  T : Type u
  [commT : CommRing T]
  [domT : IsDomain T]
  [algT : Algebra A T]
  krullT : IsKrullDomainPred T
  K : Type u
  [fieldK : Field K]
  [algDK : Algebra D K]
  [fractionK : IsFractionRing D K]
  [algK : Algebra A K]
  [towerK : IsScalarTower A D K]
  E : Type u
  [fieldE : Field E]
  [algE : Algebra A E]
  [algTE : Algebra T E]
  [towerTE : IsScalarTower A T E]
  [algKE : Algebra K E]
  [towerKE : IsScalarTower A K E]
  y : A
  y_ne_zero : algebraMap A D y ≠ 0
  separated : ∀ d : D, (∀ n : ℕ, (algebraMap A D y) ^ n ∣ d) → d = 0
  cut : Ideal A
  cut_zero : cut ≤ RingHom.ker (algebraMap A T)
  a : A
  b : A
  a_power : ∀ n : ℕ, (Ideal.Quotient.mk cut y) ^ n ∣ Ideal.Quotient.mk cut a
  b_power : ∀ n : ℕ, (Ideal.Quotient.mk cut y) ^ n ∣ Ideal.Quotient.mk cut b
  a_ne_zero : algebraMap A T a ≠ 0
  disjoint : ∀ P : KrullSections.HeightOne T, algebraMap A T a ∉ P.val ∨ algebraMap A T b ∉ P.val
  project : integralClosure A S →ₗ[A] pairKernel (algebraMap A T a) (algebraMap A T b)
  lifts : ∀ x z : A, a * x + b * z ∈ cut →
    ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z)

/-- A cover certificate contradicts Japaneseness by the unbounded inverse-powers test. -/
theorem CoverCertificate.not_japanese [IsDomain A] (C : CoverCertificate A)
    (hJap : P138.IsJapanese A) : False := by
  let := C.commR
  let := C.algR
  let := C.algRK
  let := C.towerARK
  let := C.closedR
  let := C.commS
  let := C.algS
  let := C.algRS
  let := C.towerARS
  let := C.etaleS
  let := C.finiteS
  let := C.commD
  let := C.domD
  let := C.algD
  let := C.commT
  let := C.domT
  let := C.algT
  let := C.fieldK
  let := C.algDK
  let := C.fractionK
  let := C.algK
  let := C.towerK
  let := C.fieldE
  let := C.algE
  let := C.algTE
  let := C.towerTE
  let := C.algKE
  let := C.towerKE
  let M := integralClosure A C.S
  let : Module.Finite A M := finite_integralClosure_of_etale C.R hJap
  let scalar : pairKernel (algebraMap A C.T C.a) (algebraMap A C.T C.b) →ₗ[C.T] C.T :=
    (pairKernelEquiv C.krullT C.a_ne_zero C.disjoint).symm.toLinearMap
  let f : M →ₗ[A] C.E :=
    ((Algebra.ofId C.T C.E).toLinearMap.restrictScalars A).comp
      ((scalar.restrictScalars A).comp C.project)
  apply not_forall_inv_pow_mem_range (F := C.K) _ C.y_ne_zero C.separated f
  intro n
  obtain ⟨x, hx⟩ := pairKernel_hits_of_lifts C.cut C.cut_zero C.a_power C.b_power
    C.krullT C.a_ne_zero C.disjoint C.project C.lifts n
  refine ⟨x, ?_⟩
  have he := congrArg scalar hx
  have heT : (algebraMap A C.T C.y) ^ n * scalar (C.project x) = 1 := by
    simpa [scalar, smul_eq_mul] using he
  have heE := congrArg (algebraMap C.T C.E) heT
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply A C.T C.E, map_one] at heE
  change algebraMap C.T C.E (scalar (C.project x)) = _
  rw [← IsScalarTower.algebraMap_apply A C.D C.K,
    ← IsScalarTower.algebraMap_apply A C.K C.E]
  exact (mul_eq_one_iff_inv_eq₀ (left_ne_zero_of_mul_eq_one heE)).mp heE |>.symm

/-- The complete surface obtained by transverse cutting at the formal curve's
contracted prime. Its image of the base localization is adically dense. -/
structure TransverseDomain (q L J : Ideal A) [q.IsPrime] where
  D : Type u
  [commD : CommRing D]
  [domD : IsDomain D]
  [localD : IsLocalRing D]
  [noethD : IsNoetherianRing D]
  [completeD : IsAdicComplete (maximalIdeal D) D]
  [algD : Algebra A D]
  [algLocal : Algebra (Localization.AtPrime q) D]
  [towerD : IsScalarTower A (Localization.AtPrime q) D]
  [localMap : IsLocalHom (algebraMap (Localization.AtPrime q) D)]
  dimD : ringKrullDim D = 2
  cut_zero : L ≤ RingHom.ker (algebraMap A D)
  ideal_primary : (J.map (algebraMap A D)).radical = maximalIdeal D
  approx : ∀ a : D, ∀ n : ℕ, ∃ b : Localization.AtPrime q,
    a - algebraMap (Localization.AtPrime q) D b ∈ maximalIdeal D ^ n

/-- The extension of an ideal in the contracted prime has maximal radical when
it contains a power of an ideal already having maximal radical on the surface. -/
noncomputable def TransverseDomain.of_containingPower {q L P J : Ideal A} [q.IsPrime]
    (S : TransverseDomain q L P) {t : ℕ}
    (ht : (P ^ t).map (algebraMap A (Localization.AtPrime q)) ≤
      J.map (algebraMap A (Localization.AtPrime q))) (hJq : J ≤ q) :
    TransverseDomain q L J := by
  let := S.commD
  let := S.domD
  let := S.localD
  let := S.noethD
  let := S.completeD
  let := S.algD
  let := S.algLocal
  let := S.towerD
  let := S.localMap
  let g := algebraMap A S.D
  let T := Localization.AtPrime q
  let f := algebraMap A T
  let v := algebraMap T S.D
  have he : v.comp f = g := (IsScalarTower.algebraMap_eq A T S.D).symm
  have hmap : (P.map g) ^ t ≤ J.map g := by
    have hh := Ideal.map_mono (f := v) ht
    rw [Ideal.map_map, Ideal.map_map, he, Ideal.map_pow] at hh
    exact hh
  have hJ' : J.map g ≤ maximalIdeal S.D := by
    have hh := Ideal.map_mono (f := f) hJq
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal q T] at hh
    have hl := Ideal.map_mono (f := v) hh
    rw [Ideal.map_map, he] at hl
    exact hl.trans (IsLocalRing.map_maximalIdeal_le v)
  have hr : (J.map g).radical = maximalIdeal S.D := by
    refine le_antisymm ((Ideal.radical_mono hJ').trans_eq
      (maximalIdeal.isMaximal S.D).isPrime.radical) ?_
    rw [← S.ideal_primary]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n * t, by
      rw [pow_mul]
      exact hmap (Ideal.pow_mem_pow hn t)⟩
  exact { S with ideal_primary := hr }

end DartLean.J2JapaneseSemiNoetherian

end

section

/-! ## Assembling the finite-cover certificate -/

namespace DartLean.J2JapaneseSemiNoetherian

open IsLocalRing J2JapaneseDenominators

universe u

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
variable {T S : Type u} [CommRing T] [IsDomain T] [IsLocalRing T] [Algebra A T]
  [CommRing S] [Algebra A S]

/-- A finite étale order and its relation lifts give a cover certificate when the
normalized surface is centered at the contracted prime. -/
noncomputable def coverCertificateOfEtaleOrder
    (q r cut : Ideal A) [q.IsPrime] [r.IsPrime]
    [Algebra (Localization.AtPrime r) S] [IsScalarTower A (Localization.AtPrime r) S]
    [Algebra.Etale (Localization.AtPrime r) S] [Module.Finite (Localization.AtPrime r) S]
    (hT : IsKrullDomainPred T) (hcenter : (maximalIdeal T).comap (algebraMap A T) = q)
    (y a b : A) (hy : Ideal.Quotient.mk q y ≠ 0)
    (hsep : ∀ d : A ⧸ q, (∀ n : ℕ, (Ideal.Quotient.mk q y) ^ n ∣ d) → d = 0)
    (hcut : cut ≤ RingHom.ker (algebraMap A T))
    (ha : a ∈ dividedPowerIdeal cut y) (hb : b ∈ dividedPowerIdeal cut y)
    (ha₀ : algebraMap A T a ≠ 0)
    (hdisj : ∀ P : KrullSections.HeightOne T, algebraMap A T a ∉ P.val ∨ algebraMap A T b ∉ P.val)
    (project : integralClosure A S →ₗ[A] pairKernel (algebraMap A T a) (algebraMap A T b))
    (lifts : ∀ x z : A, a * x + b * z ∈ cut →
      ∃ m, (project m).val = (algebraMap A T x, algebraMap A T z)) :
    CoverCertificate A := by
  let R := Localization.AtPrime r
  let D := A ⧸ q
  let K := FractionRing D
  let E := ResidueField T
  let : Algebra A E := Algebra.compHom E (algebraMap A T)
  let : IsScalarTower A T E := IsScalarTower.of_algebraMap_eq' rfl
  have hker : RingHom.ker (algebraMap A E) = q := by
    ext x
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A T E, ← hcenter]
    exact Ideal.Quotient.eq_zero_iff_mem
  let g : D →+* E := Ideal.Quotient.lift q (algebraMap A E) (fun _ hz =>
    RingHom.mem_ker.mp (hker.symm ▸ hz))
  have hg : Function.Injective g := RingHom.lift_injective_of_ker_le_ideal q _ hker.le
  let : Algebra K E := (IsFractionRing.lift hg).toAlgebra
  let : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply A D K]
    change algebraMap A E x = IsFractionRing.lift hg (algebraMap D K (Ideal.Quotient.mk q x))
    rw [IsFractionRing.lift_algebraMap]
    rfl
  let : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R r.primeCompl r.primeCompl_le_nonZeroDivisors
  exact {
    R := R
    S := S
    D := D
    T := T
    krullT := hT
    K := K
    E := E
    y := y
    y_ne_zero := hy
    separated := hsep
    cut := cut
    cut_zero := hcut
    a := a
    b := b
    a_power := mem_dividedPowerIdeal_iff.mp ha
    b_power := mem_dividedPowerIdeal_iff.mp hb
    a_ne_zero := ha₀
    disjoint := hdisj
    project := project
    lifts := lifts }

end DartLean.J2JapaneseSemiNoetherian

end
