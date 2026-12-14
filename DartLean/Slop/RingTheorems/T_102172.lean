module

public import DartLean.Slop.ChainConditions.SemiNoetherianCommutative
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.RingProperties.P_139.Meta
public import DartLean.Slop.RingTheorems.T_101415
public import DartLean.Slop.RingTheorems.T_101512.KrullSections
public import DartLean.Slop.RingTheorems.T_102172.Certificate
public import DartLean.Slop.RingTheorems.T_102172.FormalCurve
public import DartLean.Slop.RingTheorems.T_102172.PencilGenericFibre
public import DartLean.Slop.RingTheorems.T_102172.PencilOrders
public import DartLean.Slop.RingTheorems.T_102172.ProjectionAtKernel
public import DartLean.Slop.RingTheorems.T_102172.TransverseSurface
public import TauCeti.RingTheory.AdicCompletion.Noetherian

@[expose] public section

/-! # Semi-Noetherianity of J-2 Japanese domains

Pass to the finite normalization and localize at a maximal ideal. In the resulting normal
local domain, a nonzero ideal equal to its product with the maximal ideal would give a
nonfinite normalization in a finite extension of the fraction field. The latter step uses
a formal curve, a transverse complete surface, and a finite cover.
-/

namespace DartLean
namespace J2JapaneseSemiNoetherian

open IsLocalRing Polynomial

universe u

variable {A : Type u} [CommRing A]

/-- Every ideal equal to its product with the maximal ideal vanishes on completion. -/
theorem le_iInf_pow_of_mul_eq [IsLocalRing A] {I : Ideal A}
    (hI : maximalIdeal A * I = I) : I ≤ ⨅ n : ℕ, maximalIdeal A ^ n := by
  refine le_iInf fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← hI]
    exact Ideal.mul_mono le_rfl ih

/-- The sum of the ideals equal to their product with the maximal ideal has the same property. -/
theorem exists_greatest_mul_eq [IsLocalRing A] :
    ∃ I : Ideal A, maximalIdeal A * I = I ∧
      ∀ J : Ideal A, maximalIdeal A * J = J → J ≤ I := by
  let J (i : {J : Ideal A // maximalIdeal A * J = J}) := i.val
  refine ⟨⨆ i, J i, ?_, fun K hK => le_iSup J ⟨K, hK⟩⟩
  rw [Ideal.mul_iSup]
  exact iSup_congr fun i => i.property

private theorem map_ne_bot_of_injective {B : Type*} [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) {I : Ideal A} (hI : I ≠ ⊥) :
    I.map f ≠ ⊥ :=
  fun h => hI ((Ideal.map_eq_bot_iff_of_injective hf).mp h)

/-- The range of a linear map on an ideal divisible by the maximal ideal is again divisible
by the maximal ideal. -/
private theorem mul_range_eq [IsLocalRing A] {I : Ideal A} (hI : maximalIdeal A * I = I)
    (f : I →ₗ[A] A) : maximalIdeal A * f.range = f.range := by
  have htop : maximalIdeal A • (⊤ : Submodule A I) = ⊤ := by
    apply Submodule.map_injective_of_injective I.subtype_injective
    rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul, hI]
  rw [← Ideal.smul_eq_mul, ← Submodule.map_top, ← Submodule.map_smul'', htop]

/-- The largest ideal divisible by the maximal ideal of a local Krull domain lies in no
height-one prime unless it is zero. -/
theorem not_le_heightOne_of_greatest_mul_eq [IsDomain A] [IsLocalRing A]
    (hKrull : IsKrullDomainPred A) {I : Ideal A} (hI : maximalIdeal A * I = I)
    (hgreatest : ∀ J : Ideal A, maximalIdeal A * J = J → J ≤ I) (hI0 : I ≠ ⊥)
    (P : KrullSections.HeightOne A) : ¬ I ≤ P.val := by
  classical
  intro hIP
  let V := KrullSections.Loc P
  let g := algebraMap A V
  have : IsDiscreteValuationRing V := hKrull.1 P.val P.property.1 P.property.2
  obtain ⟨a, ha⟩ := KrullSections.exists_uniformizer hKrull P
  have ha0 : a ≠ 0 := fun h => ha.ne_zero (by simp [h])
  obtain ⟨b, hb, hab⟩ := KrullSections.exists_compensator hKrull P ha0
  have hbu : IsUnit (g b) := (IsLocalization.AtPrime.isUnit_to_map_iff V P.val b).mpr hb
  have hdiv (x : I) : a ∣ b * (x : A) := by
    apply KrullSections.exists_of_local_dvd hKrull ha0
    intro Q
    rw [map_mul]
    by_cases h : P = Q
    · subst Q
      have hx : g x ∈ maximalIdeal V :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff V P.val x).mpr (hIP x.property)
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ha,
        Ideal.mem_span_singleton] at hx
      exact dvd_mul_of_dvd_right hx _
    · exact dvd_mul_of_dvd_left (hab Q h) _
  choose q hq using hdiv
  let f : I →ₗ[A] A :=
    { toFun := q
      map_add' := fun x y => mul_left_cancel₀ ha0 (by
        rw [← hq, mul_add, ← hq, ← hq]
        exact mul_add _ _ _)
      map_smul' := fun r x => mul_left_cancel₀ ha0 (by
        rw [← hq]
        change b * (r * (x : A)) = a * (r * q x)
        rw [mul_left_comm _ r, mul_left_comm _ r, hq]) }
  have hf (x : I) : f x ∈ I := hgreatest f.range (mul_range_eq hI f) ⟨x, rfl⟩
  let J := I.map g
  obtain ⟨c, hc⟩ := (show J.IsPrincipal from IsPrincipalIdealRing.principal J)
  have hc0 : c ≠ 0 := by
    intro hz
    apply map_ne_bot_of_injective g (IsLocalization.injective V P.val.primeCompl_le_nonZeroDivisors) hI0
    rw [show I.map g = Ideal.span {c} from hc, hz, Ideal.span_singleton_zero]
  have hle : J ≤ Ideal.span {g a * c} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hfx : g (f ⟨x, hx⟩) ∈ J := Ideal.mem_map_of_mem g (hf ⟨x, hx⟩)
    rw [hc, Ideal.mem_span_singleton] at hfx
    obtain ⟨d, hd⟩ := hfx
    have he := congrArg g (hq ⟨x, hx⟩)
    simp only [map_mul] at he
    change g b * g x = g a * g (f ⟨x, hx⟩) at he
    rw [hd, ← mul_assoc] at he
    change g x ∈ Ideal.span {g a * c}
    rw [Ideal.mem_span_singleton, ← hbu.dvd_mul_left]
    exact ⟨d, he⟩
  have hcJ : c ∈ J := hc.symm ▸ Ideal.mem_span_singleton_self c
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (hle hcJ)
  apply ha.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨d, mul_left_cancel₀ hc0 ?_⟩
  linear_combination -hd

/-- It suffices to rule out nonzero ideals equal to their product with the maximal ideal in
normal local J-2 Japanese domains. -/
theorem of_normal_local [IsDomain A] (hJ : IsJ2 A) (hJap : P138.IsJapanese A)
    (hloc : ∀ (B : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsLocalRing B],
      IsJ2 B → P138.IsJapanese B → ∀ I : Ideal B, maximalIdeal B * I = I → I = ⊥) :
    P_176.left A := by
  let K := FractionRing A
  let S := ↥(integralClosure A K)
  let : Module.Finite A S := hJap K inferInstance
  let : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let : TauCeti.Ring.IsJapanese A := (P139.isJapanese_iff A).mp hJap
  let : TauCeti.Ring.IsJapanese S := TauCeti.Ring.IsJapanese.of_finite A S
  have hJS : IsJ2 S := hJ.of_finiteType inferInstance
  suffices hs : P_176.left S by
    refine P_176_of_forall_exists_maximal_mul_ne fun I hI => ?_
    let f := algebraMap A S
    obtain ⟨M, hM, hne, hmax⟩ := hs (I.map f)
      (map_ne_bot_of_injective f (FaithfulSMul.algebraMap_injective A S) hI)
    obtain ⟨n, hn, hnM⟩ := isMaximal_colon_of_maximal_subideal hM hne hmax
    let m := n.comap f
    let : n.IsMaximal := hn
    have hm : m.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal n
    refine ⟨m, hm, fun hmi => hne (le_antisymm hM ?_)⟩
    have hprod : n * I.map f ≤ M := Ideal.mul_le.mpr hnM
    calc
      I.map f = (m * I).map f := by rw [hmi]
      _ = m.map f * I.map f := Ideal.map_mul _ _ _
      _ ≤ n * I.map f := Ideal.mul_mono Ideal.map_comap_le le_rfl
      _ ≤ M := hprod
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let : m.IsPrime := hm.isPrime
  let B := Localization.AtPrime m
  have hJB : IsJ2 B := hJS.of_isLocalization m.primeCompl B
  have hJapB : P138.IsJapanese B :=
    (P139.isJapanese_iff B).mpr (TauCeti.Ring.isJapanese_of_isLocalization m.primeCompl B)
  let : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_isLocalization B m.primeCompl m.primeCompl_le_nonZeroDivisors
  refine P_176_of_isDomain_of_localization m ?_
  refine P_176_of_forall_exists_maximal_mul_ne fun I hI =>
    ⟨maximalIdeal B, maximalIdeal.isMaximal B, fun h => hI (hloc B hJB hJapB I h)⟩

private theorem coverCertificate_of_pencilOrder [IsDomain A] [IsIntegrallyClosed A]
    {T : Type u} [CommRing T] [IsDomain T] [IsLocalRing T] [Algebra A T]
    (hKrull : IsKrullDomainPred A) (q : Ideal A) [q.IsPrime] (cuts : List A) (y : A)
    (hy : Ideal.Quotient.mk q y ≠ 0)
    (hsep : ∀ b : A ⧸ q, (∀ n : ℕ, (Ideal.Quotient.mk q y) ^ n ∣ b) → b = 0)
    (hT : IsKrullDomainPred T) (hcenter : (maximalIdeal T).comap (algebraMap A T) = q)
    (hcutL : Ideal.ofList cuts ≤ RingHom.ker (algebraMap A T))
    {n : ℕ} (P : SquarefreePencil (algebraMap A T) (dividedPowerIdeal (Ideal.ofList cuts) y) n)
    (hn : cuts.length < n) (hnOdd : Odd n) (hnT : IsUnit (n : T))
    (ε : A) (c : LaurentPolynomial A)
    (c₀ : c ∈ J2JapaneseSection.supported A (Set.Ici 0))
    (c₁ : c ∈ J2JapaneseSection.supported A (Set.Iic 3))
    (hcutT : ∀ i : Fin cuts.length, algebraMap A T cuts[i] = 0)
    (hcase : (IsUnit (2 : T) ∧ ε = 0 ∧ c = (Polynomial.X ^ 3 - Polynomial.X : A[X]).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c = (Polynomial.X ^ 3 : A[X]).toLaurent)) :
    let F := FractionRing T
    let φ := algebraMap A F
    let r := RingHom.ker φ
    letI : r.IsPrime := RingHom.ker_isPrime φ
    let R := Localization.AtPrime r
    let s := J2JapaneseSection.pencilSection ε c c₀ c₁ cuts P.a P.b hn
    let U := (s.map (algebraMap A R)).Sections
    let G := (s.map (algebraMap A (FractionRing A))).Sections
    Module.Finite R U → Algebra.Etale R U → Module.Finite (FractionRing A) G → IsReduced G →
      Nonempty (CoverCertificate A) := by
  intro F φ r R s U G hFin hEtale hGenericFin hGenericReduced
  let : r.IsPrime := RingHom.ker_isPrime φ
  let L := Ideal.ofList cuts
  let B : Type u := U
  let ringB : CommRing B := (inferInstance : CommRing U)
  let algRB : Algebra R B := (inferInstance : Algebra R U)
  let algAB : Algebra A B := Algebra.compHom B (algebraMap A R)
  let tower := @IsScalarTower.of_algebraMap_eq' A R B _ _ _ _ algRB algAB rfl
  have hprojection := @SquarefreePencil.exists_projection_at_kernel A T _ _ _ _ _ _
    (dividedPowerIdeal (Ideal.ofList cuts) y) n P hKrull hT hnOdd hnT
    ε c c₀ c₁ cuts hn hcutT hcase hGenericFin hGenericReduced
  obtain ⟨project, lifts⟩ := hprojection
  let f1 := @coverCertificateOfEtaleOrder A _ _ _ T B _ _ _ _ ringB algAB
    q r L _ _ algRB tower
  let f2 := @f1 hEtale hFin
  let f3 := f2 hT hcenter y P.a P.b hy hsep hcutL P.a_mem P.b_mem P.a_ne P.disjoint
  refine ⟨?_⟩
  exact_local_application f3 project lifts

/-- Package the finite étale order and relation lifts for a chosen pencil. -/
private theorem exists_coverCertificate_of_pencil [IsDomain A] [IsIntegrallyClosed A]
    {T : Type u} [CommRing T] [IsDomain T] [IsLocalRing T] [Algebra A T]
    (hKrull : IsKrullDomainPred A) (q : Ideal A) [q.IsPrime] (cuts : List A) (y : A)
    (hy : Ideal.Quotient.mk q y ≠ 0)
    (hsep : ∀ b : A ⧸ q, (∀ n : ℕ, (Ideal.Quotient.mk q y) ^ n ∣ b) → b = 0)
    (hT : IsKrullDomainPred T) (hcenter : (maximalIdeal T).comap (algebraMap A T) = q)
    (hcutL : Ideal.ofList cuts ≤ RingHom.ker (algebraMap A T))
    {n : ℕ} (P : SquarefreePencil (algebraMap A T) (dividedPowerIdeal (Ideal.ofList cuts) y) n)
    (hn : cuts.length < n) (hn₂ : 2 ≤ n) (hnOdd : Odd n) (hnT : IsUnit (n : T)) :
    Nonempty (CoverCertificate A) := by
  classical
  let L := Ideal.ofList cuts
  let F := FractionRing T
  let φ := algebraMap A F
  have hφ (x : A) : φ x = algebraMap T F (algebraMap A T x) := rfl
  have hb : φ P.b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T F)).mpr P.b_ne
  have hcutT (i : Fin cuts.length) : algebraMap A T cuts[i] = 0 := by
    have hm : cuts[i] ∈ L := by
      change cuts[i] ∈ Ideal.ofList cuts
      rw [Ideal.ofList_eq_span_range_getElem]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact RingHom.mem_ker.mp (hcutL hm)
  have hcut (i : Fin cuts.length) : φ cuts[i] = 0 := by
    rw [hφ, hcutT, map_zero]
  let ε : A := if IsUnit (2 : T) then 0 else 1
  let c : A[X] := if IsUnit (2 : T) then Polynomial.X ^ 3 - Polynomial.X else Polynomial.X ^ 3
  have hc : c.natDegree ≤ 3 := by
    by_cases h : IsUnit (2 : T)
    · rw [show c = Polynomial.X ^ 3 - Polynomial.X by simp [c, h]]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_pow])
    · simp [c, h, Polynomial.natDegree_pow]
  have hF : Algebra.Etale F (J2JapaneseSection.PolynomialSection (φ ε) (c.map φ)
      (Polynomial.C (φ P.a) - Polynomial.C (φ P.b) * Polynomial.X ^ n) 0) := by
    by_cases h : IsUnit (2 : T)
    · rw [show ε = 0 from ite_eq_left h,
        show c = Polynomial.X ^ 3 - Polynomial.X from ite_eq_left h,
        map_zero, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, hφ P.a, hφ P.b]
      exact J2JapaneseSection.SquarefreePencil.etale_odd P hnOdd hnT h
    · rw [show ε = 1 from ite_eq_right h,
        show c = Polynomial.X ^ 3 from ite_eq_right h,
        map_one, Polynomial.map_pow, Polynomial.map_X, hφ P.a, hφ P.b]
      exact J2JapaneseSection.SquarefreePencil.etale_even P hnOdd hnT h
  let r := RingHom.ker φ
  let : r.IsPrime := RingHom.ker_isPrime φ
  let R := Localization.AtPrime r
  let s := J2JapaneseSection.pencilSection ε c.toLaurent
    (J2JapaneseSection.toLaurent_nonneg c) (J2JapaneseSection.toLaurent_degree hc) cuts P.a P.b hn
  let U := (s.map (algebraMap A R)).Sections
  let : Algebra A U := Algebra.compHom U (algebraMap A R)
  let : IsScalarTower A R U := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨hFin, hEtale⟩ :=
    J2JapaneseSection.finite_etale_pencil_at_ker φ ε c hc cuts P.a P.b hn hn₂ hb hcut hF
  let : Module.Finite R U := hFin
  let : Algebra.Etale R U := hEtale
  have hb₀ : P.b ≠ 0 := fun h => P.b_ne (by rw [h, map_zero])
  have hbR : algebraMap A R P.b ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective R r.primeCompl_le_nonZeroDivisors)).mpr hb₀
  have hbK : algebraMap A (FractionRing A) P.b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr hb₀
  obtain ⟨hGenericFin, hGenericReduced⟩ :=
    J2JapaneseSection.finite_reduced_pencil_generic
      (R := R) (K := FractionRing A) ε c.toLaurent
      (J2JapaneseSection.toLaurent_nonneg c) (J2JapaneseSection.toLaurent_degree hc)
      cuts P.a P.b hn hbR hbK hFin hEtale
  have hcase : (IsUnit (2 : T) ∧ ε = 0 ∧ c.toLaurent =
      (Polynomial.X ^ 3 - Polynomial.X : A[X]).toLaurent) ∨
      (¬ IsUnit (2 : T) ∧ ε = 1 ∧ c.toLaurent = (Polynomial.X ^ 3 : A[X]).toLaurent) := by
    by_cases h : IsUnit (2 : T)
    · exact Or.inl ⟨h, ite_eq_left h, congrArg _ (ite_eq_left h)⟩
    · exact Or.inr ⟨h, ite_eq_right h, congrArg _ (ite_eq_right h)⟩
  exact coverCertificate_of_pencilOrder hKrull q cuts y hy hsep hT hcenter hcutL
    P hn hnOdd hnT ε c.toLaurent (J2JapaneseSection.toLaurent_nonneg c)
    (J2JapaneseSection.toLaurent_degree hc) hcutT hcase hFin hEtale hGenericFin hGenericReduced

/-- A finite cover specialized to the transverse surface produces the
relations needed for the unbounded inverse-powers argument. -/
private theorem exists_coverCertificate_of_surface [IsDomain A] [IsIntegrallyClosed A]
    [IsLocalRing A] (hKrull : IsKrullDomainPred A) (q : Ideal A) [q.IsPrime] (cuts : List A) (y : A)
    (hym : y ∈ maximalIdeal A)
    (hy : Ideal.Quotient.mk q y ≠ 0)
    (hsep : ∀ b : A ⧸ q, (∀ n : ℕ, (Ideal.Quotient.mk q y) ^ n ∣ b) → b = 0)
    (S : TransverseDomain q (Ideal.ofList cuts) (dividedPowerIdeal (Ideal.ofList cuts) y)) :
    Nonempty (CoverCertificate A) := by
  classical
  let J := dividedPowerIdeal (Ideal.ofList cuts) y
  obtain ⟨N⟩ := exists_surfacePencilInput S
  let T := N.T
  let := N.commT
  let := N.domT
  let := N.localT
  let := N.normalT
  let : Algebra A T := N.f.toAlgebra
  have hdim : 1 < ringKrullDim T := by rw [N.dimT]; norm_num
  have hyq : y ∉ q := fun h => hy (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hyPow := injective_residue_pow N.f q N.center hyq hym
  obtain ⟨n, hn, hn₂, hnOdd, hnT⟩ := J2JapaneseSection.exists_pencil_degree T cuts.length
  obtain ⟨z, hz⟩ := N.exists_nonzero
  obtain ⟨P⟩ := exists_squarefreePencil N.f N.krull hdim J N.ideal_primary n N.derivation hz hyPow
  exact exists_coverCertificate_of_pencil hKrull q cuts y hy hsep N.krull N.center
    N.cut_zero P hn hn₂ hnOdd hnT

/-- The formal-curve and transverse-surface construction gives a finite cover with prescribed
denominators whenever a normal local J-2 domain has a nonzero ideal divisible by the maximal
ideal and lying in no height-one prime. -/
private theorem exists_coverCertificate [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    (hJ : IsJ2 A) (hKrull : IsKrullDomainPred A)
    (hfg : (maximalIdeal A).FG) [IsNoetherianRing (AdicCompletion (maximalIdeal A) A)]
    (J : Ideal A) (hJ0 : J ≠ ⊥) (hpower : J ≤ ⨅ n : ℕ, maximalIdeal A ^ n)
    (hheight : ∀ P : KrullSections.HeightOne A, ¬ J ≤ P.val) :
    Nonempty (CoverCertificate A) := by
  let m := maximalIdeal A
  have hJm : J ≤ m := by simpa only [pow_one] using hpower.trans (iInf_le _ 1)
  have hm0 : m ≠ ⊥ := fun h => hJ0 (eq_bot_iff.mpr (h ▸ hJm))
  have hm1 : m.height ≠ 1 := fun h => hheight ⟨m, (maximalIdeal.isMaximal A).isPrime, h⟩ hJm
  have hd := one_lt_completion_dim hKrull hfg hm0 hm1
  let C := AdicCompletion m A
  let : IsLocalRing C := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl hfg
  let f := algebraMap A C
  obtain ⟨P', hP'min, hP'dim, hJP, hPm, hPmin⟩ :=
    exists_minimal_contraction_of_full_dim hfg hd hpower
  let P := P'.comap f
  let : P'.IsPrime := hP'min.isPrime
  let : P.IsPrime := Ideal.IsPrime.comap f
  have hP0 : P ≠ ⊥ := fun h => hJ0 (eq_bot_iff.mpr (h ▸ hJP))
  have hP1 : P.height ≠ 1 := fun h => hheight ⟨P, inferInstance, h⟩ hJP
  have he := one_lt_atPrime_completion_dim hJ P hP0 hP1
  let S₀ : Set (Ideal C) := {Q | Q ∈ minimalPrimes C ∧ ringKrullDim (C ⧸ Q) = ringKrullDim C}
  let S : Set (Ideal A) := (fun Q : Ideal C => Q.comap f) '' S₀
  have hS₀ : S₀ ⊆ minimalPrimes C := fun _ h => h.1
  have hS : S.Finite := ((minimalPrimes.finite_of_isNoetherianRing C).subset hS₀).image _
  obtain ⟨s, hsP, hs⟩ := exists_distinguishing_element P hS (by
    rintro Q ⟨Q', hQ', rfl⟩ hle
    exact hPmin Q' hQ'.1 hQ'.2 hle)
  let H := Ideal.span {f s} * P.map f
  have hH (Q : Ideal C) (hQ : Q ∈ S₀) : H ≤ Q := by
    by_cases h : Q.comap f = P
    · exact Ideal.mul_le_right.trans (Ideal.map_le_iff_le_comap.mpr h.ge)
    · apply Ideal.mul_le_left.trans
      exact (Ideal.span_singleton_le_iff_mem Q).mpr
        (hs (Q.comap f) ⟨Q, hQ, rfl⟩ h)
  obtain ⟨t, htop⟩ := exists_pow_map_eq_bot_at_minimalPrimes H hS₀ hH
  obtain ⟨u, hum, huP⟩ := Set.not_subset.mp hPm.not_ge
  obtain ⟨g, hgP, hregular⟩ := J2Noetherian.exists_regular_nbhd hJ P P le_rfl
    (fun p hp => ⟨1, Ideal.IsPrime.ne_top' ∘ (Ideal.eq_top_iff_one P).mpr, by simpa using hp⟩)
  obtain ⟨h, hhP, hcone⟩ := exists_finiteType_normalCone hJ P
  let k := u * g * s * h
  have hkP : k ∉ P := P.primeCompl.mul_mem
    (P.primeCompl.mul_mem (P.primeCompl.mul_mem huP hgP) hsP) hhP
  let B := Localization.Away k
  let Q := P.map (algebraMap A B)
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers k) B P
    inferInstance (Set.disjoint_left.mpr fun x hx hxP => by
      obtain ⟨n, rfl⟩ := hx
      exact hkP (Ideal.IsPrime.mem_of_pow_mem inferInstance n hxP))
  obtain ⟨hN, hFT⟩ := hcone (u * g * s)
  let : Algebra.FiniteType (B ⧸ Q) Q.AssociatedGraded := hFT
  obtain ⟨w, hw, hfree⟩ := exists_basicOpen_free_normalCone Q
  let U := B ⧸ Q
  let π := Ideal.Quotient.mk Q
  let gU := π.comp (algebraMap A B)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨⟨a, v⟩, hav⟩ := IsLocalization.surj (Submonoid.powers k) b
  have haEq : w * π (algebraMap A B v.val) = gU a := by
    rw [← hb, ← map_mul, hav]
    rfl
  have hvUnit : IsUnit (π (algebraMap A B v.val)) :=
    (IsLocalization.map_units B v).map π
  have hkUnit : IsUnit (gU k) :=
    (IsLocalization.Away.algebraMap_isUnit (S := B) k).map π
  have haU : gU a ≠ 0 := by
    rw [← haEq]
    exact mul_ne_zero hw hvUnit.ne_zero
  have haP : a ∉ P := fun ha => haU (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ ha))
  let z := k * a
  have hzP : z ∉ P := P.primeCompl.mul_mem hkP haP
  have hf : m.map f = maximalIdeal C :=
    (TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl hfg).symm
  obtain ⟨d₀, hd₀⟩ := Module.exists_supportDim_eq_natCast (R := C) (M := C)
  rw [Module.supportDim_self_eq_ringKrullDim] at hd₀
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, d₀ = d + 1 := by
    cases d₀ with
    | zero =>
      rw [hd₀, Nat.cast_zero] at hd
      exact (not_lt_of_ge (show (0 : WithBot ℕ∞) ≤ 1 by decide) hd).elim
    | succ d => exact ⟨d, rfl⟩
  have hAnn : ringKrullDim (C ⧸ (H ^ t).annihilator) ≤ d :=
    dim_annihilator_of_vanish_top (H ^ t) d hd₀ fun p hp hpd hp' => htop p ⟨hp, hpd⟩ hp'
  obtain ⟨c⟩ := exists_formalCurveCut f hf gU P' (H ^ t).annihilator
    (z₀ := k) (by exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hum))) hkUnit hzP d hd₀ hP'dim hAnn
  let q := c.curve.asIdeal.comap f
  let : q.IsPrime := c.curve.isPrime.comap f
  let L := Ideal.ofList c.cuts
  let J' := dividedPowerIdeal L c.y
  have hyq : c.y ∉ q := c.avoid_parameter
  have hzq : z ∉ q := c.avoid_open
  have hkq : k ∉ q := fun hmem => hzq (q.mul_mem_right a hmem)
  have haq : a ∉ q := fun hmem => hzq (q.mul_mem_left k hmem)
  have hPq : P ≤ q := Ideal.comap_mono (le_sup_left.trans c.curve_le)
  obtain ⟨hy, hsep⟩ := c.contracted_separated_powers hf
  have hLq : L ≤ q := Ideal.map_le_iff_le_comap.mp (le_sup_right.trans c.curve_le)
  have hJ'q : J' ≤ q := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hsep
    intro n
    simpa only [map_pow, Ideal.Quotient.factor_mk] using map_dvd (Ideal.Quotient.factor hLq)
      ((mem_dividedPowerIdeal_iff.mp hx) n)
  have hHmap : ((Ideal.span {s} * P) ^ t).map f = H ^ t := by
    rw [Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  have hSupport : ringKrullDim (C ⧸ ((((Ideal.span {s} * P) ^ t).map f).annihilator ⊔
      L.map f)) ≤ 0 := by
    rw [hHmap]
    exact c.dim_support_cut
  obtain ⟨l, hl⟩ := exists_mul_le_dividedPowerIdeal_of_dim c.y_mem hfg
    ((Ideal.span {s} * P) ^ t) L hSupport c.dim_final_cut
  let V := Localization.AtPrime q
  let fV := algebraMap A V
  have hsQ : s ∉ q := fun hsq => hkq
    (q.mul_mem_right h (q.mul_mem_left (u * g) hsq))
  have hsUnit : IsUnit (fV s) := (IsLocalization.AtPrime.isUnit_to_map_iff V q s).mpr hsQ
  have hyUnit : IsUnit (fV c.y) := (IsLocalization.AtPrime.isUnit_to_map_iff V q c.y).mpr hyq
  have hPpow : (P ^ t).map fV ≤ J'.map fV := by
    have h := Ideal.map_mono (f := fV) hl
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton, map_pow,
      Ideal.span_singleton_eq_top.mpr (hyUnit.pow l), Ideal.span_singleton_eq_top.mpr hsUnit,
      Ideal.top_mul, Ideal.top_mul, ← Ideal.map_pow] at h
    exact h
  have hdisj : Disjoint (Submonoid.powers k : Set A) (q : Set A) := Set.disjoint_left.mpr
    fun x hx hxq => by
      obtain ⟨n, rfl⟩ := hx
      exact hkq (Ideal.IsPrime.mem_of_pow_mem inferInstance n hxq)
  let qB := q.map (algebraMap A B)
  let : qB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers k)
    B q inferInstance hdisj
  have hQqB : Q ≤ qB := Ideal.map_mono hPq
  let r : PrimeSpectrum U := ⟨qB.map π, Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
  have hrUnder : r.asIdeal.comap gU = q := by
    change ((qB.map π).comap π).comap (algebraMap A B) = q
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hQqB]
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers k) B inferInstance hdisj
  have hwr : w ∉ r.asIdeal := fun hmm =>
    have hmem : gU a ∈ r.asIdeal := haEq ▸ r.asIdeal.mul_mem_right _ hmm
    haq (hrUnder ▸ (show a ∈ r.asIdeal.comap gU from hmem))
  have hgreg : g ∉ q := fun hmem => hkq
    (q.mul_mem_right h (q.mul_mem_right s (q.mul_mem_left u hmem)))
  have hqReg : (⟨q.map (Ideal.Quotient.mk P),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rwa [Ideal.mk_ker])⟩ : PrimeSpectrum (A ⧸ P)) ∈ regularLocus (A ⧸ P) := by
    apply hregular
    intro hgq
    have hqBack : (q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = q := by
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.mpr hPq]
    exact hgreg (hqBack ▸ hgq)
  obtain ⟨S⟩ := exists_transverseDomain hJ P q hPq c.cuts hLq hkq he hqReg r
    hrUnder hN hFT (hfree r hwr) c.regular
  exact exists_coverCertificate_of_surface hKrull q c.cuts c.y c.y_mem hy hsep
    (S.of_containingPower hPpow hJ'q)

/-- The local obstruction in the proof of semi-Noetherianity. -/
private theorem eq_bot_of_mul_eq [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    (hJ : IsJ2 A) (hJap : P138.IsJapanese A) (I : Ideal A)
    (hI : maximalIdeal A * I = I) : I = ⊥ := by
  by_contra hI0
  obtain ⟨J, hJmul, hJgreatest⟩ := exists_greatest_mul_eq (A := A)
  have hJ0 : J ≠ ⊥ := fun h => hI0 (eq_bot_iff.mpr (h ▸ hJgreatest I hI))
  have hKrull := J2Krull.isKrullDomainPred hJ
  have hheight := not_le_heightOne_of_greatest_mul_eq hKrull hJmul hJgreatest hJ0
  have hfg := NotJ2.fg_maximalIdeal_of_isJ2 hJ
  let := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hfg
  have hcompletion := le_iInf_pow_of_mul_eq hJmul
  obtain ⟨C⟩ := exists_coverCertificate hJ hKrull hfg J hJ0 hcompletion hheight
  exact C.not_japanese hJap

end J2JapaneseSemiNoetherian

/-- A J-2 Japanese domain is left semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_102172 {R : Type u} [Ring R] : P_134 R ∧ P_138 R → P_176.left R := by
  rintro ⟨⟨hc, hJ⟩, ⟨_, hdom, hJap⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hdom
  exact J2JapaneseSemiNoetherian.of_normal_local hJ hJap
    fun _ _ _ _ _ hJ' hJap' _ hI => J2JapaneseSemiNoetherian.eq_bot_of_mul_eq hJ' hJap' _ hI

/-- The right-handed conclusion follows by commutativity. -/
theorem T_102172_right {R : Type u} [Ring R] : P_134 R ∧ P_138 R → P_176.right R :=
  fun h => RingProperty.right_of_isMulCommutative h.1.1 (T_102172 h)

end DartLean
