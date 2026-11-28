module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_139.Def
public import DartLean.Slop.RingTheorems.T_101415
public import DartLean.Slop.RingTheorems.T_101512.KrullSections
public import Mathlib.RingTheory.Finiteness.Quotient

@[expose] public section

/-! # A reduced universally Japanese J-2 ring is Noetherian

Induct on the primes of the base. The normalization of each prime quotient is finite and
is a Krull domain. Its height-one sections are finite over strictly larger prime quotients,
so the Krull filtration makes its nonzero principal quotients Noetherian over the base.
Clearing a common denominator descends Noetherianness to the original prime quotient.
Finally, the reduction embeds into the product of the finitely many minimal-prime quotients.

The filtration uses the intersection description of a Krull domain. No published
source for the full implication is known.
-/

namespace DartLean.J2Japanese

private theorem noetherian_of_surjective_scalars {A C M : Type*} [CommRing A] [CommRing C]
    [Algebra A C] [AddCommGroup M] [Module A M] [Module C M] [IsScalarTower A C M]
    (hs : Function.Surjective (algebraMap A C)) [IsNoetherian C M] : IsNoetherian A M := by
  refine ⟨fun N => ?_⟩
  let P : Submodule C M :=
    { toAddSubmonoid := N.toAddSubmonoid
      smul_mem' := fun c x hx => by
        obtain ⟨a, rfl⟩ := hs c
        rw [algebraMap_smul]
        exact N.smul_mem a hx }
  exact (IsNoetherian.noetherian P).restrictScalars_of_surjective hs

private theorem exists_denominator {C : Type*} [CommRing C] [IsDomain C]
    [Module.Finite C (integralClosure C (FractionRing C))] :
    ∃ d : C, d ≠ 0 ∧ ∀ x : integralClosure C (FractionRing C),
      ∃ a : C, algebraMap C (FractionRing C) a = d • (x : FractionRing C) := by
  let K := FractionRing C
  let B := integralClosure C K
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := C) (M := B))
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors C) s
    (fun x : B => (x : K))
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, fun x => ?_⟩
  let f : B →ₗ[C] K := (Algebra.lmul C K (algebraMap C K d)).comp B.val.toLinearMap
  let g := (Algebra.ofId C K).toLinearMap
  have ht : Submodule.span C (s : Set B) ≤ g.range.comap f :=
    Submodule.span_le.mpr fun y hy => by
      change ∃ r : C, algebraMap C K r = algebraMap C K d * (y : K)
      obtain ⟨r, hr⟩ := hd y hy
      exact ⟨r, by simpa only [Algebra.smul_def] using hr⟩
  obtain ⟨r, hr⟩ := ht (hs.symm ▸ Submodule.mem_top (x := x))
  refine ⟨r, ?_⟩
  change algebraMap C K r = algebraMap C K d * (x : K) at hr
  simpa only [Algebra.smul_def] using hr

private theorem noetherian_of_normalization_quotients {C : Type*} [CommRing C] [IsDomain C]
    [Module.Finite C (integralClosure C (FractionRing C))]
    (h : ∀ c : integralClosure C (FractionRing C), c ≠ 0 →
      IsNoetherian C ((integralClosure C (FractionRing C)) ⧸ (Ideal.span {c}).restrictScalars C)) :
    IsNoetherianRing C := by
  let K := FractionRing C
  let B := integralClosure C K
  obtain ⟨d, hd, hex⟩ := exists_denominator (C := C)
  have : IsNoetherian C B := by
    refine ⟨fun N => ?_⟩
    by_cases hN : N = ⊥
    · rw [hN]
      exact Submodule.fg_bot
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨a, ha⟩ := hex x
    let c : B := algebraMap C B a
    have hc : c ≠ 0 := by
      intro he
      have hxa : algebraMap C K a = 0 := by
        rw [IsScalarTower.algebraMap_apply C B K, show algebraMap C B a = 0 from he, map_zero]
      rw [hxa, Algebra.smul_def] at ha
      exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective C K)).2 hd)
        (fun hx' => hx0 (Subtype.ext hx'))) ha.symm
    let I : Ideal B := Ideal.span {c}
    have hIN : I.restrictScalars C ≤ N := by
      intro z hz
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (show z ∈ I from hz)
      obtain ⟨b, hb⟩ := hex y
      have hzy : z = b • x := by
        apply Subtype.ext
        change algebraMap B K z = algebraMap B K (b • x)
        rw [hy, show b • x = algebraMap C B b * x from Algebra.smul_def b x,
          map_mul, map_mul]
        rw [show (algebraMap B K) c = algebraMap C K a from
          (IsScalarTower.algebraMap_apply C B K a).symm,
          ← IsScalarTower.algebraMap_apply C B K]
        change algebraMap C K a * (y : K) = algebraMap C K b * (x : K)
        rw [ha, hb, Algebra.smul_def, Algebra.smul_def]
        ring
      exact hzy.symm ▸ N.smul_mem b hx
    let : IsNoetherian C (B ⧸ I.restrictScalars C) := h c hc
    let f := (I.restrictScalars C).mkQ
    have hk : N ⊓ f.ker = I.restrictScalars C := by
      rw [Submodule.ker_mkQ, inf_eq_right.mpr hIN]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_
    rw [hk]
    exact (Submodule.fg_span_singleton c).restrictScalars
  exact isNoetherian_of_injective (Algebra.ofId C B).toLinearMap
    (fun _ _ h => IsFractionRing.injective C K (congrArg (algebraMap B K) h))

universe u

variable {R : Type u} [CommRing R]

private theorem noetherian_prime_quotient (hJ : IsJ2 R)
    (hFin : ∀ (p : Ideal R) [p.IsPrime],
      Module.Finite (R ⧸ p) (integralClosure (R ⧸ p) (FractionRing (R ⧸ p))))
    (p : {P : Ideal R // P.IsPrime}) :
    IsNoetherianRing (R ⧸ p.val) := by
  let := J2Krull.wf_primes hJ
  induction p using WellFoundedGT.induction with
  | ind p ih =>
    let : p.val.IsPrime := p.property
    let C := R ⧸ p.val
    let K := FractionRing C
    let B := integralClosure C K
    let : Module.Finite C B := hFin p.val
    let : Algebra R B := ((algebraMap C B).comp (algebraMap R C)).toAlgebra
    let : IsScalarTower R C B := IsScalarTower.of_algebraMap_eq' rfl
    let : Module.Finite R B := Module.Finite.trans C B
    have hJB : IsJ2 B := hJ.of_finiteType (A := B) inferInstance
    refine noetherian_of_normalization_quotients (C := C) fun c hc => ?_
    have hsection (Q : Ideal B) (hQ : Q.IsPrime) (hheight : Q.height = 1) :
        IsNoetherian R (B ⧸ Q) := by
      let : Q.IsPrime := hQ
      let q := Q.under R
      let : q.IsPrime := Ideal.comap_isPrime _ _
      have hlt : p.val < q := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          change (algebraMap C B) (Ideal.Quotient.mk p.val x) ∈ Q
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
          exact Q.zero_mem
        · intro hEq
          have hQ0 : Q ≠ ⊥ := fun h => by
            have hz := Ideal.height_eq_zero_iff_eq_bot.mpr h
            rw [hheight] at hz
            exact one_ne_zero hz
          obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ0
          obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors C) (x : K)
          have hm : algebraMap C B a ∈ Q := by
            have he : x * algebraMap C B s = algebraMap C B a := Subtype.ext hs
            rw [← he]
            exact Q.mul_mem_right _ hx
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective a
          have hrq : r ∈ q := by
            change algebraMap C B (Ideal.Quotient.mk p.val r) ∈ Q
            simpa only [hr] using hm
          have ha0 : a = 0 := by
            rw [← hr, Ideal.Quotient.eq_zero_iff_mem]
            exact hEq.symm ▸ hrq
          rw [ha0, map_zero] at hs
          exact (mul_ne_zero (fun h => hx0 (Subtype.ext h))
            ((map_ne_zero_iff _ (IsFractionRing.injective C K)).2
              (nonZeroDivisors.coe_ne_zero s))) hs
      let : IsNoetherianRing (R ⧸ q) := ih ⟨q, inferInstance⟩ hlt
      exact noetherian_of_surjective_scalars (C := R ⧸ q) Ideal.Quotient.mk_surjective
    let : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension (L := K) K
    let hn := KrullSections.noetherian_principal_quotient (A := R)
      (J2Krull.isKrullDomainPred hJB) hsection hc
    have hn' : IsNoetherian R (B ⧸ Ideal.span {c}) :=
      isNoetherian_of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv R _)
    have hn'' : IsNoetherian C (B ⧸ Ideal.span {c}) := isNoetherian_of_tower R hn'
    exact isNoetherian_of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv C _).symm

/-- The reduction of a J-2 ring with finite normalization of every prime quotient is Noetherian. -/
theorem noetherian_reduction (hJ : IsJ2 R)
    (hFin : ∀ (p : Ideal R) [p.IsPrime],
      Module.Finite (R ⧸ p) (integralClosure (R ⧸ p) (FractionRing (R ⧸ p)))) :
    IsNoetherianRing (R ⧸ nilradical R) := by
  classical
  let P := minimalPrimes R
  let : Finite P := (J2Krull.finite_minimalPrimes hJ ⊥).to_subtype
  let f : R →ₗ[R] ∀ p : P, R ⧸ p.val :=
    LinearMap.pi fun p => (Ideal.Quotient.mkₐ R p.val).toLinearMap
  have hker : f.ker = (nilradical R : Submodule R R) := by
    ext x
    rw [show f.ker = ⨅ p : P, (p.val : Submodule R R) by
      dsimp [f]
      rw [LinearMap.ker_pi]
      congr 1
      funext p
      exact Ideal.mk_ker, Submodule.mem_iInf]
    change (∀ p : P, x ∈ p.val) ↔ x ∈ nilradical R
    rw [show nilradical R = sInf (minimalPrimes R) from (Ideal.sInf_minimalPrimes (I := ⊥)).symm,
      Ideal.mem_sInf]
    exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.property⟩
  let : ∀ p : P, IsNoetherian R (R ⧸ p.val) := fun p => by
    let : IsNoetherianRing (R ⧸ p.val) := noetherian_prime_quotient hJ hFin ⟨p.val, p.property.isPrime⟩
    exact noetherian_of_surjective_scalars (C := R ⧸ p.val) Ideal.Quotient.mk_surjective
  let I := (nilradical R : Submodule R R)
  let g := I.liftQ f hker.ge
  have hn : IsNoetherian R (R ⧸ nilradical R) :=
    isNoetherian_of_injective g
      (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot I f hker.ge hker.le))
  exact isNoetherian_of_tower R hn

end DartLean.J2Japanese

namespace DartLean

@[dart_ring_theorem]
theorem T_101512 {R : Type u} [Ring R] : P_10 R ∧ P_134 R ∧ P_139 R → P_64.left R := by
  rintro ⟨hred, ⟨hcomm, hJ⟩, hJap⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsReduced R := hred
  have hn := J2Japanese.noetherian_reduction hJ (fun p hp => by
    let : p.IsPrime := hp
    let C := R ⧸ p
    exact hJap.2 C inferInstance inferInstance (FractionRing C) inferInstance)
  rw [nilradical_eq_zero] at hn
  let : IsNoetherianRing (R ⧸ (⊥ : Ideal R)) := hn
  let : IsNoetherianRing R :=
    isNoetherianRing_of_ringEquiv (R ⧸ (⊥ : Ideal R)) (RingEquiv.quotientBot R)
  exact this

end DartLean
