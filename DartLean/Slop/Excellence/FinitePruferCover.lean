module

public import DartLean.Slop.RingTheorems.T_100336.Main
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

/-!
# A Japanese domain whose normalization is a valuation ring is universally Japanese

Let `A` be a Japanese (N-2) domain whose integral closure `S` in its fraction field is a valuation
ring.  Then `A` is universally Japanese (`P_139`).

This is the valuation branch of `T_101935` (an N-2 maximal ring is universally Japanese).  No
linear compactness, locality or maximality is needed.

## Proof

* `S` is finite over `A` (N-2) and Japanese (`TauCeti.Ring.IsJapanese.of_finite`), and Prüfer, so
  it is universally Japanese: S. Lyu, *The Japanese and universally Japanese properties for
  valuation rings and Prüfer domains*, J. Algebra 688 (2026) 718–734, **Theorem 4**, and N-2
  passes to `S ⧸ 𝔮` by **Lemma 28** (both formalized in `T_100336`).
* Fix a prime `𝔭` of `A` and a prime `𝔮` of `S` over it.  Put `D = A ⧸ 𝔭`, `U = S ⧸ 𝔮` (a Japanese
  valuation ring, finite over `D`) and let `V` be the integral closure of `D` in `Frac D`.  Then
  `V` maps into `U`, `V = U ∩ Frac D`, so `V` is a valuation ring of `Frac D`.
* *Splitting* (`exists_retraction_of_isTorsionFree_quotient`): over a Prüfer domain a finite
  torsion-free module is projective, so a submodule with torsion-free quotient is a direct
  summand.  Since `U / V` is `V`-torsion-free, `V` is a `D`-linear quotient of `U`, so `V` is finite
  over `D`.
* *Japanese descent to a Prüfer base* (`isJapanese_of_finite_of_isPrufer`): if `V ⊆ U` is finite
  injective, `V` Prüfer and `U` Japanese, then `V` is Japanese.  For a finite extension `E` of
  `Frac V`, let `M` be a residue field of `Frac U ⊗ E`; the integral closure `C` of `V` in `M` is
  finite (it is the one of `U`), and the integral closure of `V` in `E` is `C ∩ E`, a summand of
  `C` because `C / (C ∩ E)` is torsion-free.  This is the "finite Prüfer cover" argument; compare
  R. Gilmer, *Multiplicative Ideal Theory*, Theorem 22.4, which is not needed here because `V` is
  visibly a valuation ring.
* By Lyu Theorem 4, `V` is universally Japanese.  For a finite-type domain `T ⊇ D`, the ring
  `T' = T[V] ⊆ Frac T` is finite over `T` and of finite type over `V`, so `T'` is N-1 and hence so
  is `T`.  `P139.isJapanese_of_forall_isN1_of_injective` turns this into the Japanese property.
-/

universe u

namespace DartLean

namespace FinitePruferCover

open scoped TensorProduct

/-- **Splitting over a Prüfer domain.**  If `M` is a finite module over a Prüfer domain and
`M ⧸ N` is torsion-free, then `N` is a direct summand of `M`: there is a linear retraction
`M → N`. -/
theorem exists_retraction_of_isTorsionFree_quotient {R M : Type*} [CommRing R] [IsDomain R]
    (hpr : ∀ I : Ideal R, I.FG → Module.Projective R I) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : Submodule R M) [Module.IsTorsionFree R (M ⧸ N)] :
    ∃ π : M →ₗ[R] N, ∀ n : N, π n = n := by
  have : Module.Projective R (M ⧸ N) := projective_of_isTorsionFree_of_isPrufer hpr (M ⧸ N)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  refine ⟨LinearMap.codRestrict N (LinearMap.id - s ∘ₗ N.mkQ) fun m => ?_, fun n => ?_⟩
  · have := congrArg (fun f => f (N.mkQ m)) hs
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, map_sub, this, sub_self]
  · ext
    simp [(Submodule.Quotient.mk_eq_zero N).mpr n.property]

/-- **Integral closure inside a bigger field, over a Prüfer domain.**  Let `V` be a Prüfer domain,
`E` an extension of `Frac V` and `e : E → M` a `V`-embedding into a field in which the integral
closure `C` of `V` is finite.  Then the integral closure of `V` in `E` is finite: it is `C ∩ E`,
and `C ⧸ (C ∩ E)` is torsion-free since `E` is a `Frac V`-subspace, so `C ∩ E` is a summand of `C`. -/
theorem finite_integralClosure_of_algHom {V E M : Type*} [CommRing V] [IsDomain V]
    (hpr : ∀ I : Ideal V, I.FG → Module.Projective V I) [Field E] [Algebra V E]
    [FaithfulSMul V E] [Field M] [Algebra V M] [Module.Finite V (integralClosure V M)]
    (e : E →ₐ[V] M) : Module.Finite V (integralClosure V E) := by
  have he : Function.Injective e := e.toRingHom.injective
  let C := integralClosure V M
  let N : Submodule V C := (LinearMap.range e.toLinearMap).comap C.val.toLinearMap
  have : Module.IsTorsionFree V (C ⧸ N) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hx => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective N x
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl rfl
    refine Or.inr ((Submodule.Quotient.mk_eq_zero N).mpr ?_)
    obtain ⟨y, hy⟩ := hx
    have ha' : algebraMap V E a ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective V E)).mpr ha
    refine ⟨y / algebraMap V E a, ?_⟩
    change e (y / algebraMap V E a) = (c : M)
    have hy' : e y = algebraMap V M a * c := by
      change e y = ((a • c : C) : M) at hy
      rw [hy, Subalgebra.coe_smul, Algebra.smul_def]
    rw [map_div₀, hy', e.commutes, mul_div_cancel_left₀]
    rw [← e.commutes]
    exact (map_ne_zero_iff _ he).mpr ha'
  obtain ⟨π, hπ⟩ := exists_retraction_of_isTorsionFree_quotient hpr N
  have : Module.Finite V N := Module.Finite.of_surjective π fun n => ⟨n, hπ n⟩
  let g : integralClosure V E →ₗ[V] N :=
    { toFun := fun x => ⟨⟨e x, x.property.map e⟩, ⟨x, rfl⟩⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by ext; simp }
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => Subtype.ext (he ?_), fun n => ?_⟩
    · exact congrArg (fun n : N => ((n : C) : M)) hxy
    · obtain ⟨y, hy⟩ := n.property
      have hyi : IsIntegral V (e y) := by
        change IsIntegral V (e.toLinearMap y); rw [hy]; exact (n : C).property
      exact ⟨⟨y, (isIntegral_algHom_iff e he).mp hyi⟩, Subtype.ext (Subtype.ext hy)⟩
  exact Module.Finite.equiv (LinearEquiv.ofBijective g hg).symm

/-- **Japanese descent to a Prüfer base.**  If `U` is a Japanese domain, finite over a Prüfer domain
`V ⊆ U`, then `V` is Japanese.

For a finite extension `E` of `Frac V`, let `M` be a residue field of `Frac U ⊗[Frac V] E`.  The
integral closure of `V` in `M` is that of `U`, hence finite over `U` and over `V`; conclude by
`finite_integralClosure_of_algHom`. -/
theorem isJapanese_of_finite_of_isPrufer {V U : Type u} [CommRing V] [IsDomain V] [CommRing U]
    [IsDomain U] [Algebra V U] [FaithfulSMul V U] [Module.Finite V U] (hpr : IsPrufer V)
    [TauCeti.Ring.IsJapanese U] : TauCeti.Ring.IsJapanese V := by
  refine TauCeti.Ring.IsJapanese.of_finite_integralClosure (FractionRing V) fun E _ _ _ _ _ => ?_
  have hVU : Function.Injective (algebraMap V U) := FaithfulSMul.algebraMap_injective V U
  have : FaithfulSMul V (FractionRing U) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq V U (FractionRing U)]
    exact (IsFractionRing.injective U (FractionRing U)).comp hVU
  let : Algebra (FractionRing V) (FractionRing U) := FractionRing.liftAlgebra V (FractionRing U)
  have : Nontrivial (FractionRing U ⊗[FractionRing V] E) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (FractionRing V)
      (FractionRing U) E (algebraMap (FractionRing V) (FractionRing U)).injective
      (algebraMap (FractionRing V) E).injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (FractionRing U ⊗[FractionRing V] E)
  let : Field ((FractionRing U ⊗[FractionRing V] E) ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite (FractionRing U) ((FractionRing U ⊗[FractionRing V] E) ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (FractionRing U) m).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Module.Finite U (integralClosure U ((FractionRing U ⊗[FractionRing V] E) ⧸ m)) :=
    TauCeti.Ring.IsJapanese.finite_integralClosure (R := U) (FractionRing U) _
  have : Module.Finite V (integralClosure V ((FractionRing U ⊗[FractionRing V] E) ⧸ m)) :=
    T100336.finite_integralClosure_of_finite_of_finite (A := V) (Q := U)
  have : FaithfulSMul V E := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq V (FractionRing V) E]
    exact (algebraMap (FractionRing V) E).injective.comp (IsFractionRing.injective V _)
  exact finite_integralClosure_of_algHom hpr
    (((Ideal.Quotient.mkₐ (FractionRing V) m).comp
      Algebra.TensorProduct.includeRight).restrictScalars V)

/-- **Finite-type algebras over a domain with a finite birational Prüfer N-2 overring are N-1.**
Let `V ⊆ Frac D` be a Prüfer N-2 overring of `D`, finite over `D`.  For a finite-type domain
`T ⊇ D`, the ring `T' = T[V] ⊆ Frac T` is finite over `T` and of finite type over `V`, so it is
N-1 by Lyu Theorem 4 (`T100336.isN1_of_finiteType_of_injective`); since `T ⊆ T' ⊆ Frac T` with
`T'` finite over `T`, `T` is N-1 too. -/
theorem isN1_of_finiteType_of_finite_prufer {D T : Type u} [CommRing D] [IsDomain D]
    (V : Subalgebra D (FractionRing D)) [Module.Finite D V] (hpr : IsPrufer V)
    (hJ : P138.IsJapanese V) [CommRing T] [IsDomain T] [Algebra D T]
    (hft : Algebra.FiniteType D T) (hinj : Function.Injective (algebraMap D T)) : IsN1 T := by
  have : FaithfulSMul D (FractionRing T) := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq D T (FractionRing T)]
    exact (IsFractionRing.injective T _).comp hinj
  let : Algebra (FractionRing D) (FractionRing T) := FractionRing.liftAlgebra D _
  let φ : V →ₐ[D] FractionRing T :=
    (IsScalarTower.toAlgHom D (FractionRing D) (FractionRing T)).comp V.val
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing D) (FractionRing T)).injective.comp Subtype.val_injective
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := D) (M := V)
  let T' : Subalgebra T (FractionRing T) := Algebra.adjoin T (φ '' s)
  have hint : ∀ v : V, IsIntegral T (φ v) := fun v =>
    ((Algebra.IsIntegral.isIntegral (R := D) v).map φ).tower_top
  have hφT' : ∀ v : V, φ v ∈ T' := by
    intro v
    have hv : v ∈ Submodule.span D (s : Set V) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact T'.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact T'.add_mem hx hy
    | smul a x _ hx =>
      rw [map_smul, ← algebraMap_smul T a]
      exact T'.smul_mem hx _
  have : Module.Finite T T' := Module.Finite.iff_fg.mpr
    (fg_adjoin_of_finite (s.finite_toSet.image _) (by rintro _ ⟨v, -, rfl⟩; exact hint v))
  let ψ : V →+* T' := (φ : V →+* FractionRing T).codRestrict T' hφT'
  let : Algebra V T' := ψ.toAlgebra
  have : IsScalarTower D V T' := IsScalarTower.of_algebraMap_eq fun d => Subtype.ext <| by
    change algebraMap D (FractionRing T) d = φ (algebraMap D V d)
    rw [φ.commutes]
  have hft' : Algebra.FiniteType V T' :=
    have : Algebra.FiniteType D T' := Algebra.FiniteType.trans hft inferInstance
    Algebra.FiniteType.of_restrictScalars_finiteType D V T'
  have hinj' : Function.Injective (algebraMap V T') := fun x y hxy =>
    hφ (congrArg Subtype.val hxy)
  have hN1' := (isN1_iff_tauCeti T').mp
    (T100336.isN1_of_finiteType_of_injective hpr hJ T' hft' hinj')
  have : IsFractionRing T' (FractionRing T) := IsFractionRing.of_field T' _ fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := T) z
    exact ⟨algebraMap T T' a, algebraMap T T' b, rfl⟩
  have : Module.Finite T (integralClosure T (FractionRing T)) :=
    T100336.finite_integralClosure_of_finite_of_finite (A := T) (Q := T')
  exact (isN1_iff_tauCeti T).mpr (TauCeti.Ring.IsN1.of_finite_integralClosure (FractionRing T))

/-- **The normalization of a domain under a Japanese valuation ring.**  Let `D ⊆ U` be a finite
injective extension with `U` a Japanese valuation ring.  Then the integral closure `V` of `D` in
`Frac D` is a valuation ring (`V = U ∩ Frac D`), finite over `D` (it is a `V`-summand of `U`, since
`U ⧸ V` is `V`-torsion-free) and Japanese (`isJapanese_of_finite_of_isPrufer`). -/
theorem exists_finite_prufer_of_valuationRing {D U : Type u} [CommRing D] [IsDomain D]
    [CommRing U] [IsDomain U] [ValuationRing U] [Algebra D U] [FaithfulSMul D U]
    [Module.Finite D U] (hJ : P138.IsJapanese U) :
    ∃ V : Subalgebra D (FractionRing D), Module.Finite D V ∧ IsPrufer V ∧ P138.IsJapanese V := by
  have hDU : Function.Injective (algebraMap D U) := FaithfulSMul.algebraMap_injective D U
  have : FaithfulSMul D (FractionRing U) := by
    rw [faithfulSMul_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq D U (FractionRing U)]
    exact (IsFractionRing.injective U (FractionRing U)).comp hDU
  let : Algebra (FractionRing D) (FractionRing U) := FractionRing.liftAlgebra D _
  let ι : FractionRing D →ₐ[D] FractionRing U :=
    IsScalarTower.toAlgHom D (FractionRing D) (FractionRing U)
  have hι : Function.Injective ι := (algebraMap (FractionRing D) (FractionRing U)).injective
  let V := integralClosure D (FractionRing D)
  have : IsIntegrallyClosed U := isIntegrallyClosed_of_isPrufer (isPrufer_of_valuationRing U)
  let g : V →ₐ[D] U := IsIntegralClosure.lift D U (FractionRing U)
  have hg : ∀ v : V, algebraMap U (FractionRing U) (g v) = ι v := fun v => by
    rw [IsIntegralClosure.algebraMap_lift D U (FractionRing U) v,
      IsScalarTower.algebraMap_apply V (FractionRing D) (FractionRing U)]
    rfl
  let : Algebra V U := g.toAlgebra
  have : IsScalarTower D V U := IsScalarTower.of_algebraMap_eq fun d => (g.commutes d).symm
  have hVU : Function.Injective (algebraMap V U) := fun x y hxy => Subtype.ext <| hι <| by
    rw [← hg, ← hg]; exact congrArg _ hxy
  have : Module.Finite V U := Module.Finite.of_restrictScalars_finite D V U
  -- `V` is a valuation ring: `V = U ∩ Frac D`.
  have : IsFractionRing V (FractionRing D) := IsFractionRing.of_field V _ fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    exact ⟨algebraMap D V a, algebraMap D V b, rfl⟩
  have hmem : ∀ x : FractionRing D, IsLocalization.IsInteger U (ι x) →
      IsLocalization.IsInteger V x := by
    rintro x ⟨u, hu⟩
    have hint : IsIntegral D x := by
      refine (isIntegral_algHom_iff ι hι).mp ?_
      rw [← hu]
      exact (Algebra.IsIntegral.isIntegral (R := D) u).map (IsScalarTower.toAlgHom D U _)
    exact ⟨⟨x, hint⟩, rfl⟩
  have : ValuationRing V := (ValuationRing.iff_isInteger_or_isInteger V (FractionRing D)).mpr
    fun x => by
      rcases (ValuationRing.iff_isInteger_or_isInteger U (FractionRing U)).mp inferInstance
        (ι x) with h | h
      · exact Or.inl (hmem x h)
      · rw [← map_inv₀] at h
        exact Or.inr (hmem _ h)
  have hprV : IsPrufer V := isPrufer_of_valuationRing V
  -- `V` is a `V`-summand of `U`, hence finite over `D`.
  let N : Submodule V U := LinearMap.range (Algebra.linearMap V U)
  have : Module.IsTorsionFree V (U ⧸ N) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hx => ?_
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective N x
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl rfl
    refine Or.inr ((Submodule.Quotient.mk_eq_zero N).mpr ?_)
    obtain ⟨w, hw⟩ := hx
    have hw' : algebraMap V U w = a • u := hw
    have ha' : (a : FractionRing D) ≠ 0 := fun h => ha (Subtype.ext h)
    have hu : algebraMap U (FractionRing U) u = ι ((w : FractionRing D) / a) := by
      have h1 : algebraMap U (FractionRing U) (g w) =
          algebraMap U (FractionRing U) (g a) * algebraMap U (FractionRing U) u := by
        change algebraMap U (FractionRing U) (algebraMap V U w) = _
        rw [hw', Algebra.smul_def, map_mul]; rfl
      rw [hg, hg] at h1
      rw [map_div₀, h1, mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hι).mpr ha')]
    obtain ⟨v, hv⟩ := hmem _ ⟨u, hu⟩
    refine ⟨v, IsFractionRing.injective U (FractionRing U) ?_⟩
    change algebraMap U (FractionRing U) (g v) = _
    rw [hg, hu]
    exact congrArg ι hv
  obtain ⟨π, hπ⟩ := exists_retraction_of_isTorsionFree_quotient hprV N
  let e := LinearEquiv.ofInjective (Algebra.linearMap V U) hVU
  have : Module.Finite D V := by
    refine Module.Finite.of_surjective ((e.symm.toLinearMap ∘ₗ π).restrictScalars D)
      fun v => ⟨algebraMap V U v, ?_⟩
    change e.symm (π (algebraMap V U v)) = v
    rw [hπ ⟨algebraMap V U v, v, rfl⟩, LinearEquiv.symm_apply_eq]
    rfl
  have : TauCeti.Ring.IsJapanese U := (P139.isJapanese_iff U).mp hJ
  have : FaithfulSMul V U := (faithfulSMul_iff_algebraMap_injective V U).mpr hVU
  exact ⟨V, inferInstance, hprV, (P139.isJapanese_iff V).mpr (isJapanese_of_finite_of_isPrufer (U := U) hprV)⟩

/-- **A Japanese domain whose normalization is a valuation ring is universally Japanese.**

For a finite-type domain `B` over `A` with kernel `𝔭`, pick a prime `𝔮` of the normalization `S`
over `𝔭`; `S ⧸ 𝔮` is a Japanese valuation ring (Lyu Lemma 28) finite over `A ⧸ 𝔭`, so
`exists_finite_prufer_of_valuationRing` gives a finite birational Prüfer N-2 overring `V` of
`A ⧸ 𝔭`, and `isN1_of_finiteType_of_finite_prufer` with
`P139.isJapanese_of_forall_isN1_of_injective` makes `B` Japanese. -/
theorem P_139_of_valuationRing_integralClosure {A : Type u} [CommRing A] [IsDomain A]
    (h138 : P_138 A) (hV : ValuationRing (integralClosure A (FractionRing A))) : P_139 A := by
  obtain ⟨_, _, hJA⟩ := h138
  replace hJA : P138.IsJapanese A := hJA
  let S := integralClosure A (FractionRing A)
  have : Module.Finite A S := hJA (FractionRing A) inferInstance
  have : TauCeti.Ring.IsJapanese A := (P139.isJapanese_iff A).mp hJA
  have hAS : Function.Injective (algebraMap A S) := fun x y hxy =>
    IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val hxy)
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr hAS
  have hJS : P138.IsJapanese S :=
    (P139.isJapanese_iff S).mpr (TauCeti.Ring.IsJapanese.of_finite A S)
  have hprS : IsPrufer S := isPrufer_of_valuationRing S
  refine ⟨⟨⟨mul_comm⟩⟩, fun B _ _ hft hdom => ?_⟩
  let p := RingHom.ker (algebraMap A B)
  have : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra (A ⧸ p) B := (RingHom.kerLift (algebraMap A B)).toAlgebra
  have : IsScalarTower A (A ⧸ p) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hft' : Algebra.FiniteType (A ⧸ p) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (A ⧸ p) B
  have hinj : Function.Injective (algebraMap (A ⧸ p) B) := RingHom.kerLift_injective _
  obtain ⟨q, -, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    rw [Ideal.under, Ideal.comap_bot_of_injective _ hAS]; exact bot_le)
  have : q.LiesOver p := ⟨hqp.symm⟩
  have : Module.Finite (A ⧸ p) (S ⧸ q) := 
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (S ⧸ q)
  have : ValuationRing (S ⧸ q) :=
    Function.Surjective.valuationRing (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  obtain ⟨V, _, hprV, hJV⟩ := exists_finite_prufer_of_valuationRing (D := A ⧸ p) (U := S ⧸ q)
    (T100336.isJapanese_quotient hprS hJS q)
  exact P139.isJapanese_of_forall_isN1_of_injective hft' hinj fun T _ _ _ hT hTinj =>
    isN1_of_finiteType_of_finite_prufer V hprV hJV hT hTinj

end FinitePruferCover

end DartLean
