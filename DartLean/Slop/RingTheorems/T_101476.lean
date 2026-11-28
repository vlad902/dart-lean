module

public import DartLean.Slop.RingTheorems.T_323
public import DartLean.Slop.RingTheorems.T_101
public import DartLean.Slop.RingTheorems.T_101469
public import DartLean.Slop.RingTheorems.T_101415.Spectrum
public import DartLean.Slop.Excellence.J2LocalMaximalFG
public import DartLean.Slop.Excellence.J2LinearlyCompactDomain
public import DartLean.Slop.Dimension.RatliffFlatDescent
public import DartLean.Slop.Dimension.CatenaryDimOne
public import DartLean.Slop.ChainConditions.JonahACCP
public import DartLean.Slop.CommutativeAlgebra.AnalyticallyUnramified

@[expose] public section

universe u

namespace DartLean

/-! # J-2 dual rings are universally catenary

Annihilator duality gives lower continuity for descending chains of ideals, including
in quotients. Semiperfectness makes each prime quotient local. For a J-2 local domain
with this intersection identity, its maximal ideal is finitely generated: reduce by
a finitely generated ideal with the same radical and use T-nilpotent Nakayama. The
separated quotient is Noetherian, since its completion is Noetherian and extension
and contraction recover every ideal of the separated quotient.

Lower continuity also shows that all ideals of the completion are extended, by
lifting their finite-level images. In the Noetherian domain case this forces the
completion to be a domain. Consequently a birational finite-type algebra has finite
normalization after faithfully flat descent from the domain completion. This supplies
the DVR chart for the J-2 cone obstruction, which kills the nonseparated ideal.
Ratliff's analytically irreducible case then applies to the prime quotients.

No published statement of the full implication was found in the references on dual
rings and universal catenarity. Ratliff's theorem is a proof ingredient (Matsumura,
*Commutative Ring Theory*, Theorem 31.6(iv)).
-/

namespace J2Dual

variable {R : Type*} [CommRing R]

private def LowerContinuous (R : Type*) [CommRing R] : Prop :=
  ∀ (K : Ideal R) (L : ℕ → Ideal R), Antitone L →
    K ⊔ (⨅ n, L n) = ⨅ n, K ⊔ L n

private theorem annihilator_involutive (h : P_91.left R) :
    Function.Involutive (Submodule.annihilator : Ideal R → Ideal R) := by
  intro I
  ext x
  rw [Submodule.mem_annihilator]
  rw [← SetLike.mem_coe, ← h I]
  change (∀ y ∈ I.annihilator, x * y = 0) ↔
    (∀ y, (∀ z ∈ I, z * y = 0) → x * y = 0)
  simp only [Submodule.mem_annihilator, smul_eq_mul, mul_comm]

private theorem lowerContinuous_of_dual (h : P_91.left R) : LowerContinuous R := by
  intro K L hL
  have hd := annihilator_involutive h
  have dual_inf (F : ℕ → Ideal R) :
      (⨅ n, F n).annihilator = ⨆ n, (F n).annihilator := by
    apply hd.injective
    rw [hd, Submodule.annihilator_iSup]
    exact congrArg iInf (funext fun n => (hd (F n)).symm)
  apply hd.injective
  rw [Submodule.annihilator_sup, dual_inf, dual_inf]
  simp only [Submodule.annihilator_sup]
  have hm : Monotone fun n => (L n).annihilator :=
    fun _ _ hab => Submodule.annihilator_mono (hL hab)
  have hm' : Monotone (fun n => K.annihilator ⊓ (L n).annihilator) :=
    fun _ _ h => inf_le_inf_left _ (hm h)
  ext x
  rw [Submodule.mem_inf, Submodule.mem_iSup_of_directed _ hm.directed_le,
    Submodule.mem_iSup_of_directed _ hm'.directed_le]
  simp only [Submodule.mem_inf]
  exact ⟨fun ⟨hx, n, hn⟩ => ⟨n, hx, hn⟩, fun ⟨n, hx, hn⟩ => ⟨hx, n, hn⟩⟩

private theorem LowerContinuous.quotient (h : LowerContinuous R) (J : Ideal R) :
    LowerContinuous (R ⧸ J) := by
  intro K L hL
  let f := Ideal.Quotient.mk J
  have hs (U V : Ideal (R ⧸ J)) : (U ⊔ V).comap f = U.comap f ⊔ V.comap f := by
    rw [← Ideal.map_sup_comap_of_surjective f Ideal.Quotient.mk_surjective U V,
      Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective, sup_eq_left]
    exact (Ideal.comap_mono (bot_le : ⊥ ≤ U)).trans le_sup_left
  apply (Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective)
  simp only [hs, Ideal.comap_iInf]
  exact h _ _ fun _ _ hij => Ideal.comap_mono (hL hij)

open IsLocalRing

/-- A Noetherian local adic completion has no new ideals when descending sums distribute
over intersections in the base: take all the ideals obtained by pulling back the finite
level images, and use lower continuity to lift each image of the intersection. -/
private theorem completion_ideal_extended [IsLocalRing R] (hc : LowerContinuous R)
    (hm : (maximalIdeal R).FG) [IsNoetherianRing (AdicCompletion (maximalIdeal R) R)]
    (L : Ideal (AdicCompletion (maximalIdeal R) R)) :
    (L.comap (algebraMap R _)).map (algebraMap R _) = L := by
  let m := maximalIdeal R
  let C := AdicCompletion m R
  let f : R →+* C := algebraMap R C
  let e (n : ℕ) : C →+* R ⧸ m ^ n := AdicCompletion.evalₐ m n
  let M : Ideal C := m.map f
  have hM (n : ℕ) : RingHom.ker (e n) = M ^ n := by
    rw [← Ideal.map_pow]
    apply le_antisymm
    · intro x hx
      have hz : AdicCompletion.eval m R n x = 0 := by
        rw [← AdicCompletion.factor_evalₐ_eq_eval m x (by simp)]
        rw [show AdicCompletion.evalₐ m n x = 0 from hx, map_zero]
      rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
        AdicCompletion.pow_smul_top_eq_ker_eval hm]
      exact hz
    · exact Ideal.map_le_iff_le_comap.mpr fun x hx => by
        change e n (f x) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let A (n : ℕ) : Ideal R := (L ⊔ M ^ n).comap f
  have hA : Antitone A := fun _ _ h => Ideal.comap_mono
    (sup_le_sup_left (Ideal.pow_le_pow_right h) _)
  let _ : IsLocalRing C := AdicCompletion.isLocalRing_of_fg hm
  have hMax : M = maximalIdeal C := (AdicCompletion.maximalIdeal_eq_map_of_fg hm).symm
  have hclosed (U : Ideal C) : (⨅ n : ℕ, U ⊔ M ^ n) = U := by
    by_cases hU : U = ⊤
    · simp [hU]
    let q := Ideal.Quotient.mk U
    obtain ⟨hloc, hmax⟩ := J2LC.isLocalRing_quotient (le_maximalIdeal hU)
    have hpow (n : ℕ) : U ⊔ M ^ n = ((M.map q) ^ n).comap q := by
      rw [← Ideal.map_pow q M, Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, show RingHom.ker q = U from Ideal.mk_ker, sup_comm]
    rw [show (⨅ n : ℕ, U ⊔ M ^ n) = (⨅ n : ℕ, (M.map q) ^ n).comap q by
      simp only [hpow, Ideal.comap_iInf]]
    rw [hMax, ← hmax hloc, Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top]
    exact Ideal.mk_ker
  have hlim : (⨅ n, A n) = L.comap f := by
    change (⨅ n, (L ⊔ M ^ n).comap f) = _
    rw [← Ideal.comap_iInf, hclosed]
  apply le_antisymm Ideal.map_comap_le
  rw [← hclosed ((L.comap f).map f)]
  refine le_iInf fun n x hx => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e n x)
  have hxa : x - f a ∈ M ^ n := by
    rw [← hM]
    change e n (x - f a) = 0
    rw [map_sub, show e n (f a) = _ from AdicCompletion.evalₐ_of m n a, ha, sub_self]
  have hmem : a ∈ m ^ n ⊔ ⨅ k, A k := by
    rw [hc _ _ hA, Submodule.mem_iInf]
    intro k
    let t := max n k
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e t x)
    have hxb : x - f b ∈ M ^ t := by
      rw [← hM]
      change e t (x - f b) = 0
      rw [map_sub, show e t (f b) = _ from AdicCompletion.evalₐ_of m t b, hb, sub_self]
    have hbA : b ∈ A t := by
      change f b ∈ L ⊔ M ^ t
      rw [← sub_sub_cancel x (f b)]
      exact (L ⊔ M ^ t).sub_mem (Ideal.mem_sup_left hx) (Ideal.mem_sup_right hxb)
    have hab : a - b ∈ m ^ n := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change e n (f (a - b)) = 0
      apply (show M ^ n ≤ RingHom.ker (e n) from (hM n).ge)
      rw [map_sub, ← sub_sub_sub_cancel_left]
      exact (M ^ n).sub_mem (Ideal.pow_le_pow_right (le_max_left _ _) hxb) hxa
    exact (sub_add_cancel a b) ▸ (m ^ n ⊔ A k).add_mem (Ideal.mem_sup_left hab)
      (Ideal.mem_sup_right (hA (le_max_right _ _) hbA))
  rw [hlim, sup_comm] at hmem
  have hfa : f a ∈ (L.comap f).map f ⊔ M ^ n := by
    rw [← Ideal.map_pow, ← Ideal.map_sup]
    exact Ideal.mem_map_of_mem f hmem
  exact (sub_add_cancel x (f a)) ▸
    ((L.comap f).map f ⊔ M ^ n).add_mem (Ideal.mem_sup_right hxa) hfa

private theorem sup_iInf_diagonal (hc : LowerContinuous R) (F G : ℕ → Ideal R)
    (hF : Antitone F) (hG : Antitone G) :
    (⨅ n, F n) ⊔ (⨅ n, G n) = ⨅ n, F n ⊔ G n := by
  apply le_antisymm (le_iInf fun n => sup_le_sup (iInf_le _ n) (iInf_le _ n))
  rw [hc _ _ hG]
  apply le_iInf
  intro j
  rw [sup_comm, hc _ _ hF]
  exact le_iInf fun i => (iInf_le _ (max i j)).trans
    (sup_comm (F (max i j)) (G (max i j)) ▸
      sup_le_sup (hG (le_max_right _ _)) (hF (le_max_left _ _)))

private theorem fg_mul_iInf [IsDomain R] (hc : LowerContinuous R) (F : Ideal R) (hF : F.FG)
    (L : ℕ → Ideal R) (hL : Antitone L) :
    F * (⨅ n, L n) = ⨅ n, F * L n := by
  classical
  obtain ⟨s, rfl⟩ := hF
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Ideal.span_insert, Ideal.sup_mul, ih]
    have hsingle : Ideal.span {a} * (⨅ n, L n) = ⨅ n, Ideal.span {a} * L n := by
      by_cases h : a = 0
      · simp [h]
      apply le_antisymm (le_iInf fun n => Ideal.mul_mono_right (iInf_le _ n))
      intro x hx
      choose y hy he using fun n => Ideal.mem_span_singleton_mul.mp ((Submodule.mem_iInf _).mp hx n)
      refine Ideal.mem_span_singleton_mul.mpr ⟨y 0, (Submodule.mem_iInf _).mpr fun n => ?_, he 0⟩
      rw [mul_left_cancel₀ h ((he 0).trans (he n).symm)]
      exact hy n
    rw [hsingle]
    simp_rw [Ideal.sup_mul]
    exact sup_iInf_diagonal hc _ _ (fun _ _ h => Ideal.mul_mono_right (hL h))
      (fun _ _ h => Ideal.mul_mono_right (hL h))

private theorem isNoetherianRing_of_separated [IsLocalRing R] (hc : LowerContinuous R)
    (hm : (maximalIdeal R).FG) (hsep : J2LC.omegaIdeal R = ⊥) : IsNoetherianRing R := by
  let m := maximalIdeal R
  let C := AdicCompletion m R
  let f : R →+* C := algebraMap R C
  have : IsNoetherianRing C := IsLocalRing.isNoetherianRing_adicCompletion_of_fg hm
  have hcontract (H : Ideal R) : (H.map f).comap f = H := by
    apply le_antisymm ?_ Ideal.le_comap_map
    intro x hx
    have hxn (n : ℕ) : x ∈ H ⊔ m ^ n := by
      let e : C →+* R ⧸ m ^ n := AdicCompletion.evalₐ m n
      have he : e.comp f = Ideal.Quotient.mk (m ^ n) :=
        RingHom.ext fun x => AdicCompletion.evalₐ_of m n x
      have hmap := Ideal.mem_map_of_mem e (show f x ∈ H.map f from hx)
      rw [Ideal.map_map, he] at hmap
      have hxq : x ∈ (H.map (Ideal.Quotient.mk (m ^ n))).comap (Ideal.Quotient.mk (m ^ n)) :=
        hmap
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hxq
    have h := (Submodule.mem_iInf _).mpr hxn
    rwa [← hc _ _ (fun _ _ h => Ideal.pow_le_pow_right h), show (⨅ n : ℕ, m ^ n) = ⊥ from hsep,
      sup_bot_eq] at h
  have hwf : WellFounded ((· > ·) : Ideal C → Ideal C → Prop) := wellFounded_gt
  refine isNoetherian_mk ((InvImage.wf (fun H : Ideal R => H.map f) hwf).mono ?_)
  intro I J h
  refine lt_of_le_not_ge (Ideal.map_mono h.le) fun hle => h.not_ge ?_
  simpa only [hcontract] using Ideal.comap_mono (f := f) hle

private theorem domain_completion [IsLocalRing R] [IsDomain R] [IsNoetherianRing R]
    (hc : LowerContinuous R) : IsDomain (localCompletion R) := by
  let C := localCompletion R
  let f : R →+* C := algebraMap R C
  have : Module.FaithfullyFlat R C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  suffices h : (⊥ : Ideal C).IsPrime from IsDomain.of_bot_isPrime C
  refine ⟨bot_ne_top, fun {a b} hab => ?_⟩
  let I : Ideal C := Ideal.span {a}
  let J : Ideal C := Ideal.span {b}
  have hIJ : I * J = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_bot]
    exact Ideal.mem_bot.mp hab
  have hbase : I.comap f * J.comap f = ⊥ := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) (I.comap f * J.comap f),
      Ideal.map_mul, completion_ideal_extended hc (maximalIdeal R).fg_of_isNoetherianRing I,
      completion_ideal_extended hc (maximalIdeal R).fg_of_isNoetherianRing J, hIJ,
      ← (Ideal.map_bot (f := f)), Ideal.comap_map_eq_self_of_faithfullyFlat]
  rcases mul_eq_zero.mp hbase with hI | hJ
  · left
    have he := completion_ideal_extended hc (maximalIdeal R).fg_of_isNoetherianRing I
    rw [show I.comap f = ⊥ from hI, Ideal.map_bot] at he
    exact he ▸ Ideal.mem_span_singleton_self a
  · right
    have he := completion_ideal_extended hc (maximalIdeal R).fg_of_isNoetherianRing J
    rw [show J.comap f = ⊥ from hJ, Ideal.map_bot] at he
    exact he ▸ Ideal.mem_span_singleton_self b

section Birational

open scoped TensorProduct nonZeroDivisors

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Base change of a birational finite-type algebra to a domain completion stays a domain;
its normalization is finite by the Nagata theorem for complete local rings. -/
private theorem finite_normalization {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (hc : LowerContinuous R) (S : Subalgebra R K) (hft : Algebra.FiniteType R S) :
    Module.Finite S (integralClosure S K) := by
  let C := localCompletion R
  have : IsDomain C := domain_completion hc
  have : Module.FaithfullyFlat R C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsDomain (K ⊗[R] C) := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (show Algebra.algebraMapSubmonoid C R⁰ ≤ C⁰ by
      rintro _ ⟨r, hr, rfl⟩
      exact algebraMap_mem_nonZeroDivisors_of_flat ⟨r, hr⟩)
  let g : S ⊗[R] C →ₐ[R] K ⊗[R] C := Algebra.TensorProduct.map S.val (AlgHom.id R C)
  have hg : Function.Injective g := by
    have he : g.toLinearMap = S.val.toLinearMap.rTensor C := by
      ext x y
      rfl
    change Function.Injective g.toLinearMap
    rw [he]
    exact Module.Flat.rTensor_preserves_injective_linearMap S.val.toLinearMap
      Subtype.val_injective
  let T := S ⊗[R] C
  have : IsDomain T := hg.isDomain g
  have : Algebra.FiniteType C T :=
    Algebra.FiniteType.equiv inferInstance (Algebra.TensorProduct.commRight R C S)
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing C T
  have : IsFractionRing S K := J2LocalDomain.isFractionRing_subalgebra S
  have : Module.FaithfullyFlat S T := inferInstanceAs (Module.FaithfullyFlat S (S ⊗[R] C))
  refine finite_integralClosure_of_forall_minimalPrimes (B := T) K fun p hp => ?_
  have : p.IsPrime := hp.1.1
  have hftq : Algebra.FiniteType C (T ⧸ p) :=
    Algebra.FiniteType.trans (S := T) inferInstance inferInstance
  have hJap : P138.IsJapanese (T ⧸ p) :=
    (J2LocalDomain.P_139_of_isAdicComplete C).2 (T ⧸ p) hftq inferInstance
  exact (IsN2.of_isJapanese hJap).finite_integralClosure _

end Birational

private theorem isNoetherianRing_domain {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hJ : IsJ2 R) (hc : LowerContinuous R) : IsNoetherianRing R := by
  have hfg := NotJ2.fg_maximalIdeal_of_isJ2 hJ
  let I := J2LC.omegaIdeal R
  obtain ⟨hloc, hmax⟩ := J2LC.isLocalRing_quotient (J2LC.omegaIdeal_le_maximalIdeal (D := R))
  have hsep : J2LC.omegaIdeal (R ⧸ I) = ⊥ := by
    have hs := J2LC.isHausdorff_quotient_omegaIdeal (D := R)
    rw [← hmax hloc] at hs
    refine le_antisymm (fun x hx => Ideal.mem_bot.mpr (hs.haus x fun n => ?_)) bot_le
    have hm := (Submodule.mem_iInf _).mp hx n
    simpa [SModEq.zero, Ideal.smul_eq_mul] using hm
  have hb : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_separated (hc.quotient I) (hmax hloc ▸ hfg.map _) hsep
  have ha : I ≤ maximalIdeal R * I := by
    change I ≤ maximalIdeal R * (⨅ n : ℕ, maximalIdeal R ^ n)
    rw [fg_mul_iInf hc _ hfg _ (fun _ _ h => Ideal.pow_le_pow_right h)]
    exact le_iInf fun n => by
      rw [← pow_succ']
      exact J2LC.omegaIdeal_le_pow (n + 1)
  have hI : I = ⊥ := by
    refine J2LC.eq_bot_of_isJ2_of_le_maximalIdeal_mul_of_cone hJ I ha hb
      fun Q _ _ hJ' hI' ha' hb' hcone => ?_
    refine J2LocalDomain.false_of_cone_of_dvr_chart hJ' _ hI' ha' hb'
      (fun P _ _ hIP hnf => ?_) hcone
    have : IsNoetherianRing ((R ⧸ Q) ⧸ P) := isNoetherianRing_of_surjective _ _
      (Ideal.Quotient.factor hIP) (Ideal.Quotient.factor_surjective hIP)
    exact J2LocalDomain.exists_dvr_of_finite_normalization
      (finite_normalization ((hc.quotient Q).quotient P)) hnf
  exact isNoetherianRing_of_separated hc hfg hI

private theorem isLocalRing_of_clean_domain [IsDomain R] (h : IsClean R) : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨e, v, he, hv, rfl⟩ := h x
  rcases mul_eq_zero.mp (show e * (e - 1) = 0 by rw [mul_sub, mul_one, he.eq, sub_self]) with h | h
  · exact Or.inl (by simpa [h] using hv)
  · exact Or.inr (by simpa [sub_eq_zero.mp h, sub_add_eq_sub_sub, sub_self] using hv.neg)

private theorem universallyCatenary_of_dual {R : Type u} [CommRing R]
    (hJ : IsJ2 R) (hd : P_91.left R) : IsUniversallyCatenaryRing R := by
  have hr := (RingProperty.left_iff_right_of_isMulCommutative
    (show IsMulCommutative R from ⟨⟨mul_comm⟩⟩)).mp hd
  have hclean : IsClean R := T_101 (T_323 ⟨hd, hr⟩)
  refine isUniversallyCatenaryRing_of_forall_minimalPrimes fun p hp => ?_
  have : p.IsPrime := hp.1.1
  have : IsLocalRing (R ⧸ p) :=
    isLocalRing_of_clean_domain (hclean.surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective)
  have hc := (lowerContinuous_of_dual hd).quotient p
  have : IsNoetherianRing (R ⧸ p) := isNoetherianRing_domain (hJ.of_finiteType inferInstance) hc
  have : IsDomain (localCompletion (R ⧸ p)) := domain_completion hc
  exact RatliffUC.isUniversallyCatenaryRing_of_isDomain_localCompletion _

end J2Dual

variable {R : Type*} [Ring R]

/-- J-2 and left duality imply universal catenarity. -/
@[dart_ring_theorem]
theorem T_101476 : P_134 R ∧ P_91.left R → P_132 R := by
  rintro ⟨⟨hc, hJ⟩, hd⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, J2Dual.universallyCatenary_of_dual hJ hd⟩

/-- Right-sided form of `T_101476`. -/
theorem T_101476_right : P_134 R ∧ P_91.right R → P_132 R :=
  fun ⟨hJ, hd⟩ => T_101476
    ⟨hJ, (RingProperty.left_iff_right_of_isMulCommutative hJ.1).mpr hd⟩

end DartLean
