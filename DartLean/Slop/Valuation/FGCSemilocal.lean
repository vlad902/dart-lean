module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Valuation.FGCDecomposition
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

universe u

namespace DartLean

/-! # FGC rings of Krull dimension `0` are semilocal

Helper lemmas, formerly the theorem file of entry T_100163, whose DaRT row became redundant once
T_100320/T_100321 were adopted.  *FGC ∧ classical Krull dimension `0` ⟹ semilocal*
(`P_24_of_P_168_of_krullDim_eq_zero`): an FGC ring has finitely many minimal primes
(`IsFGCRing.finite_minimalPrimes`, Brandal 8.5 / Pierce), in dimension `0` every maximal ideal is a
minimal prime, and finitely many maximal ideals make `R ⧸ J(R)` a finite product of fields
(`P_24_of_finite_maximal`).  Consequently a commutative von Neumann regular ring is FGC iff it is
semisimple (`P_168_iff_P_5_of_regular`; W. Brandal, *Commutative Rings whose Finitely Generated
Modules Decompose*, LNM 723 (1979), Pierce's theorem, end of Section 9, p. 72). -/

section Lemmas

variable {A : Type u} [CommRing A]

/-- **Finitely many maximal ideals ⟹ semilocal** (Chinese remainder theorem). -/
theorem P_24_of_finite_maximal (h : {I : Ideal A | I.IsMaximal}.Finite) : P_24 A := by
  classical
  have : Fintype {I : Ideal A | I.IsMaximal} := h.fintype
  let f : {I : Ideal A | I.IsMaximal} → Ideal A := fun m => m.val
  have hcop : Pairwise (Function.onFun IsCoprime f) := fun i j hij =>
    Ideal.isCoprime_iff_sup_eq.mpr (i.property.coprime_of_ne j.property fun h => hij (Subtype.ext h))
  have : ∀ i, IsArtinianRing (A ⧸ f i) := fun i => by
    have : (f i).IsMaximal := i.property
    let _ : Field (A ⧸ f i) := Ideal.Quotient.field (f i)
    infer_instance
  let φ : A →+* ∀ i, A ⧸ f i :=
    (Ideal.quotientInfRingEquivPiQuotient f hcop).toRingHom.comp (Ideal.Quotient.mk _)
  refine SemilocalRefute.P_24_of_surjective φ
    ((Ideal.quotientInfRingEquivPiQuotient f hcop).surjective.comp Ideal.Quotient.mk_surjective)
    ?_ inferInstance
  intro x hx
  have hx' : Ideal.Quotient.mk (⨅ i, f i) x = 0 := by
    simpa [φ] using hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_iInf] at hx'
  rw [← Ideal.jacobson_bot (R := A)]
  exact Ideal.mem_sInf.mpr fun m ⟨_, hm⟩ => hx' ⟨m, hm⟩

/-- In Krull dimension `0` an FGC ring has finitely many maximal ideals. -/
theorem finite_maximal_of_isFGCRing (hA : IsFGCRing A) [Ring.KrullDimLE 0 A] :
    {I : Ideal A | I.IsMaximal}.Finite :=
  hA.finite_minimalPrimes.subset fun _ hm =>
    ⟨⟨hm.isPrime, bot_le⟩, fun _ hq hqm =>
      ((Ideal.IsPrime.isMaximal' hq.1).eq_of_le hm.ne_top hqm) ▸ le_rfl⟩

/-- **Every commutative semisimple ring is FGC**: every module is a direct sum of simple
submodules, and a simple module is cyclic. -/
theorem isFGCRing_of_isSemisimpleRing [IsSemisimpleRing A] : IsFGCRing A := by
  intro M _ _ _
  obtain ⟨s, hind, htop, hsimple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A M
  refine ⟨s, fun N => N.val, ?_, fun N => ?_⟩
  · let _ := Classical.decEq s
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨(sSupIndep_iff s).mp hind, ?_⟩
    rw [← sSup_eq_iSup', htop]
  · have := hsimple N.val N.property
    have : Nontrivial N.val := IsSimpleModule.nontrivial A N.val
    obtain ⟨x, hx⟩ := exists_ne (0 : N.val)
    refine ⟨(x : M), le_antisymm ?_ ?_⟩
    · have hspan : Submodule.span A {x} = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h => hx
          ((Submodule.span_singleton_eq_bot).mp h)
      intro y hy
      have : (⟨y, hy⟩ : N.val) ∈ Submodule.span A {x} := hspan ▸ Submodule.mem_top
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
      exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact x.property

end Lemmas

variable {R : Type u} [Ring R]

/-- *FGC ∧ classical Krull dimension `0` ⟹ semilocal*. -/
theorem P_24_of_P_168_of_krullDim_eq_zero : P_168 R ∧ ringClassicalKrullDim R = 0 → P_24 R := by
  rintro ⟨⟨hcomm, hfgc⟩, hd⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hd
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by rw [hd]; rfl)
  exact P_24_of_finite_maximal (finite_maximal_of_isFGCRing hfgc)

/-- *commutative ∧ von Neumann regular ⟹ (FGC ⟺ semisimple)*. -/
theorem P_168_iff_P_5_of_regular : P_1 R ∧ P_14 R → (P_168 R ↔ P_5 R) := by
  rintro ⟨hcomm, hvnr⟩
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  constructor
  · rintro ⟨_, hfgc⟩
    -- every prime is maximal
    have hdim : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun P hP => by
      refine Ideal.isMaximal_iff.mpr ⟨fun h => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h),
        fun J x hPJ hxP hxJ => ?_⟩
      obtain ⟨y, hy⟩ := hvnr x
      have h0 : x * (1 - x * y) ∈ P := by
        have : x * (1 - x * y) = 0 := by linear_combination hy
        rw [this]; exact P.zero_mem
      have h1 : 1 - x * y ∈ P := (hP.mem_or_mem h0).resolve_left hxP
      have := J.add_mem (hPJ h1) (J.mul_mem_right y hxJ)
      simpa using this
    have h24 : P_24 R := P_24_of_finite_maximal (finite_maximal_of_isFGCRing hfgc)
    have hJ : Ring.jacobson R = ⊥ := jacobson_eq_bot_of_isVonNeumannRegular hvnr
    have : IsArtinianRing (R ⧸ Ring.jacobson R) := h24
    have : IsArtinianRing R :=
      ((Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)).isArtinianRing
    exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr hJ
  · intro h5
    have : IsSemisimpleRing R := h5
    exact ⟨hcomm, isFGCRing_of_isSemisimpleRing⟩

end DartLean
