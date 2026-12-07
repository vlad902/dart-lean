module

public import DartLean.Slop.Excellence.Excellence
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import DartLean.Slop.Excellence.UniversallyJapanese
public import TauCeti.RingTheory.FiniteType.PointSeparation

@[expose] public section

/-! # Japanese rings from a reduced completion

A Noetherian local domain `A` of characteristic 0 whose completion `Â` is reduced has every
finite-type domain extension `C ⊇ A` Japanese (Stages 1–4: char-0 reducedness of tensor
products, flat base change, descent of N-1 along `C → C ⊗_A Â`, N-1 ⟹ N-2).  Stages 5–7 give
Stacks 0330 (`Â` reduced for a normal `A` whose quotients `A/𝔭`, `𝔭 ∈ Ass(A/xA)`, are
analytically unramified).  These are special cases of what Nagata's theorem
(`P_139_of_isN2_quotient`, `DartLean/Slop/Excellence/NagataTheorem.lean`) gives in general, without the char-0
hypothesis.
-/

universe u

namespace DartLean

section Transport

open scoped TensorProduct

/-- `IsReduced` pulls back along an injective algebra map.  The ring structures are implicit
arguments, read off from `f` instead of being synthesized on (deep) concrete types. -/
private theorem isReduced_of_injective_algHom {R A B : Type*} {_ : CommSemiring R}
    {_ : Semiring A} {_ : Semiring B} {_ : Algebra R A} {_ : Algebra R B} (f : A →ₐ[R] B)
    (hf : Function.Injective f) [IsReduced B] : IsReduced A :=
  isReduced_of_injective f hf

/-- `IsReduced` transports along an algebra isomorphism (see `isReduced_of_injective_algHom`). -/
private theorem isReduced_of_algEquiv {R A B : Type*} {_ : CommSemiring R}
    {_ : Semiring A} {_ : Semiring B} {_ : Algebra R A} {_ : Algebra R B} (e : A ≃ₐ[R] B)
    [IsReduced B] : IsReduced A :=
  isReduced_of_injective e e.injective

end Transport

/-- Vector spaces are flat.  A file-local shortcut: the general `Module.Flat` search is slow on
the tensor products of fields used below. -/
private theorem flat_of_field (K V : Type*) [Field K] [AddCommGroup V]
    [Module K V] : Module.Flat K V :=
  Module.Flat.of_free

attribute [local instance high] flat_of_field

section

open scoped TensorProduct

/-! ## Stage 1a — `E ⊗_K F` is reduced for field extensions `E, F` of a field of characteristic 0

Stage S1a. Special case of Stacks [030U](https://stacks.math.columbia.edu/tag/030U) (Algebra, Lemma 10.43.6:
`K ⊗_k S` is reduced when `S` is reduced and `K/k` is separable or separably generated), with
`S = E` a field.  In characteristic 0 every finitely generated extension is separably generated.

Proof (via geometric reducedness, no Noether normalization):
1. Over a perfect field `K`, every field `F / K` is geometrically reduced: `F ⊗_K K̄` is a directed
   union of `F ⊗_K L` with `L / K` finite separable, each finite formally unramified over the
   field `F`, hence reduced (`isReduced_algebraicClosure_tensorProduct_of_perfectField`).
2. Reduce to `B ⊆ F` a finitely generated `K`-subalgebra. Then
   `E ⊗_K B ↪ (K̄ ⊗_K E) ⊗_K B ≅ (K̄ ⊗_K B) ⊗_{K̄} (K̄ ⊗_K E)`, a tensor product over the
   algebraically closed `K̄` of a reduced finite-type algebra with a reduced algebra, which is
   reduced by the Nullstellensatz (`isReduced_tensorProduct_of_isAlgClosed`). -/

/-- The tensor product of a reduced finite-type algebra over an algebraically closed field with
any reduced algebra is reduced.  This is a copy of TauCeti's
`TauCeti.instIsReducedTensorProductOfIsAlgClosed`, whose file currently fails to build against
this Mathlib (it uses the deprecated `TensorProduct.induction_on`). -/
theorem isReduced_tensorProduct_of_isAlgClosed
    (k : Type*) [Field k] [IsAlgClosed k]
    (A : Type*) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    (B : Type*) [CommRing B] [Algebra k B] [IsReduced B] :
    IsReduced (A ⊗[k] B) := by
  classical
  let b := Module.Free.chooseBasis k B
  let c := b.baseChange A
  refine ⟨fun x hx ↦ ?_⟩
  apply c.repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
  intro f
  let F : A ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.lift
    ((Algebra.ofId k B).comp f) (AlgHom.id k B) (fun _ _ ↦ Commute.all _ _)
  have hcoord (z : A ⊗[k] B) : b.repr (F z) i = f (c.repr z i) := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp [hz, hz']
    | tmul a d =>
      simp only [F, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
        Algebra.ofId_apply, AlgHom.id_apply, ← Algebra.smul_def, c,
        Module.Basis.baseChange_repr_tmul]
      simp [mul_comm]
  have hzero : F x = 0 := (hx.map F).eq_zero
  simpa [hzero] using (hcoord x).symm

/-- For a finite separable field extension `L / K` and any field extension `F / K`,
`F ⊗_K L` is reduced: it is finite and formally unramified over the field `F`. -/
theorem isReduced_tensorProduct_of_isSeparable (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L] :
    IsReduced (F ⊗[K] L) := by
  have := Algebra.FormallyUnramified.of_isSeparable K L
  exact Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[K] L)

/-- Over a perfect field `K`, every field extension `F / K` is geometrically reduced:
`AlgebraicClosure K ⊗_K F` is reduced. -/
theorem isReduced_algebraicClosure_tensorProduct_of_perfectField (K F : Type*) [Field K]
    [PerfectField K] [Field F] [Algebra K F] :
    IsReduced (AlgebraicClosure K ⊗[K] F) := by
  suffices IsReduced (F ⊗[K] AlgebraicClosure K) from
    isReduced_of_algEquiv (Algebra.TensorProduct.comm K (AlgebraicClosure K) F)
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B ⟨s, hs⟩ ↦ ?_
  let L := IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
  have : Module.Finite K L := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have hBL : B ≤ L.toSubalgebra := hs ▸ IntermediateField.algebra_adjoin_le_adjoin K _
  have := isReduced_tensorProduct_of_isSeparable K F L
  exact isReduced_of_injective_algHom (Algebra.TensorProduct.map (AlgHom.id F F)
    (Subalgebra.inclusion hBL))
    (Module.Flat.lTensor_preserves_injective_linearMap _ (Subalgebra.inclusion_injective hBL))

/-- **Stage S1a.**  Over a field of characteristic zero, the tensor product of two field
extensions is reduced. -/
@[stacks 030U "special case: `S` a field, characteristic zero"]
theorem isReduced_tensorProduct_field_of_charZero (K E F : Type u) [Field K] [CharZero K]
    [Field E] [Algebra K E] [Field F] [Algebra K F] : IsReduced (E ⊗[K] F) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
  have : Algebra.FiniteType K B := B.fg_iff_finiteType.mp hB
  let Kb := AlgebraicClosure K
  have hF : Algebra.IsGeometricallyReduced K F := (Algebra.isGeometricallyReduced_field_iff K F).mpr
    (isReduced_algebraicClosure_tensorProduct_of_perfectField K F)
  have : IsReduced (Kb ⊗[K] B) := (Algebra.isGeometricallyReduced_field_iff K B).mp
    (hF.of_injective B.val Subtype.val_injective)
  have : IsReduced (Kb ⊗[K] E) := isReduced_algebraicClosure_tensorProduct_of_perfectField K E
  have : IsReduced ((Kb ⊗[K] B) ⊗[Kb] (Kb ⊗[K] E)) :=
    isReduced_tensorProduct_of_isAlgClosed Kb (Kb ⊗[K] B) (Kb ⊗[K] E)
  let e : (Kb ⊗[K] E) ⊗[K] B ≃ₐ[Kb] (Kb ⊗[K] B) ⊗[Kb] (Kb ⊗[K] E) :=
    (Algebra.TensorProduct.cancelBaseChange K Kb Kb (Kb ⊗[K] E) B).symm.trans
      (Algebra.TensorProduct.comm Kb _ _)
  have : IsReduced ((Kb ⊗[K] E) ⊗[K] B) := isReduced_of_injective e e.injective
  exact isReduced_of_injective_algHom
    (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : E →ₐ[K] Kb ⊗[K] E)
      (AlgHom.id K B))
    (Module.Flat.rTensor_preserves_injective_linearMap _
      (Algebra.TensorProduct.includeRight_injective (algebraMap K Kb).injective))

end

section

open scoped TensorProduct

/-! ## Stage 1b — reduced algebras are geometrically reduced in characteristic 0

Stage S1b. Uses the *statement* of S1a
(`isReduced_tensorProduct_field_of_charZero`).

Suggested proof: by `IsReduced.tensorProduct_of_flat_of_forall_fg` (Mathlib,
`Mathlib/RingTheory/Flat/Basic.lean`; apply it after commuting the factors, with `C := F`, which is
flat over the field `K`) reduce to `T` a finitely generated, hence Noetherian, reduced `K`-algebra.
Then `T ↪ ∏_{𝔮 minimal} κ(𝔮)` (finite product; `⋂ 𝔮 = nilradical = 0`), `F` is `K`-flat, so
`T ⊗_K F ↪ ∏ κ(𝔮) ⊗_K F` (`Algebra.TensorProduct.piRight`), and each factor is reduced by S1a.
The embedding-into-residue-fields step is verbatim the one in
`DartLean.isReduced_of_flat_of_isReduced_minimalPrimes_fibre` (`DartLean/Slop/Excellence/FormalFibers.lean`). -/

/-- A reduced Noetherian `K`-algebra `B` stays reduced after `F ⊗_K -` as soon as every
`F ⊗_K κ(𝔭)`, `𝔭` a minimal prime of `B`, is reduced: `B ↪ ∏_{𝔭 minimal} κ(𝔭)` and `F` is flat
over the field `K`. -/
theorem isReduced_tensorProduct_of_isReduced_residueField (K F B : Type u) [Field K]
    [CommRing F] [Algebra K F] [CommRing B] [Algebra K B] [IsNoetherianRing B] [IsReduced B]
    (h : ∀ (p : Ideal B) [p.IsPrime], p ∈ minimalPrimes B → IsReduced (F ⊗[K] p.ResidueField)) :
    IsReduced (F ⊗[K] B) := by
  classical
  have : Fintype (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).fintype
  have hp : ∀ p : minimalPrimes B, (p : Ideal B).IsPrime := fun p ↦
    Ideal.IsMinimalPrime.isPrime p.property
  let L : minimalPrimes B → Type u := fun p ↦ (p : Ideal B).ResidueField
  let f : B →ₐ[K] ∀ p, L p := AlgHom.pi fun p ↦ IsScalarTower.toAlgHom K B (L p)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : ∀ p : minimalPrimes B, x ∈ (p : Ideal B) := by
      intro p
      have h1 : algebraMap B (L p) x = 0 := by simpa [f] using congrFun hx p
      exact Ideal.algebraMap_residueField_eq_zero.mp h1
    have : x ∈ nilradical B := by
      rw [nilradical, ← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr fun p hp ↦ hx' ⟨p, hp⟩
    simpa [nilradical_eq_zero B] using this
  have : ∀ p : minimalPrimes B, IsReduced (F ⊗[K] L p) := fun p ↦ h (p : Ideal B) p.property
  have : IsReduced (F ⊗[K] ∀ p, L p) :=
    isReduced_of_algEquiv (Algebra.TensorProduct.piRight K K F L)
  have hlt : Function.Injective (LinearMap.lTensor F f.toLinearMap) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  exact isReduced_of_injective_algHom (Algebra.TensorProduct.map (AlgHom.id K F) f) hlt

/-- **Stage S1b** (Stacks [030U](https://stacks.math.columbia.edu/tag/030U), characteristic-zero
case).  Over a field `K` of characteristic zero, `T ⊗_K F` is reduced for every reduced
`K`-algebra `T` and every field extension `F / K`. -/
@[stacks 030U "characteristic zero case"]
theorem isReduced_tensorProduct_of_charZero (K T F : Type u) [Field K] [CharZero K]
    [CommRing T] [Algebra K T] [IsReduced T] [Field F] [Algebra K F] :
    IsReduced (T ⊗[K] F) := by
  have : IsReduced (F ⊗[K] T) := by
    refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
    have : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).mp hB
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
    have : IsReduced B := isReduced_of_injective_algHom B.val Subtype.val_injective
    refine isReduced_tensorProduct_of_isReduced_residueField K F B fun p _ _ ↦ ?_
    exact isReduced_tensorProduct_field_of_charZero K F p.ResidueField
  exact isReduced_of_algEquiv (Algebra.TensorProduct.comm K T F)

end

section

open scoped TensorProduct

/-! ## Stage 2 — reducedness of `C ⊗_A B` for `B` flat reduced over a char-0 domain `A ⊆ C`

Stage S2. Uses the *statement* of S1b.

Proof sketch.  `C ⊗_A B` is flat over the domain `C` (base change), so by
`DartLean.isReduced_of_flat_of_isReduced_tensor_fractionRing` (`DartLean/Slop/Excellence/FormalFibers.lean`) it suffices
that `(C ⊗_A B) ⊗_C L` is reduced, `L = Frac C`.  That ring is `L ⊗_A B`
(`Algebra.TensorProduct.cancelBaseChange`) `≅ L ⊗_K (K ⊗_A B)`, `K = Frac A`
(`A → C` injective gives `K → L`).  `K ⊗_A B` is the localization of the reduced ring `B` at the
image of `A ∖ {0}` (`IsLocalization.tensorProduct…` / `isLocalizedModule_iff_isBaseChange`), hence
reduced, and `K` has characteristic zero (`IsFractionRing.charZero`-style), so S1b applies. -/

/-- **Stage S2.**  Let `A` be a domain of characteristic zero, `B` a flat reduced `A`-algebra and
`C` a domain containing `A`.  Then `C ⊗_A B` is reduced.

Applied with `B = Â`: for a Noetherian local char-0 domain with reduced completion, the base
change `C ⊗_A Â` of any domain extension `C ⊇ A` is reduced — the only place characteristic zero
enters the whole development. -/
theorem isReduced_tensorProduct_of_flat_of_charZero {A B C : Type u} [CommRing A] [IsDomain A]
    [CharZero A] [CommRing B] [Algebra A B] [Module.Flat A B] [IsReduced B] [CommRing C]
    [IsDomain C] [Algebra A C] (hinj : Function.Injective (algebraMap A C)) :
    IsReduced (C ⊗[A] B) := by
  classical
  -- `K = Frac A`, `L = Frac C`, with `K → L` induced by the injection `A → C → L`.
  let K := FractionRing A
  let L := FractionRing C
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A C L]
    exact (IsFractionRing.injective C L).comp hinj
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hAL
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  -- `K ⊗_A B` is a localization of the reduced ring `B`, hence reduced.
  have hKB : IsReduced (K ⊗[A] B) := by
    let _ : Algebra B (K ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (K ⊗[A] B) :=
      IsLocalization.tensorRight (R := A) (S := B) K (nonZeroDivisors A)
    exact isReduced_localizationPreserves
      (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (K ⊗[A] B) inferInstance
  -- S1b: `(K ⊗_A B) ⊗_K L` is reduced.
  have h1 : IsReduced ((K ⊗[A] B) ⊗[K] L) := isReduced_tensorProduct_of_charZero K (K ⊗[A] B) L
  -- `(C ⊗_A B) ⊗_C L ≅ L ⊗_C (C ⊗_A B) ≅ L ⊗_A B ≅ L ⊗_K (K ⊗_A B) ≅ (K ⊗_A B) ⊗_K L`.
  let e : (C ⊗[A] B) ⊗[C] L ≃ₐ[A] (K ⊗[A] B) ⊗[K] L :=
    (((Algebra.TensorProduct.comm C (C ⊗[A] B) L).restrictScalars A).trans
      ((Algebra.TensorProduct.cancelBaseChange (R := A) (S := C) L L B).restrictScalars A)).trans
      (((Algebra.TensorProduct.cancelBaseChange (R := A) (S := K) L L B).symm.restrictScalars A).trans
        ((Algebra.TensorProduct.comm K L (K ⊗[A] B)).restrictScalars A))
  have h2 : IsReduced ((C ⊗[A] B) ⊗[C] L) :=
    isReduced_of_injective e e.injective
  exact isReduced_of_flat_of_isReduced_tensor_fractionRing (R := C) (K := L) (C ⊗[A] B) h2

end

section

open scoped TensorProduct

/-! ## Stage 3 — descent of N-1 along `C → C ⊗_A Â`

Stage S3. Uses the *statement* of S2.

This is the non-local version of Stacks [032Y](https://stacks.math.columbia.edu/tag/032Y)(4)
(Rees), exactly as in Nishimura, *A few examples of local rings, I*, Kyoto J. Math. 52 (2012),
p. 63, and J. Marot, *Sur les anneaux universellement japonais*, Bull. SMF 103 (1975), Prop. 3.6.

Proof sketch.  Put `B := C ⊗_A Â`.  Then
* `B` is a faithfully flat `C`-algebra (base change of the faithfully flat `A → Â`,
  `Module.FaithfullyFlat.of_flat_of_isLocalHom` as in `DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`);
* `B` is Noetherian: finite type over `Â` (`Algebra.TensorProduct.rightAlgebra` or
  `includeRight`), and `Â` is Noetherian (`MathlibPRs/PR38331`);
* `B` is reduced by S2 (`Â` is `A`-flat and reduced by hypothesis);
* for each minimal prime `𝔮` of `B`, `B ⧸ 𝔮` is a finite-type `Â`-domain, hence Japanese by
  `P139.isJapanese_of_isGrothendieckRing_of_finiteType` with `isGrothendieckRing_of_isAdicComplete`
  and `(DartLean.IsJ2.of_isAdicComplete _).of_finiteType`; in particular N-1 over `FractionRing (B ⧸ 𝔮)`.
Then `DartLean.finite_integralClosure_of_forall_minimalPrimes` (`DartLean/Slop/CommutativeAlgebra/AnalyticallyUnramified.lean`,
already fully general) gives the conclusion. -/

/-- **Stage S3.**  Let `A` be a Noetherian local domain of characteristic zero which is
analytically unramified.  Then every finite-type `A`-algebra `C` which is a domain containing `A`
is N-1. -/
@[stacks 032Y]
theorem isN1_of_isReduced_localCompletion_of_finiteType {A C : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [CharZero A]
    (hA : IsReduced (localCompletion A)) [CommRing C] [IsDomain C] [Algebra A C]
    (hft : Algebra.FiniteType A C) (hinj : Function.Injective (algebraMap A C)) : IsN1 C := by
  intro F _ _ _
  have hff : Module.FaithfullyFlat A (localCompletion A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hred : IsReduced (C ⊗[A] localCompletion A) :=
    isReduced_tensorProduct_of_flat_of_charZero hinj
  -- `B := C ⊗_A Â` is Noetherian: it is isomorphic to `Â ⊗_A C`, of finite type over `Â`.
  have : IsNoetherianRing (localCompletion A ⊗[A] C) :=
    Algebra.FiniteType.isNoetherianRing (localCompletion A) _
  have hnoeth : IsNoetherianRing (C ⊗[A] localCompletion A) :=
    isNoetherianRing_of_ringEquiv (localCompletion A ⊗[A] C)
      (Algebra.TensorProduct.comm A (localCompletion A) C).toRingEquiv
  refine finite_integralClosure_of_forall_minimalPrimes (B := C ⊗[A] localCompletion A) F ?_
  intro p hp
  have hpp : p.IsPrime := hp.1.1
  let f : localCompletion A →+* (C ⊗[A] localCompletion A) ⧸ p :=
    (Ideal.Quotient.mk p).comp
      (Algebra.TensorProduct.includeRight : localCompletion A →ₐ[A] C ⊗[A] localCompletion A)
  have hf : f.FiniteType := by
    have h1 : (algebraMap (localCompletion A) (localCompletion A ⊗[A] C)).FiniteType :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    have h2 : f = ((Ideal.Quotient.mk p).comp
        (Algebra.TensorProduct.comm A (localCompletion A) C).toRingEquiv.toRingHom).comp
        (algebraMap (localCompletion A) (localCompletion A ⊗[A] C)) := by
      ext x; simp [f]
    rw [h2]
    refine (RingHom.FiniteType.of_surjective _ fun y => ?_).comp h1
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨w, rfl⟩ := (Algebra.TensorProduct.comm A (localCompletion A) C).surjective z
    exact ⟨w, rfl⟩
  let _ : Algebra (localCompletion A) ((C ⊗[A] localCompletion A) ⧸ p) := f.toAlgebra
  have hftq : Algebra.FiniteType (localCompletion A) ((C ⊗[A] localCompletion A) ⧸ p) := hf
  exact isN1_of_isGrothendieckRing_of_finiteType (isGrothendieckRing_of_isAdicComplete _) hftq
    ((DartLean.IsJ2.of_isAdicComplete _).of_finiteType hftq) _

end

/-! ## Stage 6 — membership in `I S` is detected at the associated primes of `R/I`, flatly

Stage S6. This is the part of Stacks [05DZ](https://stacks.math.columbia.edu/tag/05DZ)-style "associated
primes under flat base change" (Stacks Lemma 10.65.3) that Lemma 10.162.12 actually uses, in an
element-wise form that never mentions associated primes of `S`.

Proof sketch.  `R ⧸ I → ∏_{𝔭 ∈ Ass(R/I)} (R ⧸ I)_𝔭` is injective: a nonzero `m̄` has
`ann(m̄) ⊆ 𝔭` for some associated `𝔭` (`exists_le_isAssociatedPrime_of_isNoetherianRing`), so it
survives in `(R/I)_𝔭`; the product is finite (`associatedPrimes.finite`).  Tensoring with the flat
`S` keeps it injective; `S ⊗_R R/I ≅ S ⧸ IS` (`Algebra.TensorProduct.quotIdealMapEquivQuotTensor`)
and `S ⊗_R (R/I)_𝔭` is the localization of `S ⧸ IS` at `R ∖ 𝔭`, in which the image of `s` vanishes
iff some `w ∉ 𝔭` has `w s ∈ IS`. -/

/-- For a Noetherian `R` and an `R`-module `N`, the canonical map from `N` to the product of its
localizations at the associated primes of `N` is injective. -/
theorem injective_pi_localizedModule_associatedPrimes {R N : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommGroup N] [Module R N] :
    Function.Injective (LinearMap.pi fun 𝔭 : associatedPrimes R N =>
      LocalizedModule.mkLinearMap 𝔭.val.primeCompl N) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro n hn
  by_contra hne
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R n hne
  have h0 := congrFun (LinearMap.mem_ker.mp hn) ⟨P, hP⟩
  simp only [LinearMap.pi_apply, LocalizedModule.mkLinearMap_apply, Pi.zero_apply] at h0
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
  obtain ⟨c, hc⟩ := h0
  simp only [one_smul, smul_zero] at hc
  exact c.property (hle (by rw [Submodule.mem_colon_singleton, Submodule.mem_bot]; exact hc))

/-- **Stage S6.**  Let `S` be a flat algebra over a Noetherian ring `R`, `I ⊆ R` an ideal.  If for
each associated prime `𝔭` of `R ⧸ I` some `w ∉ 𝔭` has `w • s ∈ I S`, then `s ∈ I S`. -/
theorem mem_map_of_forall_mem_associatedPrimes {R S : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (I : Ideal R) (s : S)
    (h : ∀ 𝔭 ∈ associatedPrimes R (R ⧸ I), ∃ w ∉ 𝔭,
      algebraMap R S w * s ∈ I.map (algebraMap R S)) :
    s ∈ I.map (algebraMap R S) := by
  classical
  set N := R ⧸ I
  set P := ∀ 𝔭 : associatedPrimes R N, LocalizedModule 𝔭.val.primeCompl N
  have : Fintype (associatedPrimes R N) := (associatedPrimes.finite R N).fintype
  let f : N →ₗ[R] P := LinearMap.pi fun 𝔭 => LocalizedModule.mkLinearMap 𝔭.val.primeCompl N
  have hf : Function.Injective (f.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap f injective_pi_localizedModule_associatedPrimes
  -- `I` kills `P`.
  have hkill : ∀ i ∈ I, ∀ z : P, i • z = 0 := by
    intro i hi z
    funext 𝔭
    change i • z 𝔭 = 0
    induction z 𝔭 using LocalizedModule.induction_on with
    | h m c =>
      rw [LocalizedModule.smul'_mk]
      obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right _ hi), LocalizedModule.zero_mk]
  -- Elements of `I S` tensor to zero against `P`.
  have hIS : ∀ t ∈ I.map (algebraMap R S), ∀ z : P, t ⊗ₜ[R] z = 0 := by
    intro t ht z
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map] at ht
    refine Submodule.smul_induction_on ht (fun i hi t _ => ?_) (fun a b ha hb => ?_)
    · rw [TensorProduct.smul_tmul, hkill i hi, TensorProduct.tmul_zero]
    · rw [TensorProduct.add_tmul, ha, hb, add_zero]
  have hzero : f.lTensor S (s ⊗ₜ[R] (1 : N)) = 0 := by
    rw [LinearMap.lTensor_tmul, ← Finset.univ_sum_single (f 1), TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun 𝔭 _ => ?_
    obtain ⟨w, hw, hws⟩ := h 𝔭.val 𝔭.property
    let w' : 𝔭.val.primeCompl := ⟨w, hw⟩
    have hf1 : f 1 𝔭 = w • LocalizedModule.mk (1 : N) w' := by
      change LocalizedModule.mkLinearMap _ _ (1 : N) = _
      rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp only [one_smul]; rfl⟩
    rw [hf1, Pi.single_smul, ← TensorProduct.smul_tmul,
      Algebra.smul_def]
    exact hIS _ hws _
  have h1 : s ⊗ₜ[R] (1 : N) = 0 := hf (hzero.trans (LinearMap.map_zero _).symm)
  have h2 := congrArg (TensorProduct.tensorQuotEquivQuotSMul S I) h1
  rw [show (1 : N) = Ideal.Quotient.mk I 1 from rfl, TensorProduct.tensorQuotEquivQuotSMul_tmul_mk,
    one_smul, LinearEquiv.map_zero, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h2
  exact h2

section

open IsLocalRing
open scoped nonZeroDivisors

section Helpers

variable {A : Type u} [CommRing A]

/-- If `p/1 ∈ J A_𝔭`, then some `w ∉ 𝔭` has `w p ∈ J`. -/
theorem exists_mul_mem_of_algebraMap_mem_map_atPrime (𝔭 : Ideal A) [𝔭.IsPrime] {J : Ideal A}
    {p : A} (h : algebraMap A (Localization.AtPrime 𝔭) p ∈
      J.map (algebraMap A (Localization.AtPrime 𝔭))) :
    ∃ w ∉ 𝔭, w * p ∈ J := by
  rw [← IsLocalization.mk'_one (M := 𝔭.primeCompl), IsLocalization.mk'_mem_map_algebraMap_iff]
    at h
  obtain ⟨w, hw, hwp⟩ := h
  exact ⟨w, hw, hwp⟩

/-- If a finitely generated ideal `I` satisfies `I A_𝔭 ≤ J A_𝔭`, then some `w ∉ 𝔭` has
`w I ≤ J`. -/
theorem exists_span_mul_le_of_map_le_atPrime (𝔭 : Ideal A) [𝔭.IsPrime] {I J : Ideal A}
    (hI : I.FG) (h : I.map (algebraMap A (Localization.AtPrime 𝔭)) ≤
      J.map (algebraMap A (Localization.AtPrime 𝔭))) :
    ∃ w ∉ 𝔭, Ideal.span {w} * I ≤ J := by
  classical
  obtain ⟨G, rfl⟩ := hI
  have hg : ∀ g ∈ G, ∃ w ∉ 𝔭, w * g ∈ J := fun g hgG =>
    exists_mul_mem_of_algebraMap_mem_map_atPrime 𝔭
      (h (Ideal.mem_map_of_mem _ (Ideal.subset_span hgG)))
  choose! w hw hwJ using hg
  refine ⟨∏ g ∈ G, w g, ?_, ?_⟩
  · exact fun hmem => (Ideal.IsPrime.prod_mem_iff (hp := inferInstance)).mp hmem |>.elim
      fun g ⟨hgG, hg⟩ => hw g hgG hg
  · rw [Ideal.span_singleton_mul_le_iff]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem g hgG =>
      obtain ⟨c, hc⟩ : w g ∣ ∏ g ∈ G, w g := Finset.dvd_prod_of_mem _ hgG
      rw [hc, mul_comm (w g) c, mul_assoc]
      exact J.mul_mem_left _ (hwJ g hgG)
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact J.add_mem ha hb
    | smul r a _ ha => rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ ha

/-- The DVR data used in Stacks 0330: if `A` is a Noetherian domain, `A_𝔭` a DVR and `x ≠ 0`,
there are `a ≠ 0` and `w₂ ∉ 𝔭` with `w₂ 𝔭 ⊆ aA`, and `n`, `w₁ ∉ 𝔭` with `w₁ aⁿ ∈ xA`. -/
theorem exists_uniformizer_data_of_isDiscreteValuationRing [IsDomain A] [IsNoetherianRing A]
    (𝔭 : Ideal A) [𝔭.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime 𝔭)] {x : A}
    (hx0 : x ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ (∃ w₂ ∉ 𝔭, Ideal.span {w₂} * 𝔭 ≤ Ideal.span {a}) ∧
      ∃ (n : ℕ), ∃ w₁ ∉ 𝔭, w₁ * a ^ n ∈ Ideal.span {x} := by
  set L := Localization.AtPrime 𝔭
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl ϖ
  have hassoc : Associated (IsLocalization.mk' L a s) (algebraMap A L a) := by
    refine ⟨(IsLocalization.map_units L s).unit, ?_⟩
    simp [IsLocalization.mk'_spec]
  have hirr : Irreducible (algebraMap A L a) := hassoc.irreducible hϖ
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (map_zero _)
  refine ⟨a, ha0, ?_, ?_⟩
  · apply exists_span_mul_le_of_map_le_atPrime 𝔭 (IsNoetherian.noetherian 𝔭)
    rw [Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr, Ideal.map_span,
      Set.image_singleton]
  · have hinj : Function.Injective (algebraMap A L) :=
      IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
    have hx0' : algebraMap A L x ≠ 0 := by
      rw [ne_eq, ← map_zero (algebraMap A L)]; exact fun h => hx0 (hinj h)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0' hirr
    refine ⟨n, ?_⟩
    apply exists_mul_mem_of_algebraMap_mem_map_atPrime 𝔭
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton', map_pow]
    exact ⟨↑u⁻¹, by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]⟩

/-- If `c` is a non-zero-divisor and `c * z'` is nilpotent, so is `z'`. -/
theorem isNilpotent_of_mul_mem_nonZeroDivisors {B : Type*} [CommRing B] {c z' : B}
    (hc : c ∈ B⁰) (h : IsNilpotent (c * z')) : IsNilpotent z' := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [mul_pow] at hn
  exact (mem_nonZeroDivisors_iff.mp (pow_mem hc n)).2 _ (by rw [mul_comm]; exact hn)

end Helpers

/-! ## Stage 7 — Stacks 10.162.12 (without the "no embedded primes" hypothesis)

Stage S7. Uses the *statement* of S6.

Proof sketch (elementary; no associated primes of `Â` and no Stacks 10.162.11 needed).  Let
`y ∈ Â` be nilpotent.  Fix `𝔭 ∈ Ass(A/xA)`.  From `A_𝔭` a DVR: some `a ∈ 𝔭`, `w₂ ∉ 𝔭` with
`w₂ 𝔭 ⊆ aA` (a uniformizer with cleared denominator; `𝔭` is f.g.), and `n`, `w₁ ∉ 𝔭` with
`w₁ aⁿ ∈ xA` (`x A_𝔭 = 𝔭ⁿ A_𝔭`).  Since `Â ⧸ 𝔭Â ≅ (A/𝔭)^∧`
(`localQuotientAdicCompletionAlgEquiv`, `DartLean/Slop/Excellence/GeomRegularFibre.lean`) is reduced, `y ∈ 𝔭Â`, so
`w₂ y = a y₁`; `a` is `Â`-regular (`algebraMap_mem_nonZeroDivisors_of_flat`), so `y₁` is nilpotent;
iterating, `w₂ⁿ y = aⁿ yₙ`, hence `(w₁w₂ⁿ) y ∈ xÂ`.  By S6, `y ∈ xÂ`: `y = x y'` with `y'` again
nilpotent (`x` is `Â`-regular), so `y ∈ ⋂ₖ xᵏ Â = 0` (Krull intersection in the Noetherian local
ring `Â`, `Ideal.iInf_pow_eq_bot_of_isLocalRing`). -/

/-- **Stage S7** (Stacks [0330](https://stacks.math.columbia.edu/tag/0330), Lemma 10.162.12,
variant).  Let `A` be a Noetherian local domain and `0 ≠ x ∈ 𝔪`.  If for every associated prime
`𝔭` of `A ⧸ xA` the localization `A_𝔭` is a DVR and `A ⧸ 𝔭` is analytically unramified, then `A`
is analytically unramified.  (Stacks also assumes that `A ⧸ xA` has no embedded primes; that is
not needed.) -/
@[stacks 0330 "variant: no embedded-primes hypothesis, `R_𝔭` a DVR"]
theorem isReduced_localCompletion_of_associatedPrimes {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] {x : A} (hxm : x ∈ maximalIdeal A) (hx0 : x ≠ 0)
    (hdvr : ∀ (𝔭 : Ideal A) [𝔭.IsPrime], 𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x}) →
      IsDiscreteValuationRing (Localization.AtPrime 𝔭))
    (hred : ∀ (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalRing (A ⧸ 𝔭)],
      𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x}) → IsReduced (localCompletion (A ⧸ 𝔭))) :
    IsReduced (localCompletion A) := by
  set B := localCompletion A
  set φ := algebraMap A B
  have hreg : ∀ {c : A}, c ≠ 0 → φ c ∈ B⁰ := fun hc =>
    algebraMap_mem_nonZeroDivisors_of_flat ⟨_, mem_nonZeroDivisors_of_ne_zero hc⟩
  -- Key step: every nilpotent of `Â` lies in `xÂ`.
  have key : ∀ z : B, IsNilpotent z → z ∈ (Ideal.span {x}).map φ := by
    intro z hz
    refine mem_map_of_forall_mem_associatedPrimes _ z fun 𝔭 h𝔭 => ?_
    have h𝔭p : 𝔭.IsPrime := (show IsAssociatedPrime 𝔭 (A ⧸ Ideal.span {x}) from h𝔭).isPrime
    have := hdvr 𝔭 h𝔭
    have : Nontrivial (A ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.mpr h𝔭p.ne_top
    have : IsLocalRing (A ⧸ 𝔭) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have := hred 𝔭 h𝔭
    -- nilpotents of `Â` lie in `𝔭Â`, since `Â ⧸ 𝔭Â ≅ (A/𝔭)^∧` is reduced
    have hnil𝔭 : ∀ z : B, IsNilpotent z → z ∈ 𝔭.map φ := by
      intro z hz
      have : IsReduced (B ⧸ 𝔭.map φ) :=
        isReduced_of_algEquiv (localQuotientAdicCompletionAlgEquiv 𝔭)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (hz.map (Ideal.Quotient.mk (𝔭.map φ))).eq_zero
    obtain ⟨a, ha0, ⟨w₂, hw₂, hw₂a⟩, n, w₁, hw₁, hw₁x⟩ :=
      exists_uniformizer_data_of_isDiscreteValuationRing 𝔭 hx0
    have step : ∀ z : B, IsNilpotent z → ∃ z₁ : B, IsNilpotent z₁ ∧ φ w₂ * z = φ a * z₁ := by
      intro z hz
      have hmem : φ w₂ * z ∈ (Ideal.span {a}).map φ := by
        refine Ideal.map_mono hw₂a ?_
        rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hnil𝔭 z hz)
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
      obtain ⟨z₁, hz₁⟩ := hmem
      refine ⟨z₁, isNilpotent_of_mul_mem_nonZeroDivisors (hreg ha0) ?_, by rw [← hz₁, mul_comm]⟩
      rw [mul_comm, hz₁]
      exact (Commute.all _ _).isNilpotent_mul_left hz
    have iter : ∀ k : ℕ, ∀ z : B, IsNilpotent z →
        ∃ z' : B, IsNilpotent z' ∧ φ w₂ ^ k * z = φ a ^ k * z' := by
      intro k
      induction k with
      | zero => exact fun z hz => ⟨z, hz, by simp⟩
      | succ k ih =>
        intro z hz
        obtain ⟨z', hz', he⟩ := ih z hz
        obtain ⟨z'', hz'', he'⟩ := step z' hz'
        refine ⟨z'', hz'', ?_⟩
        linear_combination (φ w₂) * he + φ a ^ k * he'
    obtain ⟨z', -, he⟩ := iter n z hz
    refine ⟨w₁ * w₂ ^ n, fun hmem => ?_, ?_⟩
    · rcases h𝔭p.mem_or_mem hmem with h | h
      · exact hw₁ h
      · exact hw₂ (h𝔭p.mem_of_pow_mem _ h)
    · rw [map_mul, map_pow, mul_assoc, he, ← mul_assoc, ← map_pow, ← map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hw₁x)
  have hdiv : ∀ z : B, IsNilpotent z → ∃ z' : B, IsNilpotent z' ∧ z = φ x * z' := by
    intro z hz
    have hmem := key z hz
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
    obtain ⟨z', hz'⟩ := hmem
    refine ⟨z', isNilpotent_of_mul_mem_nonZeroDivisors (hreg hx0) ?_, by rw [← hz', mul_comm]⟩
    rw [mul_comm, hz']
    exact hz
  have hpow : ∀ k : ℕ, ∀ z : B, IsNilpotent z → z ∈ Ideal.span {φ x} ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      obtain ⟨z', hz', rfl⟩ := hdiv z hz
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ih z' hz')
  have hne : Ideal.span {φ x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    exact (mem_maximalIdeal x).mp hxm (isUnit_of_map_unit φ x hu)
  refine ⟨fun z hz => ?_⟩
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne
  have : z ∈ ⨅ k : ℕ, Ideal.span {φ x} ^ k := Submodule.mem_iInf _ |>.mpr fun k => hpow k z hz
  rwa [hbot, Ideal.mem_bot] at this

end

section

open scoped nonZeroDivisors

/-! ## Stage 4 — N-1 for all finite-type domain extensions gives N-2 (no J-2 needed)

Stage S4. `P139.isJapanese_of_isN1` (`DartLean/Slop/Excellence/UniversallyJapanese.lean`, Stacks
[0351](https://stacks.math.columbia.edu/tag/0351)) threads a J-2 hypothesis through, which is
unavailable here, and does not record injectivity of the structure map.  Its proof works verbatim
without J-2: the auxiliary `B = A[b₁,…,bₙ] ⊆ L` is a finite-type `R`-domain, and `R → B` is
injective because `R → A → L` is.  Copy the proof, dropping J-2 and adding the injectivity. -/

/-- **Stage S4.**  If every finite-type `R`-algebra domain `S` into which `R` injects is N-1, then
every such domain is Japanese (N-2). -/
@[stacks 0351 "variant: only domain extensions of `R`, no J-2"]
theorem P139.isJapanese_of_forall_isN1_of_injective {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [IsDomain A] (hft : Algebra.FiniteType R A)
    (hinj : Function.Injective (algebraMap R A))
    (hN1 : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S], Algebra.FiniteType R S →
      Function.Injective (algebraMap R S) → IsN1 S) :
    P138.IsJapanese A := by
  intro L _ _ _ _ hfin
  have : FiniteDimensional (FractionRing A) L := hfin
  obtain ⟨s, b, hb_int⟩ := FiniteDimensional.exists_is_basis_integral A (FractionRing A) L
  set B := Algebra.adjoin A (Set.range b) with hBdef
  have hBfg : (Subalgebra.toSubmodule B).FG :=
    fg_adjoin_of_finite (Set.finite_range b) (by rintro _ ⟨i, rfl⟩; exact hb_int i)
  have hBfin : Module.Finite A B := Module.Finite.of_fg hBfg
  have hBft : Algebra.FiniteType A B := inferInstance
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A _)
  -- `L` is the fraction field of `B`.
  have hBfr : IsFractionRing B L := by
    refine IsFractionRing.of_field B L fun z => ?_
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (A⁰)
      (fun i : s => b.repr z i)
    simp only [IsLocalization.IsInteger] at hd
    choose a ha using hd
    have key : algebraMap A L (d : A) * z = ∑ i, (a i) • (b i) := by
      conv_lhs => rw [← b.sum_repr z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Algebra.smul_def, ← smul_assoc, ← ha i, algebraMap_smul]
    have hdne : algebraMap A L (d : A) ≠ 0 :=
      (map_ne_zero_iff _ hAL).mpr (nonZeroDivisors.coe_ne_zero d)
    have hmem : algebraMap A L (d : A) * z ∈ B := by
      rw [key]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ ?_ _
      rw [hBdef]
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    have heq : z = (algebraMap A L (d : A) * z) / (algebraMap A L (d : A)) := by
      rw [mul_comm, mul_div_assoc, div_self hdne, mul_one]
    exact ⟨⟨_, hmem⟩, ⟨_, B.algebraMap_mem (d : A)⟩, heq⟩
  -- `B` is a finite-type `R`-algebra domain into which `R` injects, so it is N-1.
  let _ : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have hAB : Function.Injective (algebraMap A B) := fun x y hxy =>
    hAL (congrArg (Subtype.val : B → L) hxy)
  have hRB : Function.Injective (algebraMap R B) := hAB.comp hinj
  have hN1B : Module.Finite B (integralClosure B L) :=
    hN1 B (Algebra.FiniteType.trans hft hBft) hRB L
  -- The integral closure of `A` in `L` *is* the integral closure of `B` in `L`.
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hcarrier : integralClosure A L = Subalgebra.restrictScalars A (integralClosure B L) := by
    apply SetLike.ext
    intro x
    simp only [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans x hx⟩
  have hfgA : ((Subalgebra.toSubmodule (integralClosure B L)).restrictScalars A).FG :=
    (Module.Finite.iff_fg.mp hN1B).restrictScalars
  rw [hcarrier]
  exact Module.Finite.of_fg hfgA

end

/-! ## Stage 5 — in a Noetherian normal domain, `R_𝔭` is a DVR for `𝔭 ∈ Ass(R/xR)`

Stage S5. Stacks [031T](https://stacks.math.columbia.edu/tag/031T) (Algebra, Lemma 10.157.6(1)): for `R` a
Noetherian normal domain and `a ≠ 0`, `R/aR` has no embedded primes and all associated primes have
height 1.  The form needed downstream is the core of its proof.

Proof sketch.  Localize (`R_𝔭` is again a Noetherian integrally closed domain,
`isIntegrallyClosed_localization_of_…` in `DartLean/Slop/CommutativeAlgebra/NormalLocus.lean`; `𝔭 R_𝔭 ∈ Ass(R_𝔭/xR_𝔭)` — the
converse of `mem_associatedPrimes_of_maximalIdeal_mem` there, Stacks 0310).  Then in the local
ring: `𝔪 = (xR : z)` with `z ∉ xR`; `t = z/x` has `t𝔪 ⊆ R`; if `t𝔪 ⊆ 𝔪` then `t` is integral,
so `t ∈ R`, contradiction; hence `t𝔪 = R` and `𝔪 = t⁻¹R` is principal.  This Cayley–Hamilton
argument is already written out inside `isPrincipal_or_exists_isRegularPair`
(`DartLean/Slop/CommutativeAlgebra/NormalityCriterion.lean`) — extract it.  Principal nonzero maximal ideal in a Noetherian
local domain gives a DVR (`IsDiscreteValuationRing.TFAE` / `tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`). -/

/-- **Stage S5.**  In a Noetherian integrally closed domain, the localization at an associated
prime of `R ⧸ xR` (`x ≠ 0`) is a discrete valuation ring. -/
@[stacks 031T "(1), in the form: the localization at an associated prime is a DVR"]
theorem isDiscreteValuationRing_localization_of_mem_associatedPrimes {A : Type u} [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] {x : A} (hx : x ≠ 0)
    (𝔭 : Ideal A) [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime 𝔭) := by
  classical
  -- `𝔭 = (xA : z₀)`
  obtain ⟨-, z, hz⟩ := (isAssociatedPrime_iff (R := A) (M := A ⧸ Ideal.span {x})).mp h𝔭
  obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hmem : ∀ a : A, a ∈ 𝔭 ↔ x ∣ a * z₀ := by
    intro a
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  set C := Localization.AtPrime 𝔭
  have hC : IsIntegrallyClosed C :=
    isIntegrallyClosed_of_isLocalization C 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  have hinj : Function.Injective (algebraMap A C) :=
    IsLocalization.injective C 𝔭.primeCompl_le_nonZeroDivisors
  have hx0' : algebraMap A C x ≠ 0 := fun h ↦ hx (hinj (by rw [h, map_zero]))
  -- `𝔪_C = (xC : z₀)`
  have hmemC : ∀ c : C, c ∈ IsLocalRing.maximalIdeal C ↔
      algebraMap A C x ∣ c * algebraMap A C z₀ := by
    intro c
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl c
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff C 𝔭,
      ← (IsLocalization.map_units C s).dvd_mul_right,
      show IsLocalization.mk' C a s * algebraMap A C z₀ * algebraMap A C (s : A) =
        algebraMap A C (a * z₀) by
          rw [mul_right_comm, IsLocalization.mk'_spec, map_mul], hmem]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨algebraMap A C b, by rw [hb, map_mul]⟩
    · rintro ⟨d, hd⟩
      obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl d
      have h1 : algebraMap A C (a * z₀ * t) = algebraMap A C (x * b) := by
        rw [map_mul, hd, map_mul, mul_assoc, IsLocalization.mk'_spec_mk]
      obtain ⟨u, hu'⟩ := (IsLocalization.eq_iff_exists 𝔭.primeCompl C).mp h1
      have hx : x ∣ (u * t * a) * z₀ := ⟨u * b, by linear_combination hu'⟩
      have hmem' := (hmem _).mpr hx
      rw [(hmem a).symm]
      rcases Ideal.IsPrime.mem_or_mem ‹_› hmem' with h | h
      · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
        exacts [absurd h u.property, absurd h t.property]
      · exact h
  have hprin := maximalIdeal_isPrincipal_of_forall_mem_iff_dvd hx0' hmemC
  have : IsPrincipalIdealRing C :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain C).out 5 1).mp hprin
  refine { not_a_field' := fun hbot ↦ hx0' ?_ }
  have : algebraMap A C x ∈ IsLocalRing.maximalIdeal C :=
    (hmemC _).mpr (dvd_mul_right _ _)
  rw [hbot] at this
  exact this

section

open IsLocalRing

/-! ## Assembly

1. `isJapanese_of_isReduced_localCompletion`: a Noetherian local char-0 domain `A` which is
   analytically unramified has every finite-type domain extension `C ⊇ A` Japanese (S3 + S4).
2. `isReduced_localCompletion_of_isIntegrallyClosed`: a normal Noetherian local domain, not a
   field, all of whose quotients `A ⧸ 𝔭` (`𝔭 ≠ 0`) are analytically unramified, is analytically
   unramified (S5 + S7). -/

/-- **Universal Japanese-ness over an analytically unramified char-0 local domain**, for domain
extensions.  (Nagata, *Local Rings* (36.x) / Marot 1975 in the special case where only the generic
formal fibre matters.) -/
theorem isJapanese_of_isReduced_localCompletion {A C : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [CharZero A] (hA : IsReduced (localCompletion A))
    [CommRing C] [IsDomain C] [Algebra A C] (hft : Algebra.FiniteType A C)
    (hinj : Function.Injective (algebraMap A C)) : P138.IsJapanese C :=
  P139.isJapanese_of_forall_isN1_of_injective hft hinj fun _ _ _ _ hS hSinj =>
    isN1_of_isReduced_localCompletion_of_finiteType hA hS hSinj

/-- An associated prime of `A ⧸ xA` contains `x`. -/
theorem mem_of_mem_associatedPrimes_span_singleton {A : Type u} [CommRing A] {x : A}
    {𝔭 : Ideal A} (h : 𝔭 ∈ associatedPrimes A (A ⧸ Ideal.span {x})) : x ∈ 𝔭 := by
  have hle := IsAssociatedPrime.annihilator_le h
  rw [Submodule.annihilator_top, Ideal.annihilator_quotient] at hle
  exact hle (Ideal.mem_span_singleton_self x)

/-- **A normal Noetherian local domain whose proper quotients by primes are analytically
unramified is itself analytically unramified** (S5 + S7; Stacks
[0330](https://stacks.math.columbia.edu/tag/0330) + [031T](https://stacks.math.columbia.edu/tag/031T)). -/
theorem isReduced_localCompletion_of_isIntegrallyClosed {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (hne : maximalIdeal A ≠ ⊥)
    (hred : ∀ (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalRing (A ⧸ 𝔭)], 𝔭 ≠ ⊥ →
      IsReduced (localCompletion (A ⧸ 𝔭))) :
    IsReduced (localCompletion A) := by
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine isReduced_localCompletion_of_associatedPrimes hxm hx0
    (fun 𝔭 _ h𝔭 => isDiscreteValuationRing_localization_of_mem_associatedPrimes hx0 𝔭 h𝔭)
    (fun 𝔭 _ _ h𝔭 => hred 𝔭 ?_)
  rintro rfl
  exact hx0 ((Ideal.mem_bot).mp (mem_of_mem_associatedPrimes_span_singleton h𝔭))

end

end DartLean
