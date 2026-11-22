module

public import DartLean.Slop.Excellence.FlatRegularLocusDescent
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.CompleteLocalJ2

@[expose] public section

universe u

open IsLocalRing

open scoped TensorProduct

namespace DartLean

/-!
# A semilocal G-ring is J-2

Matsumura, *Commutative Ring Theory* (1986), §32, remark after the definition of excellent rings
(p. 260): for a semilocal Noetherian ring, condition (2) (G-ring) implies condition (3) (J-2);
EGA IV 7.8.3 (ii).

Let `R` be a Noetherian ring with finitely many maximal ideals `𝔪`, all of whose local rings have
geometrically regular formal fibres, and let `A` be a finite type `R`-algebra.  For every `𝔪` put
`T_𝔪 = (R_𝔪)^∧` and `A_𝔪' = A ⊗[R] T_𝔪`.  Then

* `A → A_𝔪'` is flat (base change of `R → R_𝔪 → T_𝔪`);
* its fibres `κ(𝔓) ⊗[A] A_𝔪' = κ(𝔓) ⊗[R] T_𝔪` are regular: this is the G-ring hypothesis at
  `𝔪`, upgraded to the finitely generated field `κ(𝔓)` by Stacks [0381]
  (`isRegularRing_tensor_localCompletion_of_isLocalization`);
* every prime `𝔓` of `A` lies under a prime of some `A_𝔪'`: take `𝔪 ⊇ 𝔓 ∩ R`; then
  `κ(𝔓) ⊗[R] T_𝔪 = κ(𝔓) ⊗[R_𝔪] T_𝔪 ≠ 0` as `T_𝔪` is faithfully flat over `R_𝔪`;
* each `A_𝔪'` is J-1, being of finite type over the complete Noetherian local ring `T_𝔪`, which is
  J-2 (Stacks 07PJ(2), `IsJ2.of_isAdicComplete`).

`isClosed_compl_regularLocus_of_flat_of_fiber` then makes the singular locus of `A` closed.

No completion of the semilocal ring itself (as a product of local completions) is needed: the
finitely many local completions are used as a family.
-/

/-- A maximal ideal, as a subtype element, is prime (used to form `Localization.AtPrime m.1`). -/
theorem isPrime_of_subtype_isMaximal {R : Type u} [CommRing R] (m : {m : Ideal R // m.IsMaximal}) :
    m.val.IsPrime :=
  m.property.isPrime

attribute [local instance] isPrime_of_subtype_isMaximal

variable (R : Type u) [CommRing R]

/-- **A semilocal G-ring is J-2** (Matsumura, *Commutative Ring Theory*, p. 260; EGA IV 7.8.3).
Here *semilocal* is "finitely many maximal ideals" and *G-ring* is `IsGrothendieckRing`
(Noetherian, every local ring has geometrically regular formal fibres). -/
theorem isJ2_of_isGrothendieckRing_of_finite_maximal (hG : IsGrothendieckRing R)
    (hfin : {m : Ideal R | m.IsMaximal}.Finite) : IsJ2 R := by
  classical
  obtain ⟨hnoeth, hff⟩ := hG
  intro A _ _ hft
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : Finite {m : Ideal R // m.IsMaximal} := hfin.to_subtype
  let T : {m : Ideal R // m.IsMaximal} → Type u := fun m ↦
    localCompletion (Localization.AtPrime m.val)
  have hflatT : ∀ m, Module.Flat R (T m) := fun m ↦
    Module.Flat.trans R (Localization.AtPrime m.val) (T m)
  have hnoethT : ∀ m, IsNoetherianRing (A ⊗[R] T m) := fun m ↦
    have : IsNoetherianRing (T m ⊗[R] A) := Algebra.FiniteType.isNoetherianRing (T m) _
    isNoetherianRing_of_ringEquiv (T m ⊗[R] A)
      (Algebra.TensorProduct.comm R (T m) A).toRingEquiv
  refine isClosed_compl_regularLocus_of_flat_of_fiber A (fun m ↦ A ⊗[R] T m)
    (fun m P _ ↦ ?_) (fun P hP ↦ ?_) (fun m ↦ ?_)
  · -- regular fibres
    have : Algebra.EssFiniteType R P.ResidueField := Algebra.EssFiniteType.comp R A _
    have h := isRegularRing_tensor_localCompletion_of_isLocalization R m.val.primeCompl
      (Localization.AtPrime m.val) (hff m.val) P.ResidueField
    exact IsRegularRing.of_ringEquiv
      (Algebra.TensorProduct.cancelBaseChange R A A P.ResidueField (T m)).symm.toRingEquiv
  · -- joint surjectivity
    set p : Ideal R := P.comap (algebraMap R A) with hp
    have hpprime : p.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hpprime.ne_top
    let mm : {m : Ideal R // m.IsMaximal} := ⟨m, hm⟩
    refine ⟨mm, ?_⟩
    -- `κ(𝔓)` is an `R_𝔪`-algebra
    have hu : ∀ w : m.primeCompl, IsUnit (algebraMap R P.ResidueField (w : R)) := by
      intro w
      rw [IsScalarTower.algebraMap_apply R A P.ResidueField, isUnit_iff_ne_zero, ne_eq,
        Ideal.algebraMap_residueField_eq_zero]
      intro hw
      exact w.property (hpm hw)
    let _ : Algebra (Localization.AtPrime m) P.ResidueField :=
      (IsLocalization.lift (M := m.primeCompl) (g := algebraMap R P.ResidueField) hu).toAlgebra
    have : IsScalarTower R (Localization.AtPrime m) P.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun s ↦ (IsLocalization.lift_eq hu s).symm
    have : Module.FaithfullyFlat (Localization.AtPrime m) (T mm) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hnt : Nontrivial (P.ResidueField ⊗[Localization.AtPrime m] T mm) := inferInstance
    have hnt' : Nontrivial (P.Fiber (A ⊗[R] T mm)) :=
      ((tensorLocalizationEquiv R m.primeCompl (Localization.AtPrime m) (T mm)
        P.ResidueField).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange R A A P.ResidueField (T mm)).symm.toRingEquiv
        ).symm.toEquiv.nontrivial
    obtain ⟨Q, hQ, hQlo⟩ : Nonempty (P.primesOver (A ⊗[R] T mm)) :=
      ⟨(PrimeSpectrum.primesOverOrderIsoFiber A (A ⊗[R] T mm) P).symm
        (Classical.arbitrary _)⟩
    exact ⟨Q, hQ, hQlo⟩
  · -- J-1 of the base changes: finite type over a complete Noetherian local ring
    have hJ2 : IsJ2 (T m) := DartLean.IsJ2.of_isAdicComplete (T m)
    have h := hJ2 (T m ⊗[R] A) inferInstance
    rw [regularLocus_eq_preimage (Algebra.TensorProduct.comm R (T m) A).toRingEquiv,
      ← Set.preimage_compl]
    exact h.preimage (PrimeSpectrum.continuous_comap _)

end DartLean
