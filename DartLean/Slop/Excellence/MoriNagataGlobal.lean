module

public import DartLean.Slop.Excellence.MoriNagataLocal

@[expose] public section

/-! # Residue fields of the normalization of a Noetherian domain (global form)

Globalization of `DartLean/Slop/Excellence/MoriNagataLocal.lean`: for a Noetherian domain `B` with fraction field `K`
and a prime `P` of the normalization `B'` (integral closure of `B` in `K`), with `p = P ∩ B`:

* `finite_quotient_integralClosure_fraction_of_isN2` — **Marot's Lemma 1.1** (in the case
  `L = K`): if `B ⧸ p` is N-2 then `B' ⧸ P` is a finite `B`-module.

Proof: localize at `p`.  With `A = B_p` and `A'` its normalization (`= B'_p`,
`IsLocalization.integralClosure`), `Q = P A'` is a maximal ideal of `A'` over `P`, and `A' ⧸ Q` is
finite over `A` (`finite_quotient_integralClosure_of_isMaximal`), i.e. a finite extension field `E`
of `κ(p) = Frac(B ⧸ p)`.  Then `B' ⧸ P ↪ E` lands in the integral closure of `B ⧸ p` in `E`, which
is finite by N-2.
-/

namespace DartLean

universe u

open IsLocalRing

variable {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B]
  {K : Type u} [Field K] [Algebra B K] [IsFractionRing B K]

/-- The last step of Marot's Lemma 1.1, over abstract rings: a ring `M` integral over `B`,
embedded in a finite extension field `E` of `κ(p)` compatibly with `B ⧸ p`, is a finite
`B`-module when `B ⧸ p` is N-2. -/
private theorem finite_of_injective_residueField {B : Type u} [CommRing B] [IsNoetherianRing B]
    (p : Ideal B) [p.IsPrime] (h : IsN2 (B ⧸ p)) {M : Type*} [CommRing M] [Algebra B M]
    [Algebra (B ⧸ p) M] [IsScalarTower B (B ⧸ p) M] (hM : ∀ z : M, IsIntegral B z)
    {E : Type u} [Field E] [Algebra p.ResidueField E] [Module.Finite p.ResidueField E]
    (φ : M →+* E) (hφinj : Function.Injective φ)
    (hφcomm : ∀ b : B ⧸ p, φ (algebraMap (B ⧸ p) M b) =
      algebraMap p.ResidueField E (algebraMap (B ⧸ p) p.ResidueField b)) :
    Module.Finite B M := by
  let _ : Algebra (B ⧸ p) E :=
    ((algebraMap p.ResidueField E).comp (algebraMap (B ⧸ p) p.ResidueField)).toAlgebra
  have : IsScalarTower (B ⧸ p) p.ResidueField E := IsScalarTower.of_algebraMap_eq' rfl
  have hN2 : Module.Finite (B ⧸ p) (integralClosure (B ⧸ p) E) :=
    h p.ResidueField E inferInstance
  have hcomp : (algebraMap (B ⧸ p) E).comp (RingHom.id (B ⧸ p)) = φ.comp (algebraMap (B ⧸ p) M) :=
    RingHom.ext fun b => (hφcomm b).symm
  have hint : ∀ z : M, φ z ∈ integralClosure (B ⧸ p) E := fun z =>
    IsIntegral.map_of_comp_eq (RingHom.id (B ⧸ p)) φ hcomp ((hM z).tower_top (A := B ⧸ p))
  let ℓ : M →ₗ[B ⧸ p] integralClosure (B ⧸ p) E :=
    { toFun z := ⟨φ z, hint z⟩
      map_add' _ _ := Subtype.ext (map_add φ _ _)
      map_smul' c z := Subtype.ext (by
        simp only [Algebra.smul_def, map_mul, hφcomm, RingHom.id_apply]
        rfl) }
  have hℓ : Function.Injective ℓ := fun z w hzw => hφinj (congrArg Subtype.val hzw)
  have : Module.Finite (B ⧸ p) M := Module.Finite.of_injective ℓ hℓ
  exact Module.Finite.trans (B ⧸ p) _

/-- **Marot's Lemma 1.1** for the normalization in the fraction field. -/
theorem finite_quotient_integralClosure_fraction_of_isN2 (P : Ideal (integralClosure B K))
    [P.IsPrime] (h : IsN2 (B ⧸ P.comap (algebraMap B (integralClosure B K)))) :
    Module.Finite B (integralClosure B K ⧸ P) := by
  set p := P.comap (algebraMap B (integralClosure B K)) with hp
  let A := Localization.AtPrime p
  -- `A → K`
  let _ : Algebra A K := (IsLocalization.lift (M := p.primeCompl) (S := A)
    (g := algebraMap B K) fun y => IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      fun h0 => y.property (h0 ▸ p.zero_mem))).toAlgebra
  have : IsScalarTower B A K := IsScalarTower.of_algebraMap_eq fun b =>
    (IsLocalization.lift_eq (M := p.primeCompl) (S := A) _ b).symm
  have : IsFractionRing A K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl A K
  have : IsLocalization (Algebra.algebraMapSubmonoid K p.primeCompl) K := by
    refine IsLocalization.self ?_
    rintro _ ⟨b, hb, rfl⟩
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr
      fun h0 => hb (h0 ▸ p.zero_mem))
  -- the inclusion `B' → A'`
  let ι : integralClosure B K →+* integralClosure A K :=
    { toFun y := ⟨y, IsIntegral.tower_top (A := A) y.property⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  let _ : Algebra (integralClosure B K) (integralClosure A K) := ι.toAlgebra
  have : IsScalarTower (integralClosure B K) (integralClosure A K) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B (integralClosure B K) (integralClosure A K) :=
    IsScalarTower.of_algebraMap_eq fun b =>
      Subtype.ext (by simp [ι, RingHom.algebraMap_toAlgebra])
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure B K) p.primeCompl)
      (integralClosure A K) := IsLocalization.integralClosure (Rf := A) (Sf := K) p.primeCompl
  have hdisj : Disjoint
      (Algebra.algebraMapSubmonoid (integralClosure B K) p.primeCompl : Set (integralClosure B K))
      (P : Set (integralClosure B K)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsP
    exact hs hsP
  set Q := P.map (algebraMap (integralClosure B K) (integralClosure A K)) with hQ
  have hQprime : Q.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ (integralClosure A K) P ‹_› hdisj
  have hQcomap : Q.comap (algebraMap (integralClosure B K) (integralClosure A K)) = P :=
    IsLocalization.under_map_of_isPrime_disjoint _ (integralClosure A K) ‹_› hdisj
  have hQA : Q.comap (algebraMap A (integralClosure A K)) = maximalIdeal A := by
    refine le_antisymm (IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ hQprime.ne_top)) ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := A) p, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq B (integralClosure B K) (integralClosure A K),
      ← Ideal.comap_comap, hQcomap]
  have hQmax : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (fun x => Algebra.IsIntegral.isIntegral x) Q (by rw [hQA]; infer_instance)
  have hfinA : Module.Finite A (integralClosure A K ⧸ Q) :=
    finite_quotient_integralClosure_of_isMaximal (A := A) (K := K) Q
  -- `E = A' ⧸ Q` is a finite extension of `κ(p)`
  have hle : maximalIdeal A ≤ Q.comap (algebraMap A (integralClosure A K)) := hQA.ge
  have := hQmax
  let _ : Field (integralClosure A K ⧸ Q) := Ideal.Quotient.field Q
  let ψ : p.ResidueField →+* (integralClosure A K ⧸ Q) := Ideal.quotientMap Q (algebraMap A (integralClosure A K)) hle
  let _ : Algebra p.ResidueField (integralClosure A K ⧸ Q) :=
    ψ.toAlgebra
  have : IsScalarTower A p.ResidueField (integralClosure A K ⧸ Q) := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hfinκ : Module.Finite p.ResidueField (integralClosure A K ⧸ Q) := Module.Finite.of_restrictScalars_finite A _ _
  -- `B' ⧸ P ↪ (integralClosure A K ⧸ Q)`
  let φ : (integralClosure B K ⧸ P) →+* (integralClosure A K ⧸ Q) :=
    Ideal.quotientMap Q (algebraMap (integralClosure B K) (integralClosure A K)) hQcomap.ge
  have hφinj : Function.Injective φ := Ideal.quotientMap_injective' hQcomap.le
  refine finite_of_injective_residueField p h (fun y => ?_) φ hφinj fun b => ?_
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Algebra.IsIntegral.isIntegral y).map (Ideal.Quotient.mkₐ B P)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    change φ (Ideal.Quotient.mk P (algebraMap B _ b)) = ψ (algebraMap B p.ResidueField b)
    rw [IsScalarTower.algebraMap_apply B A p.ResidueField, IsLocalRing.ResidueField.algebraMap_eq]
    exact congrArg (Ideal.Quotient.mk Q) (Subtype.ext (IsLocalization.lift_eq _ b).symm)

end DartLean
