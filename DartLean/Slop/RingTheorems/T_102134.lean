module

public import DartLean.Slop.RingProperties.P_137.Def
public import DartLean.Slop.RingTheorems.T_101415
public import DartLean.Slop.RingTheorems.T_283
public import DartLean.Slop.RingTheorems.T_286

@[expose] public section

/-! # Principal ACC for J-2 domains with finite normalization

Normalization is finite type and therefore J-2. Being normal, it is Krull by
`T_101415` and satisfies principal ACC. To descend principal ACC, quotient by
the annihilator of the larger generator and use unit reflection for the
induced injective integral map. The same descent argument applies to
commutative rings with zero divisors.

Coykendall, Gotti and Hasenauer, *Hereditary atomicity in integral domains*,
Proposition 6.3, gives the descent argument for domains. The J-2 and N-1
implication uses the project's normal J-2 criterion.
-/

namespace DartLean

private theorem principal_le_of_map_le_of_le {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (hint : f.IsIntegral)
    {I J : Ideal R} (hI : I.IsPrincipal) (hJ : J.IsPrincipal)
    (hle : I ≤ J) (hmap : J.map f ≤ I.map f) : J ≤ I := by
  obtain ⟨a, rfl⟩ := hI
  obtain ⟨b, rfl⟩ := hJ
  obtain ⟨d, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  simp only [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton,
    map_mul] at hmap
  obtain ⟨c, hc⟩ := hmap
  let K : Ideal S := (Submodule.span S {f b}).annihilator
  let g : (R ⧸ K.comap f) →+* (S ⧸ K) := Ideal.quotientMap K f le_rfl
  let : IsLocalHom g := (hint.quotient f).isLocalHom Ideal.quotientMap_injective
  have hK : ∀ x : S, x ∈ K ↔ x * f b = 0 :=
    Submodule.mem_annihilator_span_singleton (f b)
  have hdc : Ideal.Quotient.mk K (f d * c) = 1 := by
    rw [← map_one (Ideal.Quotient.mk K), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, hK]
    linear_combination -hc
  have hu : IsUnit (g (Ideal.Quotient.mk (K.comap f) d)) :=
    isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk K c, by simpa [g, ← map_mul] using hdc⟩
  obtain ⟨inverse, hinverse⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit g _ hu)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective inverse
  have he' : (f d * f e - 1) * f b = 0 := by
    rw [← map_mul, ← map_one f, ← map_sub, ← hK]
    change d * e - 1 ∈ K.comap f
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hinverse, map_one, sub_self]
  apply Ideal.span_singleton_le_span_singleton.mpr
  refine ⟨e, hf ?_⟩
  simp only [map_mul]
  linear_combination -he'

/-- Principal ACC descends along injective integral maps of commutative rings. -/
theorem accPrincipal_of_injective_integral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (hint : f.IsIntegral)
    (hS : P_88.left S) : P_88.left R := by
  let extend (I : {I : Ideal R // I.IsPrincipal}) : {J : Ideal S // J.IsPrincipal} :=
    ⟨I.val.map f, by
      obtain ⟨a, ha⟩ := I.property
      exact ⟨f a, by
        rw [show I.val = Ideal.span {a} from ha, Ideal.map_span, Set.image_singleton]⟩⟩
  refine (InvImage.wf extend hS).mono fun I J hlt => ?_
  exact lt_of_le_not_ge (Ideal.map_mono hlt.le)
    (fun h => hlt.not_ge (principal_le_of_map_le_of_le f hf hint J.property I.property hlt.le h))

/-- A J-2 ring has principal ACC if it embeds integrally into a normal finite-type domain. -/
theorem IsJ2.accPrincipal_of_finiteType {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] [IsIntegrallyClosed S] (hJ : IsJ2 R) (hft : Algebra.FiniteType R S)
    (hf : Function.Injective (algebraMap R S)) (hint : Algebra.IsIntegral R S) : P_88.left R := by
  have hKrull : P_130 S :=
    ⟨CommMagma.to_isCommutative, inferInstance, J2Krull.isKrullDomainPred (hJ.of_finiteType hft)⟩
  exact accPrincipal_of_injective_integral (algebraMap R S) hf
    (algebraMap_isIntegral_iff.mpr hint) (T_283 (T_286 hKrull)).1

/-- A J-2 domain with finite normalization has principal ACC. N-1 supplies the
domain condition, and both hypotheses already supply commutativity. -/
@[dart_ring_theorem]
theorem T_102134 {R : Type u} [Ring R] : P_134 R ∧ P_137 R → P_88.left R := by
  rintro ⟨⟨hcomm, hJ⟩, ⟨_, hdom, hfin⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : IsDomain R := hdom
  let K := FractionRing R
  let S := ↥(integralClosure R K)
  let : Module.Finite R S := hfin
  let : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact hJ.accPrincipal_of_finiteType (S := S) inferInstance
    (FaithfulSMul.algebraMap_injective R S) inferInstance

/-- The opposite-side conclusion of `T_102134`. -/
theorem T_102134_right {R : Type u} [Ring R] : P_134 R ∧ P_137 R → P_88.right R :=
  fun h => RingProperty.right_of_isMulCommutative h.1.1 (T_102134 h)

end DartLean
