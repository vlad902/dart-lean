module

public import DartLean.Slop.RingTheorems.T_100922
public import DartLean.Slop.Injectivity.SPRRegularSelfInjective

@[expose] public section

/-! # Central proper infiniteness for regular CS rings

Goodearl's decomposition separates an abelian regular corner from a self-injective
corner. If the ring is directly infinite, the self-injective corner is as well, so
it contains a nonzero properly infinite central idempotent.
-/

namespace DartLean.CuntzRegular

variable {R : Type*} [Ring R]

/-- A directly infinite regular left CS ring has a nonzero properly infinite
central idempotent. -/
theorem exists_central_pInf_of_not_dedekindFinite (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hdf : ¬ IsDedekindFiniteMonoid R) :
    ∃ c : R, IsIdempotentElem c ∧ c ∈ Set.center R ∧ c ≠ 0 ∧ PInf c := by
  obtain ⟨u, hu, huc, hur, hinj⟩ := SPRRegularSI.exists_split_abelian hreg hcs
  have hucomm (x : R) : u * x = x * u := (Semigroup.mem_center_iff.mp huc x).symm
  let e := 1 - u
  have he : IsIdempotentElem e := hu.one_sub
  have hecomm (x : R) : e * x = x * e := by
    dsimp [e]
    rw [sub_mul, mul_sub, one_mul, mul_one, hucomm]
  have hregC := Corner.isVonNeumannRegular he hreg
  have hcsC := Corner.isCSRing_of_central he hecomm hcs
  have hdfC : ¬ IsDedekindFiniteMonoid he.Corner := fun h =>
    hdf (isDedekindFiniteMonoid_of_isStableRange1 (isStableRange1_of_isUnitRegular
      (isUnitRegular_of_central_corners hu hucomm (T_38 hur)
        (isUnitRegular_of_isVonNeumannRegular_of_isCSRing hregC hcsC h))))
  obtain ⟨x, y, hxy, hyx⟩ : ∃ x y : he.Corner, x * y = 1 ∧ y * x ≠ 1 := by
    by_contra! h
    exact hdfC ⟨fun {a b} hab => h a b hab⟩
  obtain ⟨c, hc, hcent, hc0, -, hpi⟩ :=
    exists_central_pInf (Module.Baer.of_injective hinj) hregC hcsC
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregC)
      (show IsIdempotentElem (1 : he.Corner) from mul_one _)
      (Set.one_mem_center) (one_mul x) (mul_one x) (one_mul y) (mul_one y) hxy hyx
  obtain ⟨s₁, s₂, t₁, t₂, h1, h2, h3, h4, h5, h6, h7, h8, h11, h12, h21, h22⟩ := hpi
  refine ⟨c.val, congrArg Subtype.val hc.eq, Corner.val_mem_center_of_central he hecomm hcent,
    fun h => hc0 (Subtype.ext h), ?_⟩
  exact ⟨s₁.val, s₂.val, t₁.val, t₂.val, congrArg Subtype.val h1, congrArg Subtype.val h2,
    congrArg Subtype.val h3, congrArg Subtype.val h4, congrArg Subtype.val h5,
    congrArg Subtype.val h6, congrArg Subtype.val h7, congrArg Subtype.val h8,
    congrArg Subtype.val h11, congrArg Subtype.val h12, congrArg Subtype.val h21,
    congrArg Subtype.val h22⟩

/-- Proper infiniteness of the image of an idempotent modulo the Jacobson
radical lifts to the idempotent itself. -/
theorem pInf_of_quotient_jacobson {c : R} (hc : IsIdempotentElem c)
    (hpi : PInf (Ideal.Quotient.mk (Ring.jacobson R) c)) : PInf c := by
  let q := Ideal.Quotient.mk (Ring.jacobson R)
  let e := hc.map q
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₁', ha₂, ha₂', hb₁, hb₁', hb₂, hb₂', h11, h12, -, h22⟩ := hpi
  let A₁ : e.Corner := ⟨a₁, (Subsemigroup.mem_corner_iff e).mpr ⟨ha₁, ha₁'⟩⟩
  let A₂ : e.Corner := ⟨a₂, (Subsemigroup.mem_corner_iff e).mpr ⟨ha₂, ha₂'⟩⟩
  let B₁ : e.Corner := ⟨b₁, (Subsemigroup.mem_corner_iff e).mpr ⟨hb₁, hb₁'⟩⟩
  let B₂ : e.Corner := ⟨b₂, (Subsemigroup.mem_corner_iff e).mpr ⟨hb₂, hb₂'⟩⟩
  obtain ⟨s₁, hs₁⟩ := Corner.quotHom_surjective hc A₁
  obtain ⟨s₂, hs₂⟩ := Corner.quotHom_surjective hc A₂
  obtain ⟨t₁, ht₁⟩ := Corner.quotHom_surjective hc B₁
  obtain ⟨t₂, ht₂⟩ := Corner.quotHom_surjective hc B₂
  have hm11 : t₁ * s₁ - 1 ∈ Ring.jacobson hc.Corner := by
    rw [← Corner.ker_quotHom hc, RingHom.mem_ker, map_sub, map_mul, map_one, hs₁, ht₁,
      sub_eq_zero]
    exact Subtype.ext h11
  have hm12 : t₁ * s₂ ∈ Ring.jacobson hc.Corner := by
    rw [← Corner.ker_quotHom hc, RingHom.mem_ker, map_mul, hs₂, ht₁]
    exact Subtype.ext h12
  have hm22 : t₂ * s₂ - 1 ∈ Ring.jacobson hc.Corner := by
    rw [← Corner.ker_quotHom hc, RingHom.mem_ker, map_sub, map_mul, map_one, hs₂, ht₂,
      sub_eq_zero]
    exact Subtype.ext h22
  obtain ⟨s₁, s₂, t₁, t₂, h11, h12, h21, h22⟩ := T100922.lift_cuntz hm11 hm12 hm22
  exact ⟨s₁.val, s₂.val, t₁.val, t₂.val, Corner.mul_val hc s₁, Corner.val_mul hc s₁,
    Corner.mul_val hc s₂, Corner.val_mul hc s₂, Corner.mul_val hc t₁, Corner.val_mul hc t₁,
    Corner.mul_val hc t₂, Corner.val_mul hc t₂, congrArg Subtype.val h11, congrArg Subtype.val h12,
    congrArg Subtype.val h21, congrArg Subtype.val h22⟩

end DartLean.CuntzRegular
