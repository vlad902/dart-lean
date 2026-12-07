module

public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Injectivity.UtumiSelfInjective
public import DartLean.Slop.Injectivity.UtumiUnitRegular
public import DartLean.Slop.Regular.GoodearlBergmanRegular
public import DartLean.Slop.Regular.StableRange
public import DartLean.Slop.RingTheorems.T_38
public import DartLean.Slop.RingProperties.P_41.Meta

@[expose] public section

universe u

namespace DartLean

/-! # A regular left CS Dedekind-finite ring is unit-regular (Goodearl 13.17–13.23)

Goodearl, *Von Neumann Regular
Rings*, Corollary 13.23: a continuous regular ring is unit-regular.  The proof splits `R` along
the largest abelian central idempotent `u` (`exists_isAbelianAt_central_idempotent`):

* the corner `uRu` is abelian regular, hence strongly regular, hence unit-regular (`T_38`);
* the corner `(1-u)R(1-u)` is regular, left CS (a **central** corner of a CS ring is CS:
  `Corner.isCSRing_of_central`), has no nonzero abelian central idempotent, hence is left
  self-injective (Goodearl 13.18, `injective_of_isCSRing_of_no_abelian_central`); it is
  Dedekind-finite as a corner of a Dedekind-finite ring, so it is unit-regular (Goodearl 9.17,
  `UtumiUnitRegular.exists_unit_sub_mul_mul_mem_jacobson` with `J = 0`);
* unit-regularity of both corners of a central idempotent gives unit-regularity of `R`
  (`isUnitRegular_of_central_corners`).

Only **left** CS and Dedekind-finiteness are used. -/

variable {R : Type u} [Ring R]

namespace Corner

section CentralCorrespondence

variable {e : R} (he : IsIdempotentElem e) (hc : ∀ x : R, e * x = x * e)
include hc

/-- For a **central** idempotent, `R·(N ∩ eRe) = N` for every `N ≤ Re` (no fullness needed:
`x = e x e` already lies in the corner). -/
theorem spanIdeal_cornerIdeal_of_central {N : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R)) :
    spanIdeal he (cornerIdeal he N) = N := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact (mem_cornerIdeal he).1 hq
  have hxe : x * e = x := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hN hx)
  have hmem : x ∈ Subsemigroup.corner e :=
    (Subsemigroup.mem_corner_iff he).2 ⟨by rw [hc, hxe], hxe⟩
  exact val_mem_spanIdeal he (cornerIdeal he N) (q := ⟨x, hmem⟩) ((mem_cornerIdeal he).2 hx)

theorem cornerIdeal_ne_bot_of_central {N : Ideal R} (hN : N ≤ Ideal.span ({e} : Set R))
    (h0 : N ≠ ⊥) : cornerIdeal he N ≠ ⊥ := fun h => h0 (by
  rw [← spanIdeal_cornerIdeal_of_central he hc hN, h, spanIdeal_bot])

theorem isEssentialIn_cornerIdeal_of_central {K : Ideal he.Corner} {E : Ideal R}
    (hE : E ≤ Ideal.span ({e} : Set R)) (h : IsEssentialIn (spanIdeal he K) E) :
    IsEssentialIn K (cornerIdeal he E) := by
  refine ⟨by rw [← cornerIdeal_spanIdeal he K]; exact cornerIdeal_mono he h.le,
    fun L hL hL0 hcon => ?_⟩
  have hLE : spanIdeal he L ≤ E := by
    rw [← spanIdeal_cornerIdeal_of_central he hc hE]
    exact spanIdeal_mono he hL
  have hne := h.2 (spanIdeal he L) hLE (spanIdeal_ne_bot he hL0)
  have hle : spanIdeal he K ⊓ spanIdeal he L ≤ Ideal.span ({e} : Set R) :=
    le_trans inf_le_left (spanIdeal_le_span_self he K)
  refine cornerIdeal_ne_bot_of_central he hc hle hne ?_
  rw [cornerIdeal_inf, cornerIdeal_spanIdeal, cornerIdeal_spanIdeal, hcon]

theorem isCompl_cornerIdeal_of_central {E E₂ : Ideal R} (hE : E ≤ Ideal.span ({e} : Set R))
    (hE₂ : E₂ ≤ Ideal.span ({e} : Set R)) (h1 : E ⊓ E₂ = ⊥)
    (h2 : E ⊔ E₂ = Ideal.span ({e} : Set R)) :
    IsCompl (cornerIdeal he E) (cornerIdeal he E₂) := by
  constructor
  · rw [disjoint_iff, ← cornerIdeal_inf, h1, cornerIdeal_bot]
  · rw [codisjoint_iff]
    have hsup : spanIdeal he (cornerIdeal he E ⊔ cornerIdeal he E₂)
        = Ideal.span ({e} : Set R) := by
      rw [spanIdeal_sup, spanIdeal_cornerIdeal_of_central he hc hE,
        spanIdeal_cornerIdeal_of_central he hc hE₂, h2]
    calc cornerIdeal he E ⊔ cornerIdeal he E₂
        = cornerIdeal he (spanIdeal he (cornerIdeal he E ⊔ cornerIdeal he E₂)) :=
          (cornerIdeal_spanIdeal he _).symm
      _ = ⊤ := by rw [hsup, cornerIdeal_span_self]

/-- **A central corner of a left CS ring is left CS** (the `MP_7` analogue of `Corner.isCSRing`
for central rather than full idempotents; `MP_7 P_110` itself is false). -/
theorem isCSRing_of_central (h : IsCSRing R) : IsCSRing he.Corner := by
  intro K
  obtain ⟨E, E₂, hess, h1, h2⟩ := exists_isEssentialIn_inf_sup_of_isCS h
    (IsIdempotentElem.isCompl_span_singleton_one_sub he) (spanIdeal_le_span_self he K)
  have hE : E ≤ Ideal.span ({e} : Set R) := h2 ▸ le_sup_left
  have hE₂ : E₂ ≤ Ideal.span ({e} : Set R) := h2 ▸ le_sup_right
  exact ⟨cornerIdeal he E, ⟨cornerIdeal he E₂, isCompl_cornerIdeal_of_central he hc hE hE₂ h1 h2⟩,
    isEssentialIn_cornerIdeal_of_central he hc hE hess⟩

/-- An element of a central corner `eRe` that is central in `eRe` is central in `R`. -/
theorem val_mem_center_of_central {q : he.Corner} (hq : q ∈ Set.center he.Corner) :
    q.val ∈ Set.center R := by
  rw [Semigroup.mem_center_iff] at hq ⊢
  intro r
  have hpr := congrArg Subtype.val (hq (embed he r))
  simp only [coe_mul, coe_embed] at hpr
  have h1 : e * r * e * q.val = r * q.val := by
    rw [mul_assoc (e * r), e_mul_coe he q, hc r, mul_assoc, e_mul_coe he q]
  have h2 : q.val * (e * r * e) = q.val * r := by
    rw [← mul_assoc, ← mul_assoc, coe_mul_e he q, mul_assoc, ← hc r, ← mul_assoc,
      coe_mul_e he q]
  rw [← h1, ← h2, hpr]

end CentralCorrespondence

end Corner

/-! ## Gluing unit-regularity across a central idempotent -/

section Glue

variable {u : R} (hu : IsIdempotentElem u) (hc : ∀ x : R, u * x = x * u)
include hc

omit hc in
theorem corner_mul_corner_one_sub (x : hu.Corner) (y : hu.one_sub.Corner) : x.val * y.val = 0 := by
  rw [← Corner.coe_mul_e hu x, ← Corner.e_mul_coe hu.one_sub y]
  rw [show x.val * u * ((1 - u) * y.val) = x.val * (u * (1 - u)) * y.val by noncomm_ring, mul_sub,
    mul_one, hu.eq, sub_self, mul_zero, zero_mul]

omit hc in
theorem corner_one_sub_mul_corner (x : hu.Corner) (y : hu.one_sub.Corner) : y.val * x.val = 0 := by
  rw [← Corner.e_mul_coe hu x, ← Corner.coe_mul_e hu.one_sub y]
  rw [show y.val * (1 - u) * (u * x.val) = y.val * ((1 - u) * u) * x.val by noncomm_ring, sub_mul,
    one_mul, hu.eq, sub_self, mul_zero, zero_mul]

/-- **Unit-regularity glues across a central idempotent**: if both corners `uRu` and
`(1-u)R(1-u)` of a central idempotent `u` are unit-regular, so is `R`. -/
theorem isUnitRegular_of_central_corners (h1 : IsUnitRegular hu.Corner)
    (h2 : IsUnitRegular hu.one_sub.Corner) : IsUnitRegular R := by
  have o1 := corner_mul_corner_one_sub hu
  have o2 := corner_one_sub_mul_corner hu
  intro a
  set P := Corner.embed hu a with hP
  set Q := Corner.embed hu.one_sub a with hQ
  obtain ⟨w₁, hw₁⟩ := h1 P
  obtain ⟨w₂, hw₂⟩ := h2 Q
  have ha : a = P.val + Q.val := by
    simp only [hP, hQ, Corner.coe_embed]
    rw [hc a, mul_assoc, hu.eq]
    have : (1 - u) * a = a * (1 - u) := by rw [sub_mul, mul_sub, hc a, one_mul, mul_one]
    rw [this, mul_assoc, hu.one_sub.eq]
    noncomm_ring
  have hu1 : (w₁ * w₁⁻¹ : hu.Corner).val + (w₂ * w₂⁻¹ : hu.one_sub.Corner).val = 1 := by
    simp [Corner.coe_one]
  have hu2 : (w₁⁻¹ * w₁ : hu.Corner).val + (w₂⁻¹ * w₂ : hu.one_sub.Corner).val = 1 := by
    simp [Corner.coe_one]
  refine ⟨⟨(w₁ : hu.Corner).val + (w₂ : hu.one_sub.Corner).val,
    ((w₁⁻¹ : hu.Cornerˣ) : hu.Corner).val + ((w₂⁻¹ : hu.one_sub.Cornerˣ) : hu.one_sub.Corner).val,
    ?_, ?_⟩, ?_⟩
  · refine Eq.trans ?_ hu1
    simp only [Corner.coe_mul, mul_add, add_mul, o1, o2, add_zero, zero_add]
  · refine Eq.trans ?_ hu2
    simp only [Corner.coe_mul, mul_add, add_mul, o1, o2, add_zero, zero_add]
  · have e1 := congrArg Subtype.val hw₁
    have e2 := congrArg Subtype.val hw₂
    simp only [Corner.coe_mul] at e1 e2
    rw [ha]
    simp only [mul_add, add_mul, o1, o2, add_zero, zero_add]
    rw [← Corner.coe_mul hu.one_sub Q, o2, ← Corner.coe_mul hu P, o1, zero_add, add_zero,
      Corner.coe_mul, Corner.coe_mul, ← e1, ← e2]

end Glue

/-! ## The main theorem -/

/-- **A von Neumann regular, left CS, Dedekind-finite ring is unit-regular.**

Goodearl, *Von Neumann Regular Rings*, Corollary 13.23 states this for continuous regular rings
(both sides), where Dedekind-finiteness is automatic; the proof (13.17 splitting + 13.18 +
Theorem 9.17) only uses left CS plus Dedekind-finiteness. -/
theorem isUnitRegular_of_isVonNeumannRegular_of_isCSRing (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hdf : IsDedekindFiniteMonoid R) : IsUnitRegular R := by
  obtain ⟨u, hu, huc, hab, hmax⟩ := exists_isAbelianAt_central_idempotent
    (isSemiprime_of_isVonNeumannRegular hreg)
    (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hreg) hcs
  have hc : ∀ x : R, u * x = x * u := fun x => ((Semigroup.mem_center_iff.mp huc) x).symm
  have hg : IsIdempotentElem (1 - u) := hu.one_sub
  have hgc : ∀ x : R, (1 - u) * x = x * (1 - u) := fun x => by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc x]
  refine isUnitRegular_of_central_corners hu hc ?_ ?_
  · -- the abelian corner `uRu` is strongly regular, hence unit-regular
    have hregA := Corner.isVonNeumannRegular hu hreg
    refine T_38 ⟨hregA, isReduced_of_abelian_of_vonNeumannRegular (fun f hf r => ?_) hregA⟩
    have hf1 : IsIdempotentElem f.val := congrArg Subtype.val hf
    have hcen := hab f.val hf1 (Corner.coe_mul_e hu f)
    exact Subtype.ext ((Semigroup.mem_center_iff.mp hcen r.val).symm)
  · -- the non-abelian corner `(1-u)R(1-u)`
    have hregC := Corner.isVonNeumannRegular hg hreg
    have hcsC := Corner.isCSRing_of_central hg hgc hcs
    have hno : ∀ v : hg.Corner, IsIdempotentElem v → v ∈ Set.center hg.Corner →
        IsAbelianAt v → v = 0 := by
      intro v hv hvc hvab
      have hv1 : IsIdempotentElem v.val := congrArg Subtype.val hv
      have hvc1 := Corner.val_mem_center_of_central hg hgc hvc
      have hvab1 : IsAbelianAt v.val := by
        intro f hf hfv
        have hfg : f * (1 - u) = f := by rw [← hfv, mul_assoc, Corner.coe_mul_e hg v]
        have hmem : f ∈ Subsemigroup.corner (1 - u) :=
          (Subsemigroup.mem_corner_iff hg).2 ⟨by rw [hgc, hfg], hfg⟩
        exact Corner.val_mem_center_of_central hg hgc
          (q := ⟨f, hmem⟩) (hvab ⟨f, hmem⟩ (Subtype.ext hf) (Subtype.ext hfv))
      have h1 := hmax v.val hv1 hvc1 hvab1
      refine Subtype.ext ?_
      change v.val = 0
      calc v.val = v.val * (1 - u) := (Corner.coe_mul_e hg v).symm
        _ = v.val * u * (1 - u) := by rw [h1]
        _ = 0 := by rw [mul_assoc, mul_sub, mul_one, hu.eq, sub_self, mul_zero]
    have hinj := injective_of_isCSRing_of_no_abelian_central hregC hcsC
      (CleanContinuous.isLeftNonsingular_of_isVonNeumannRegular hregC)
      (isSemiprime_of_isVonNeumannRegular hregC) hno
    have hdfC : IsDedekindFiniteMonoid hg.Corner := MP_7_P_41 hg hdf
    intro x
    obtain ⟨w, hw⟩ := UtumiUnitRegular.exists_unit_sub_mul_mul_mem_jacobson hinj hdfC x
    rw [jacobson_eq_bot_of_isVonNeumannRegular hregC, Ideal.mem_bot, sub_eq_zero] at hw
    exact ⟨w, hw⟩

end DartLean
