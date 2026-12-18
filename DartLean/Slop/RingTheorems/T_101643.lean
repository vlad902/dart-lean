module

public import DartLean.Slop.Modules.QuotientModuleBridge
public import DartLean.Slop.Regular.OrthogonalLiftRegular
public import DartLean.Slop.RingTheorems.T_100621.VRingSocleDuality
public import DartLean.Slop.RingTheorems.T_102223
public import DartLean.Slop.Socle.VRingSimpleInjective

@[expose] public section

/-! # A left V, right FI-injective ring is right V

The off-diagonal terms of an idempotent are supported on central factors of the
maximal right quotient contained in the base ring. These factors are V on both
sides. A simple right module either sees such a factor or has a strongly regular
annihilator quotient. Strong π-regularity of the base ring follows from
`T_102223`.
-/

namespace DartLean

open MulOpposite VRingQuotientFinite VRingCapturedSupport

namespace VRingCentralDescent

universe u v

variable {B : Type u} {Q : Type v} [Ring B] [Ring Q]

/-- Every module over a quotient of a regular ring that satisfies the quotient
Baer criterion satisfies the base ring Baer criterion as well. -/
private theorem baer_of_regular_quotient (hreg : IsVonNeumannRegular B)
    {I : Ideal B} [I.IsTwoSided] {M : Type u} [AddCommGroup M] [Module B M]
    [Module (B ⧸ I) M] [IsScalarTower B (B ⧸ I) M]
    (h : Module.Baer (B ⧸ I) M) : Module.Baer B M := by
  intro L g
  let q := Ideal.Quotient.mk I
  let K := Ideal.map q L
  let f : L →ₗ[B] K :=
    { toFun := fun x => ⟨q (x : B), Ideal.mem_map_of_mem q x.property⟩
      map_add' := fun x y => Subtype.ext (map_add q (x : B) (y : B))
      map_smul' := fun r x => Subtype.ext (map_mul q r (x : B)) }
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp x.property
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    have hxzero : q x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hxI : (x : B) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hxzero
    obtain ⟨y, hy⟩ := hreg (x : B)
    have hfix : ((x : B) * y) • x = x := Subtype.ext hy.symm
    rw [LinearMap.mem_ker, ← hfix, map_smul, smul_eq_quotient_smul (J := I),
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right y hxI), zero_smul]
  let gK : K →ₗ[B ⧸ I] M := LinearMap.quotientOfRestrictScalars (f.liftOfSurjective hf ⟨g, hker⟩)
  obtain ⟨G, hG⟩ := h K gK
  refine ⟨LinearMap.toSpanSingleton B M (G 1), fun x hx => ?_⟩
  change x • G 1 = g ⟨x, hx⟩
  rw [smul_eq_quotient_smul (J := I)]
  have heval : G (q x) = q x • G 1 := by
    simpa only [smul_eq_mul, mul_one] using G.map_smul (q x) 1
  rw [← heval, hG (q x) (Ideal.mem_map_of_mem q hx)]
  exact LinearMap.equivOfSurjective_apply hf hker (m := ⟨x, hx⟩)

/-- A central corner of an overring that is contained in the image of the
base ring is isomorphic to the corresponding central corner of the base. -/
theorem exists_base_corner (j : B →+* Q) (hj : Function.Injective j)
    {z : Q} (hz : IsIdempotentElem z) (hzc : z ∈ Set.center Q)
    (hcap : ∀ q : Q, z * q ∈ Set.range j) :
    ∃ (e : B) (he : IsIdempotentElem e), e ∈ Set.center B ∧ j e = z ∧
      Nonempty (he.Corner ≃+* hz.Corner) := by
  obtain ⟨e, hez⟩ : z ∈ Set.range j := by simpa only [mul_one] using hcap 1
  have he : IsIdempotentElem e := hj (by rw [map_mul, hez, hz.eq])
  have hec : e ∈ Set.center B := Semigroup.mem_center_iff.mpr fun x =>
    hj (by simpa only [map_mul, hez] using (hzc.comm (j x)).symm.eq)
  let f : he.Corner →+* hz.Corner :=
    { toFun := fun x => ⟨j x.val, (Subsemigroup.mem_corner_iff hz).mpr
          ⟨by rw [← hez, ← map_mul, Corner.mul_val he x],
           by rw [← hez, ← map_mul, Corner.val_mul he x]⟩⟩
      map_zero' := Subtype.ext (map_zero j)
      map_one' := Subtype.ext hez
      map_add' := fun x y => Subtype.ext (map_add j x.val y.val)
      map_mul' := fun x y => Subtype.ext (map_mul j x.val y.val) }
  refine ⟨e, he, hec, hez, ⟨RingEquiv.ofBijective f ⟨?_, ?_⟩⟩⟩
  · intro x y hxy
    exact Subtype.ext (hj (congrArg Subtype.val hxy))
  · intro x
    obtain ⟨b, hb⟩ := hcap x.val
    have hbx : j b = x.val := hb.trans (Corner.mul_val hz x)
    refine ⟨⟨b, (Subsemigroup.mem_corner_iff he).mpr ⟨hj ?_, hj ?_⟩⟩, Subtype.ext hbx⟩
    · rw [map_mul, hez, hbx, Corner.mul_val hz x]
    · rw [map_mul, hez, hbx, Corner.val_mul hz x]

/-- If every off-diagonal term of an idempotent is supported on a central V
factor, every simple module is injective. -/
private theorem P_75_left_of_offDiagonal_cuts (hreg : IsVonNeumannRegular B)
    (hcuts : ∀ (d : B), IsIdempotentElem d → ∀ a : B,
      ∃ (e : B) (he : IsIdempotentElem e), e ∈ Set.center B ∧
        P_75.left he.Corner ∧ e * ((1 - d) * a * d) = (1 - d) * a * d) :
    P_75.left B := by
  intro M _ _
  refine sInf_coatoms_eq_bot_of_baer_quotient (fun J hJ => ?_) M
  let T := B ⧸ (J : Submodule B B)
  let I := Module.annihilator B T
  let A := B ⧸ I
  let q : B →+* A := Ideal.Quotient.mk I
  let : Module A T := Module.quotientAnnihilator
  let : IsScalarTower B A T := (Module.isTorsionBySet_annihilator B T).isScalarTower
  let : IsSimpleModule B T := isSimpleModule_iff_isCoatom.mpr hJ.out
  let : IsSimpleModule A T := by
    let : RingHomSurjective q := ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator B T).semilinearMap Function.bijective_id).mp
      (inferInstance : IsSimpleModule B T)
  refine baer_of_regular_quotient hreg (P75.baer_of_simple (R := A) (Q := T) ?_)
  by_cases h : ∃ (e : B) (he : IsIdempotentElem e),
      e ∈ Set.center B ∧ P_75.left he.Corner ∧ q e ≠ 0
  · obtain ⟨e, he, hec, hV, hqe⟩ := h
    have hqe1 : q e = 1 := by
      have hI : e ∉ I := fun heI => hqe (Ideal.Quotient.eq_zero_iff_mem.mpr heI)
      obtain ⟨t, ht⟩ : ∃ t : T, e • t ≠ 0 := by
        by_contra! hzero
        exact hI (Module.mem_annihilator.mpr hzero)
      have hkill : e - 1 ∈ I := Module.mem_annihilator.mpr fun x => by
        obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective B ht x
        change b • (e • t) = x at hb
        have hfix : e • x = x := calc
          e • x = e • (b • (e • t)) := by rw [hb]
          _ = b • ((e * e) • t) := by
            rw [← mul_smul e b, (hec.comm b).eq, mul_smul, mul_smul]
          _ = x := by rw [he.eq, hb]
        rw [sub_smul, one_smul, hfix, sub_self]
      have hzero : q (e - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hkill
      rwa [map_sub, map_one, sub_eq_zero] at hzero
    let f : he.Corner →+* A :=
      { toFun := fun x => q x.val
        map_zero' := map_zero q
        map_one' := hqe1
        map_add' := fun x y => map_add q x.val y.val
        map_mul' := fun x y => map_mul q x.val y.val }
    apply VRingDual.P_75_left_of_surjective f ?_ hV
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨PIRegularSI.cproj he hec b, ?_⟩
    change q (e * b) = q b
    rw [map_mul, hqe1, one_mul]
  · have hzero (d : B) (hd : IsIdempotentElem d) (a : B) :
        q ((1 - d) * a * d) = 0 := by
      obtain ⟨e, he, hec, hV, hfix⟩ := hcuts d hd a
      rw [← hfix, map_mul, not_ne_iff.mp (fun hne => h ⟨e, he, hec, hV, hne⟩), zero_mul]
    have hAb : P_40 A := by
      intro c hc x
      obtain ⟨d₀, hd₀⟩ := Ideal.Quotient.mk_surjective c
      have hd₀' : q (d₀ * d₀) = q d₀ := by rw [map_mul, hd₀, hc.eq]
      obtain ⟨d, hd, _, _, hdc⟩ := OrthLift.exists_lift_corner hreg q
        (u := 1) (by simp [IsIdempotentElem]) (one_mul d₀) (mul_one d₀) hd₀'
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h₁ := hzero d hd a
      have h₂ := hzero (1 - d) hd.one_sub a
      have hqd : q d = c := hdc.trans hd₀
      simp only [map_mul, map_sub, map_one, hqd] at h₁ h₂
      have h₁' : q a * c = c * q a * c := by
        rwa [sub_mul, one_mul, sub_mul, sub_eq_zero] at h₁
      have h₂' : c * q a = c * q a * c := by
        rwa [sub_sub_cancel, mul_sub, mul_one, sub_eq_zero] at h₂
      exact h₂'.trans h₁'.symm
    have hregA : IsVonNeumannRegular A := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, hb⟩ := hreg a
      exact ⟨q b, by simpa only [map_mul] using congrArg q hb⟩
    exact T_379_left (T_169.mpr ⟨hAb, hregA⟩)

end VRingCentralDescent

/-- A left V, right FI-injective ring is right V. The strong π-regularity
hypothesis is supplied by `T_102223`. -/
@[dart_ring_theorem]
theorem T_101643 {R : Type*} [Ring R] : P_75.left R ∧ P_108.right R → P_75.right R := by
  rintro ⟨hV, hFI⟩
  have hns := nonsingular_op hV hFI
  let j : Rᵐᵒᵖ →+* MaxLeftQuotientRing Rᵐᵒᵖ := MaxLeftQuotientRing.ofRing
  have hj : Function.Injective j := MaxLeftQuotientRing.ofRing_injective
  have hreg := FIQuotientDescent.regular_of_P_108_right_of_P_45 (show Ring.jacobson R = ⊥ from hV R)
    hFI (T_102223 ⟨hV, hFI⟩)
  change P_75.left Rᵐᵒᵖ
  refine VRingCentralDescent.P_75_left_of_offDiagonal_cuts (P_14.symmetric hreg) ?_
  intro d hd a
  set x := (1 - d) * a * d with hx
  have hxd : x * d = x := by rw [hx, mul_assoc ((1 - d) * a), hd.eq]
  have hdx : d * x = 0 := by
    rw [hx, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hd.eq, sub_self, zero_mul, zero_mul]
  have hxmap : (1 - j d) * j x = j x := by
    rw [sub_mul, one_mul, ← map_mul, hdx, map_zero, sub_zero]
  obtain ⟨p, hp, hg, hcap⟩ := VRingStrongPiDescent.exists_captured_offDiagonal_projection
    hns hFI x d hd (by rw [← map_mul, hxd])
  have hxmem : j x ∈ Ideal.span {p} := by
    rw [← hg, hxmap]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨z, hz, hzc, hzp, hπ, hzcap⟩ := bounded_captured_factor_unop j hcap
    (exists_captured_central_factor hV hFI hp hcap)
  obtain ⟨e, he, hec, hez, ⟨iso⟩⟩ := VRingCentralDescent.exists_base_corner j hj hz hzc hzcap
  have hVz : P_75.left hz.Corner :=
    (SPRRegularSI.P_75_of_P_80_left
      (Corner.isVonNeumannRegular hz (MaxLeftQuotientRing.isVonNeumannRegular hns))
      (PIRegularSI.injective_corner hz hzc (MaxLeftQuotientRing.injective hns)) hπ).1
  refine ⟨e, he, hec, P_75.well_defined iso.symm hVz, hj ?_⟩
  change j (e * x) = j x
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hxmem
  rw [map_mul, hez, ← hb, ← mul_assoc, hzc.comm b, mul_assoc, hzp]

end DartLean
