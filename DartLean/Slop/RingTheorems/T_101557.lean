module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.Localization.OpNonZeroDivisors
public import DartLean.Slop.Modules.SimpleModuleSurjectiveScalars
public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Socle.VRingCountableNonsingular
public import DartLean.Slop.RingTheorems.T_100029
public import DartLean.Slop.RingTheorems.T_100537
public import DartLean.Slop.RingTheorems.T_100063
public import DartLean.Slop.RingTheorems.T_100621.VRingSocleDuality
public import DartLean.Slop.RingTheorems.T_101270

@[expose] public section

/-! # Countable V rings with a Bézout hypothesis satisfy the Ore condition

A left regular element of a countable left V ring remains left regular on prime factors,
by injectivity of simple modules, and becomes regular there by finite uniform dimension.
Consequently regularity can be tested on these factors, and both factors of a regular product
are regular. The Bézout hypothesis makes the projection of the kernel of a split unimodular
row cyclic. On opposite sides, the resulting spanning identities prove one-sided regularity of
the denominator. On the same side, stable finiteness makes the spanning pair a basis and gives
the required regularity. No published statement of this rule is known.
-/

namespace DartLean

namespace CountableVBezoutOre

universe u

variable {R : Type u} [Ring R]

private theorem surj_smul_of_leftRegular (hV : P_75.left R) {a : R}
    (ha : ∀ x : R, x * a = 0 → x = 0)
    {M : Type u} [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    Function.Surjective (fun m : M => a • m) := by
  intro m
  let f := LinearMap.mulRight R a
  let e := LinearEquiv.ofInjective f (Goldie.injective_mulRight ha)
  let g : LinearMap.range f →ₗ[R] M := (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
  obtain ⟨G, hG⟩ := (P75.baer_of_simple hV) (LinearMap.range f) g
  refine ⟨G 1, ?_⟩
  have hx : a ∈ LinearMap.range f := ⟨1, one_mul a⟩
  have he : e.symm ⟨a, hx⟩ = 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact (one_mul a).symm
  calc
    a • G 1 = G a := by rw [← map_smul]; simp
    _ = g ⟨a, hx⟩ := hG a hx
    _ = m := by simp [g, he]

private theorem prime_factor_structure (hc : P_149 R) (hV : P_75.left R)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    P_75.left P.ringCon.Quotient ∧ P_85.left P.ringCon.Quotient ∧ P_73.left P.ringCon.Quotient := by
  let S := P.ringCon.Quotient
  let π : R →+* S := P.ringCon.mk'
  have : Countable R := hc
  have hcount : P_149 S := P.ringCon.mk'_surjective.countable
  have hVS := VRingDual.P_75_left_of_surjective π P.ringCon.mk'_surjective hV
  obtain ⟨hnt, hprime⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
  exact ⟨hVS, T_100063_left ⟨hcount, T_101270_left ⟨hprime, hVS, hcount⟩, hVS⟩,
    VRingCountableNonsingular.P_73_left_of_P_75_left_of_P_149 hVS hcount⟩

private theorem prime_factor_regular (hc : P_149 R) (hV : P_75.left R)
    {a : R} (ha : ∀ x : R, x * a = 0 → x = 0)
    {P : TwoSidedIdeal R} (hP : IsPrimeIdeal P) :
    P.ringCon.mk' a ∈ nonZeroDivisors P.ringCon.Quotient := by
  let S := P.ringCon.Quotient
  let π : R →+* S := P.ringCon.mk'
  have hπ : Function.Surjective π := P.ringCon.mk'_surjective
  obtain ⟨hVS, hdim, hns⟩ := prime_factor_structure hc hV hP
  apply Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns
  intro x hx
  have hJ : x ∈ Ideal.jacobson (⊥ : Ideal S) := by
    rw [Ideal.jacobson]
    apply Submodule.mem_sInf.mpr
    rintro I ⟨-, hI⟩
    let M := S ⧸ I
    let _ : Module R M := Module.compHom M π
    have : IsSimpleModule R M := isSimpleModule_of_surjective_smul π hπ (fun _ _ => rfl)
      (isSimpleModule_iff_isCoatom.mpr hI.out)
    obtain ⟨m, hm⟩ := surj_smul_of_leftRegular hV ha (M := M) (I.mkQ 1)
    have hxm : x • I.mkQ 1 = 0 := by
      have hm' : (π a : S) • m = I.mkQ 1 := hm
      change x * π a = 0 at hx
      rw [← hm', ← mul_smul, hx, zero_smul]
    rw [← map_smul, smul_eq_mul, mul_one] at hxm
    exact (Submodule.Quotient.mk_eq_zero I).mp hxm
  have hbot := T_233Aux.T_233_jacobson_eq_bot_of_vRing hVS
  change Ring.jacobson S = ⊥ at hbot
  rw [Ideal.jacobson_bot] at hJ
  simpa [hbot] using hJ

private theorem regular_of_prime_factors (hV : P_75.left R) {a : R}
    (h : ∀ P : TwoSidedIdeal R, IsPrimeIdeal P →
      P.ringCon.mk' a ∈ nonZeroDivisors P.ringCon.Quotient) :
    a ∈ nonZeroDivisors R := by
  have hsemi := Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hV)
  have hz : ∀ x : R, (∀ P : TwoSidedIdeal R, IsPrimeIdeal P → P.ringCon.mk' x = 0) → x = 0 := by
    intro x hx
    have hm := mem_primeRadical.mpr fun P hP => (MarkovMaxPI.mk'_eq_zero_iff P x).mp (hx P hP)
    rwa [(primeRadical_eq_bot_iff_P_11).mpr hsemi, TwoSidedIdeal.mem_bot] at hm
  refine ⟨fun x hx => hz x fun P hP => (h P hP).1 _ ?_,
    fun x hx => hz x fun P hP => (h P hP).2 _ ?_⟩ <;>
      rw [← map_mul, hx, map_zero]

private theorem regular_of_leftRegular (hc : P_149 R) (hV : P_75.left R)
    {a : R} (ha : ∀ x : R, x * a = 0 → x = 0) : a ∈ nonZeroDivisors R :=
  regular_of_prime_factors hV fun _ hP => prime_factor_regular hc hV ha hP

private theorem regular_factors (hc : P_149 R) (hV : P_75.left R)
    {a b : R} (hab : a * b ∈ nonZeroDivisors R) :
    a ∈ nonZeroDivisors R ∧ b ∈ nonZeroDivisors R := by
  have ha := regular_of_leftRegular hc hV fun x hx =>
    hab.2 x (by rw [← mul_assoc, hx, zero_mul])
  refine ⟨ha, regular_of_prime_factors hV fun P hP => ?_⟩
  let S := P.ringCon.Quotient
  let π : R →+* S := P.ringCon.mk'
  obtain ⟨hVS, hdim, hns⟩ := prime_factor_structure hc hV hP
  have hsemi := Goldie.semiprime_of_jacobson_eq_bot (T_233Aux.T_233_jacobson_eq_bot_of_vRing hVS)
  have ha' : π a ∈ nonZeroDivisors S := prime_factor_regular hc hV ha.2 hP
  have hab' : π a * π b ∈ nonZeroDivisors S := by
    rw [← map_mul]
    exact prime_factor_regular hc hV hab.2 hP
  apply Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns
  intro x hx
  obtain ⟨⟨t, ht⟩, y, heq⟩ := Goldie.exists_ore_of_nonsingular hsemi hns hdim x ⟨π a, ha'⟩
  change t * x = y * π a at heq
  have hy : y = 0 := hab'.2 y (by rw [← mul_assoc, ← heq, mul_assoc, hx, mul_zero])
  exact ht.1 x (by simpa [hy] using heq)

/-- The projection of the kernel of a unimodular row is principal by Bézoutness. The kernel
generator and a lift of `1` then span the free module. Their spanning identities force the
first coordinate of the kernel generator to have zero right annihilator. -/
private theorem exists_denominator [IsBezout R] (x y α β : R) (hy : y ∈ nonZeroDivisors R)
    (hsplit : α * x + β * y = 1) :
    ∃ c b : R, c * x + b * y = 0 ∧ (∀ z : R, c * z = 0 → z = 0) ∧
      (IsStablyFiniteRing R → ∀ z : R, z * c = 0 → z = 0) := by
  let L : R × R →ₗ[R] R := (LinearMap.mulRight R x).coprod (LinearMap.mulRight R y)
  have hL (p : R × R) : L p = p.1 * x + p.2 * y := rfl
  have hs (r : R) : L (r * α, r * β) = r := by
    rw [hL, mul_assoc, mul_assoc, ← mul_add, hsplit, mul_one]
  let fst := LinearMap.fst R R R
  let K : Ideal R := L.ker.map fst
  have hfg : K.FG := (Module.FinitePresentation.fg_ker L fun q => ⟨_, hs q⟩).map fst
  obtain ⟨c, hc⟩ := (IsBezout.isPrincipal_of_FG K hfg).principal
  have hcmem : c ∈ K := hc ▸ Ideal.mem_span_singleton_self c
  obtain ⟨⟨c', b⟩, hb, hcc⟩ := hcmem
  change c' = c at hcc
  subst c'
  have hk : c * x + b * y = 0 := hb
  have hspan (p : R × R) : ∃ t, p.1 = t * c + L p * α := by
    let q := p - (L p * α, L p * β)
    have hq : L q = 0 := by simp [q, hs]
    have hqmem : q.1 ∈ K := ⟨q, hq, rfl⟩
    rw [hc, Ideal.mem_span_singleton'] at hqmem
    obtain ⟨t, ht⟩ := hqmem
    exact ⟨t, sub_eq_iff_eq_add.mp ht.symm⟩
  refine ⟨c, b, hk, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht⟩ := hspan (0, 1)
    have ht' : 0 = t * c + y * α := by simpa [hL] using ht
    have hα : α * z = 0 := hy.1 _ (by
      simpa [add_mul, mul_assoc, hz] using (congrArg (· * z) ht').symm)
    obtain ⟨t', ht'⟩ := hspan (1, 0)
    simpa [add_mul, mul_assoc, hz, hα] using congrArg (· * z) ht'
  · intro hstable z hz
    let row (a b : R) : R × R →ₗ[R] R := (LinearMap.mulRight R a).coprod (LinearMap.mulRight R b)
    let F : Module.End R (R × R) := (row c α).prod (row b β)
    have hF (p : R × R) : F p = (p.1 * c + p.2 * α, p.1 * b + p.2 * β) := rfl
    have hLF (p : R × R) : L (F p) = p.2 := by
      rw [hL, hF]
      simp only [add_mul, mul_assoc]
      rw [add_add_add_comm, ← mul_add, ← mul_add, hk, hsplit, mul_zero, mul_one, zero_add]
    have hFsurj : Function.Surjective F := by
      intro p
      obtain ⟨t, ht⟩ := hspan p
      let q := F (t, L p)
      have hqL : L q = L p := hLF _
      have hq₁ : q.1 = p.1 := ht.symm
      have hq₂ : q.2 = p.2 := by
        apply sub_eq_zero.mp
        apply hy.2
        rw [sub_mul]
        apply sub_eq_zero.mpr
        apply add_left_cancel (a := p.1 * x)
        simpa [hL, hq₁] using hqL
      exact ⟨_, Prod.ext hq₁ hq₂⟩
    have : IsDedekindFiniteMonoid (Module.End R (R × R)) :=
      (MulEquivClass.isDedekindFiniteMonoid_iff
        (LinearEquiv.finTwoArrow R R).conjRingEquiv).mp
        (isStablyFiniteRing_iff_isDedekindFiniteMonoid_moduleEnd.mp hstable 2)
    obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hFsurj)
    have hGF : G * F = 1 := mul_eq_one_comm.mp (show F * G = 1 from hG)
    have hFinj : Function.Injective F :=
      Function.LeftInverse.injective (fun w => DFunLike.congr_fun hGF w)
    have hzb : z * b = 0 := hy.2 _ (by
      have h := congrArg (z * ·) hk
      simpa [mul_add, ← mul_assoc, hz] using h)
    have hh : F (z, 0) = F (0, 0) := by simp [hF, hz, hzb]
    exact congrArg Prod.fst (hFinj hh)

private theorem exists_ore [IsBezout Rᵐᵒᵖ] (hc : P_149 R) (hV : P_75.left R)
    (r : R) {s : R} (hs : s ∈ nonZeroDivisors R) :
    ∃ c k : R, c ∈ nonZeroDivisors R ∧ r * c = s * k := by
  obtain ⟨d, y, x, β, α, hsy, hrx, hd⟩ :=
    GoldieBezout.exists_right_gcd (inferInstance : IsBezout Rᵐᵒᵖ) s r
  obtain ⟨hdreg, hyreg⟩ := regular_factors hc hV (hsy ▸ hs)
  have hsplit : y * β + x * α = 1 := by
    apply sub_eq_zero.mp
    apply hdreg.1
    rw [mul_sub, mul_one, mul_add, ← mul_assoc, ← hsy, ← mul_assoc, ← hrx, ← hd, sub_self]
  open MulOpposite in
  obtain ⟨c, b, heq, hreg, -⟩ := exists_denominator (op x) (op y) (op α) (op β)
    (op_mem_nonZeroDivisors hyreg) (by
      apply unop_injective
      simpa [add_comm] using hsplit)
  have hreg' := regular_of_leftRegular hc hV (a := c.unop) fun z hz =>
    MulOpposite.op_injective (hreg (MulOpposite.op z) (MulOpposite.unop_injective hz))
  have heq' : x * c.unop + y * b.unop = 0 := congrArg MulOpposite.unop heq
  refine ⟨c.unop, -b.unop, hreg', ?_⟩
  rw [hsy, hrx, mul_neg, mul_assoc, mul_assoc, ← mul_neg]
  exact congrArg (d * ·) (eq_neg_of_add_eq_zero_left heq')

private theorem exists_ore_same [IsBezout R] (hc : P_149 R) (hV : P_75.left R)
    (r : R) {s : R} (hs : s ∈ nonZeroDivisors R) :
    ∃ c k : R, c ∈ nonZeroDivisors R ∧ c * r = k * s := by
  classical
  let I : Ideal R := Ideal.span {r, s}
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG I ⟨{r, s}, by simp [I]⟩).principal
  have hrI : r ∈ I := Ideal.subset_span (by simp)
  have hsI : s ∈ I := Ideal.subset_span (by simp)
  have hdI : d ∈ I := hd ▸ Ideal.mem_span_singleton_self d
  rw [hd, Ideal.mem_span_singleton'] at hrI hsI
  obtain ⟨x, hx⟩ := hrI
  obtain ⟨y, hy⟩ := hsI
  obtain ⟨hyreg, hdreg⟩ := regular_factors hc hV (hy.symm ▸ hs)
  obtain ⟨α, β, hab⟩ := Ideal.mem_span_pair.mp hdI
  have hsplit : α * x + β * y = 1 := by
    apply sub_eq_zero.mp
    apply hdreg.2
    rw [sub_mul, one_mul, add_mul, mul_assoc, hx, mul_assoc, hy, hab, sub_self]
  obtain ⟨c, b, hcb, -, hcreg⟩ := exists_denominator x y α β hyreg hsplit
  refine ⟨c, -b, regular_of_leftRegular hc hV (hcreg (T_100537_left ⟨hc, hV⟩)), ?_⟩
  rw [← hx, ← hy, ← mul_assoc, ← mul_assoc, neg_mul]
  exact congrArg (· * d) (eq_neg_of_add_eq_zero_left hcb)

end CountableVBezoutOre

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- A countable right Bézout ring that is V on either side is right Ore. -/
@[dart_ring_theorem]
theorem T_101557 : (P_75.left R ∨ P_75.right R) ∧ P_149 R ∧ P_67.right R → P_94.right R := by
  classical
  rintro ⟨hV, hc, hB⟩
  have : IsBezout Rᵐᵒᵖ := hB
  have ore (r : Rᵐᵒᵖ) (s : nonZeroDivisors Rᵐᵒᵖ) :
      ∃ (c : nonZeroDivisors Rᵐᵒᵖ) (k : Rᵐᵒᵖ), c * r = k * s := by
    rcases hV with hVL | hVR
    · obtain ⟨c, k, hc', heq⟩ :=
        CountableVBezoutOre.exists_ore hc hVL r.unop (unop_mem_nonZeroDivisors s.property)
      exact ⟨⟨op c, op_mem_nonZeroDivisors hc'⟩, op k, unop_injective heq⟩
    · obtain ⟨c, k, hc', heq⟩ :=
        CountableVBezoutOre.exists_ore_same (P_149.symmetric hc) hVR r s.property
      exact ⟨⟨c, hc'⟩, k, heq⟩
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s h => ⟨1, by
      rw [Submonoid.coe_one, one_mul, one_mul]
      exact sub_eq_zero.mp (s.property.2 (r₁ - r₂) (by rw [sub_mul, h, sub_self]))⟩
    oreNum := fun r s => (ore r s).choose_spec.choose
    oreDenom := fun r s => (ore r s).choose
    ore_eq := fun r s => (ore r s).choose_spec.choose_spec }⟩

/-- A countable left Bézout ring that is V on either side is left Ore. -/
theorem T_101557_mirror : (P_75.left R ∨ P_75.right R) ∧ P_149 R ∧ P_67.left R → P_94.left R := by
  rintro ⟨hV, hc, hB⟩
  exact P_94.well_defined (RingEquiv.opOp R).symm
    (T_101557 (R := Rᵐᵒᵖ) ⟨hV.elim (fun h => Or.inr (P_75.well_defined (RingEquiv.opOp R) h)) Or.inl,
      P_149.symmetric hc, P_67.well_defined (RingEquiv.opOp R) hB⟩)

end DartLean
