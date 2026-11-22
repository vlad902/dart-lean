module

public import DartLean.Slop.Rings.R_75.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_75.Properties
public import DartLean.Slop.Dimension.SelfSyzygy
public import DartLean.Slop.Rings.R_75.EvenIdeal
public import DartLean.Slop.Rings.R_75.P_74

@[expose] public section

/-! # `RING_000075` (Lipschitz quaternions) has infinite global dimension

Let `L = ℍ[ℤ]` and `P = {x | re + i + j + k even}` (`R_75.evenIdeal`), which is not projective
(`R_75.not_projective`).  `P = L(1+i) + L(1+j)`, and the relation module of these two
generators is again `P`: with `u = (1 - i + j + k)/2` (a Hurwitz unit, `u(1+i) = 1+j`),

`0 → P --b ↦ (-bu, b)--> L² --(a,b) ↦ a(1+i) + b(1+j)--> P → 0`

is exact (`bu ∈ L ⟺ b ∈ P`).  So `P` is its own first syzygy and `pd P = ∞`
(`SelfSyzygy.globalDimension_eq_top`).  This is the concrete instance of the general fact that a
non-hereditary order over a Dedekind domain has infinite global dimension. -/

namespace DartLean

section

open Quaternion

namespace R_75

open R_75

/-- `1 + i`. -/
def eI : Quaternion ℤ := ⟨1, 1, 0, 0⟩
/-- `1 + j`. -/
def eJ : Quaternion ℤ := ⟨1, 0, 1, 0⟩
/-- `w = 2u = 1 - i + j + k`. -/
def w : Quaternion ℤ := ⟨1, -1, 1, 1⟩

theorem w_mul_eI : w * eI = 2 * eJ := by
  ext <;> simp [w, eI, eJ, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat]

theorem eI_ne_zero : eI ≠ 0 := fun h => by
  have := congrArg QuaternionAlgebra.re h
  simp [eI] at this

/-- `b ↦ bw/2`, defined coordinatewise. -/
def gFun (b : Quaternion ℤ) : Quaternion ℤ :=
  let s := (b.re + b.imI + b.imJ + b.imK) / 2
  ⟨s - b.imJ - b.imK, s - b.re - b.imK, s - b.imK - b.imI, s⟩

theorem two_mul_gFun {b : Quaternion ℤ} (hb : EvenSum b) : 2 * gFun b = b * w := by
  obtain ⟨t, ht⟩ := hb
  ext <;> simp [gFun, w, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> omega

theorem evenSum_of_mul_w {b a : Quaternion ℤ} (h : b * w = 2 * a) : EvenSum b := by
  have := congrArg QuaternionAlgebra.re h
  simp [w, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] at this
  exact ⟨a.re + b.imJ + b.imK, by linarith⟩

theorem mul_two_comm (c z : Quaternion ℤ) : c * (2 * z) = 2 * (c * z) := by
  rw [two_mul, two_mul, mul_add]

/-- `b ↦ bu` as a linear map `P → L`. -/
def gL : evenIdeal →ₗ[Quaternion ℤ] Quaternion ℤ where
  toFun b := gFun b.val
  map_add' x y := by
    apply mul_left_cancel₀ DartLean.R_75.two_ne_zero'
    rw [two_mul_gFun (x + y).property, mul_add, two_mul_gFun x.property, two_mul_gFun y.property, Submodule.coe_add,
      add_mul]
  map_smul' c x := by
    apply mul_left_cancel₀ DartLean.R_75.two_ne_zero'
    rw [two_mul_gFun (c • x).property, RingHom.id_apply, smul_eq_mul, ← mul_two_comm,
      two_mul_gFun x.property, Submodule.coe_smul, smul_eq_mul, mul_assoc]

theorem evenSum_comb (a b : Quaternion ℤ) : EvenSum (a * eI + b * eJ) := by
  refine (evenIdeal.add_mem (evenIdeal.smul_mem a ?_) (evenIdeal.smul_mem b ?_) :)
  · exact ⟨1, by simp [eI]⟩
  · exact ⟨1, by simp [eJ]⟩

/-- `(a, b) ↦ a(1+i) + b(1+j)`. -/
def fL : (Quaternion ℤ × Quaternion ℤ) →ₗ[Quaternion ℤ] evenIdeal where
  toFun p := ⟨p.1 * eI + p.2 * eJ, evenSum_comb _ _⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, add_mul, Submodule.coe_add]
    abel
  map_smul' c p := Subtype.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    RingHom.id_apply, Submodule.coe_smul, mul_add, mul_assoc])

/-- `b ↦ (-bu, b)`. -/
def iL : evenIdeal →ₗ[Quaternion ℤ] (Quaternion ℤ × Quaternion ℤ) :=
  LinearMap.prod (-gL) evenIdeal.subtype

theorem fL_surjective : Function.Surjective fL := by
  rintro ⟨x, ⟨t, ht⟩⟩
  refine ⟨(⟨t - x.imJ, t - x.re, 0, 0⟩, ⟨x.imJ, 0, 0, x.imK⟩), Subtype.ext ?_⟩
  change (⟨t - x.imJ, t - x.re, 0, 0⟩ : Quaternion ℤ) * eI + ⟨x.imJ, 0, 0, x.imK⟩ * eJ = x
  ext <;> simp [eI, eJ]; omega

theorem exact_iL_fL : Function.Exact iL fL := by
  intro p
  constructor
  · intro hp
    obtain ⟨a, b⟩ := p
    have h0 : a * eI + b * eJ = 0 := congrArg Subtype.val hp
    have h2 : (2 * a + b * w) * eI = 0 := by
      calc (2 * a + b * w) * eI = 2 * (a * eI) + b * (w * eI) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = 2 * (a * eI + b * eJ) := by rw [w_mul_eI, mul_two_comm, mul_add]
        _ = 0 := by rw [h0, mul_zero]
    have h3 : b * w = 2 * (-a) := by
      have := (mul_eq_zero.mp h2).resolve_right eI_ne_zero
      rw [mul_neg]; exact eq_neg_of_add_eq_zero_right this
    have hb : EvenSum b := evenSum_of_mul_w h3
    refine ⟨⟨b, hb⟩, ?_⟩
    have hg : gFun b = -a := by
      apply mul_left_cancel₀ DartLean.R_75.two_ne_zero'
      rw [two_mul_gFun hb, h3]
    simp [iL, gL, hg]
  · rintro ⟨b, rfl⟩
    apply Subtype.ext
    change -gFun b.val * eI + b.val * eJ = 0
    apply mul_left_cancel₀ DartLean.R_75.two_ne_zero'
    rw [mul_zero, mul_add, neg_mul, mul_neg, ← mul_assoc, two_mul_gFun b.property, mul_assoc, w_mul_eI,
      mul_two_comm b.val eJ, neg_add_cancel]

theorem iL_injective : Function.Injective iL := fun _ _ h =>
  Subtype.ext (congrArg Prod.snd h)

end R_75

end

section

open Cardinal Quaternion

@[dart_ring_fact]
theorem R_75_card_eq : Cardinal.mk R_75 = ℵ₀ := by
  dsimp [R_75]
  have e : Quaternion ℤ ≃ ℤ × ℤ × ℤ × ℤ := ⟨fun x => (x.re, x.imI, x.imJ, x.imK),
    fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Cardinal.mk_congr e]
  simp

/-- DART's `DIM_000002` (composition length) for `RING_000075` (the Lipschitz quaternions
`ℍ[ℤ]`): `∞`.  `R_75` is a domain and `2` is a nonzero non-unit (its reduced norm is `4`, not
`1` — `R_75_isUnit_iff_normSq`), so `R_75` is not Artinian. -/
@[dart_ring_fact]
theorem R_75_length_eq : Module.length R_75 R_75 = ⊤ := by
  refine length_self_eq_top_of_isDomain (R := R_75)
    (x := (⟨2, 0, 0, 0⟩ : Quaternion ℤ)) ?_ ?_
  · intro h
    have : (2 : ℤ) = 0 := congrArg QuaternionAlgebra.re h
    omega
  · intro h
    have h' := (R_75_isUnit_iff_normSq ⟨2, 0, 0, 0⟩).mp h
    exact absurd h' (by decide)

/-- DART's `DIM_000002` (composition length) for `RING_000075`, **right** value: `∞`.
The opposite of a domain is a domain, and `2` stays a nonzero non-unit. -/
@[dart_ring_fact]
theorem R_75_length_op_eq : Module.length R_75ᵐᵒᵖ R_75ᵐᵒᵖ = ⊤ := by
  refine length_op_eq_top_of_isDomain (R := R_75)
    (x := (⟨2, 0, 0, 0⟩ : Quaternion ℤ)) ?_ ?_
  · intro h
    have : (2 : ℤ) = 0 := congrArg QuaternionAlgebra.re h
    omega
  · intro h
    have h' := (R_75_isUnit_iff_normSq ⟨2, 0, 0, 0⟩).mp h
    exact absurd h' (by decide)

/-- Every nonzero two-sided ideal `P` of `ℍ[ℤ]` contains the nonzero integer `N(q) = q q̄` for any
nonzero `q ∈ P`, so `ℍ[ℤ] ⧸ P` is a quotient of the finite ring `ℍ[ℤ] ⧸ N(q)`, hence finite and
Artinian. -/
theorem R_75_isArtinianRing_quotient (P : TwoSidedIdeal (Quaternion ℤ)) (hP : P ≠ ⊥) :
    IsArtinianRing (Quaternion ℤ ⧸ P.asIdeal) := by
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ P, q ≠ 0 := by
    by_contra! h
    exact hP (eq_bot_iff.mpr fun x hx => (h x hx : x = 0))
  set n : ℤ := normSq q with hn
  have hnpos : 0 < n := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_eq_zero.not.mpr hq0))
  have hnP : (n : Quaternion ℤ) ∈ P := by
    have h := P.mul_mem_right q (star q) hq
    rw [self_mul_star] at h
    exact h
  set m : ℕ := n.toNat with hm
  have hmn : (m : ℤ) = n := Int.toNat_of_nonneg hnpos.le
  have : NeZero m := ⟨by omega⟩
  have hdvd : ∀ a : ℤ, ∃ k : ℤ, (((a : ZMod m).val : ℕ) : ℤ) = a + n * k := by
    intro a
    have h0 : (((((a : ZMod m).val : ℕ) : ℤ) - a : ℤ) : ZMod m) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    exact ⟨k, by rw [← hmn]; linarith⟩
  let g : (Fin 4 → ZMod m) → Quaternion ℤ ⧸ P.asIdeal := fun v =>
    Ideal.Quotient.mk _ (⟨(v 0).val, (v 1).val, (v 2).val, (v 3).val⟩ : Quaternion ℤ)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨k0, hk0⟩ := hdvd x.re
    obtain ⟨k1, hk1⟩ := hdvd x.imI
    obtain ⟨k2, hk2⟩ := hdvd x.imJ
    obtain ⟨k3, hk3⟩ := hdvd x.imK
    refine ⟨![(x.re : ZMod m), (x.imI : ZMod m), (x.imJ : ZMod m), (x.imK : ZMod m)], ?_⟩
    change Ideal.Quotient.mk _ _ = _
    rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal]
    have : (⟨((x.re : ZMod m).val : ℤ), ((x.imI : ZMod m).val : ℤ), ((x.imJ : ZMod m).val : ℤ),
        ((x.imK : ZMod m).val : ℤ)⟩ : Quaternion ℤ) - x = (n : Quaternion ℤ) * ⟨k0, k1, k2, k3⟩ := by
      ext <;> simp [hk0, hk1, hk2, hk3]
    have key := P.mul_mem_right _ (⟨k0, k1, k2, k3⟩ : Quaternion ℤ) hnP
    rw [← this] at key
    exact key
  have : Finite (Quaternion ℤ ⧸ P.asIdeal) := Finite.of_surjective g hg
  exact isArtinian_of_finite

/-- **DART's `DIM_000001` for `RING_000075`: `1`.**  The Lipschitz quaternions `ℍ[ℤ]` form a
domain, `2` is a central non-unit, and every nonzero prime has a finite (hence Artinian) quotient
(`R_75_isArtinianRing_quotient`), so every nonzero prime is maximal. -/
@[dart_ring_fact]
theorem R_75_krullDim_eq : ringClassicalKrullDim R_75 = 1 := by
  change ringClassicalKrullDim (Quaternion ℤ) = 1
  refine ringClassicalKrullDim_eq_one_of (c := (2 : Quaternion ℤ)) ?_ ?_ ?_ ?_
    fun P _ hb => R_75_isArtinianRing_quotient P hb
  · refine ⟨bot_ne_top, fun a b hab => ?_⟩
    have h1 : a * 1 * b = 0 := hab 1
    rw [mul_one] at h1
    exact mul_eq_zero.mp h1
  · intro h
    have := congrArg QuaternionAlgebra.re h
    change (2 : ℤ) = 0 at this
    norm_num at this
  · intro r
    exact (Commute.ofNat_left 2 r).eq
  · intro h
    have h' := (R_75_isUnit_iff_normSq _).mp h
    have : normSq (2 : Quaternion ℤ) = 4 := by
      change normSq (⟨2, 0, 0, 0⟩ : Quaternion ℤ) = 4
      norm_num [normSq_def']
    omega

open R_75 in
/-- **`DIM_000004` (left) for `RING_000075`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_75_globalDimension_eq : globalDimension.{0} R_75 = ⊤ :=
  SelfSyzygy.globalDimension_eq_top (R := Quaternion ℤ) iL fL exact_iL_fL iL_injective
    fL_surjective R_75.not_projective

/-- **`DIM_000005` for `RING_000075`: weak global dimension `∞`** (`ℍ[ℤ]` is Noetherian, so the
weak and global dimensions agree). -/
@[dart_ring_fact]
theorem R_75_weakGlobalDim_eq : weakGlobalDim R_75 = ⊤ := by
  have : IsNoetherianRing R_75 := P_64_left_R_75
  rw [← globalDimension_eq_weakGlobalDim]
  exact R_75_globalDimension_eq

/-- **`DIM_000004` (right) for `RING_000075`: global dimension `∞`** (quaternion conjugation is
an anti-automorphism). -/
@[dart_ring_fact]
theorem R_75_globalDimension_op_eq : globalDimension.{0} R_75ᵐᵒᵖ = ⊤ := by
  change globalDimension.{0} (Quaternion ℤ)ᵐᵒᵖ = ⊤
  rw [← globalDimension_eq_of_ringEquiv (starRingEquiv : Quaternion ℤ ≃+* (Quaternion ℤ)ᵐᵒᵖ)]
  exact R_75_globalDimension_eq

end

end DartLean
