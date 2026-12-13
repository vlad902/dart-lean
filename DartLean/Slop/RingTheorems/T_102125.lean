module

public import DartLean.Slop.ChainConditions.ACCPCorner
public import DartLean.Slop.ChainConditions.BezoutNilSupports
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentUniform
public import DartLean.Slop.ChainConditions.SemiperfectBezoutACCP
public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers
public import DartLean.Slop.PI.PIRegularSelfInjective
public import DartLean.Slop.RingTheorems.T_101991.GoldieOrder
public import DartLean.Slop.RingTheorems.T_117
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.ChainConditions.BezoutDivisibleLayer
public import DartLean.Slop.ChainConditions.BezoutGoldieBlocks
public import DartLean.Slop.ChainConditions.BezoutHighestLayer
public import DartLean.Slop.ChainConditions.BezoutLayerLength
public import DartLean.Slop.ChainConditions.BezoutMatrixFractions
public import DartLean.Slop.ChainConditions.BezoutRegularQuotient
public import DartLean.Slop.ChainConditions.OreModuleBound
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.Radicals.JacobsonKerNil
public import DartLean.Slop.RingProperties.P_86.Meta
public import DartLean.Slop.RingTheorems.T_49
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Crossed principal conditions imply left Goldie

The prime quotient has a finite orthogonal decomposition into primitive
columns. The columns with essential left singular submodule form a central
corner, which must vanish by the two-principalization argument. The remaining
columns give a left nonsingular quotient of finite left uniform dimension.
The simple Artinian blocks of its classical left quotient ring pull back to
central corners. Each corner either embeds as a left order in its block or
is semiperfect with that block as quotient. Both cases are left Goldie.

The block reduction uses the matrix-unit argument in J. C. Robson,
*Rings in which finitely generated right ideals are principal*, Proc. London
Math. Soc. (3) 17 (1967), 617-628, Theorems 4.1 and 4.3, with sides
interchanged. No published source is known for the full implication.

-/

-- (merged from DartLean/Slop/RingTheorems/T_102125/RegularPreimage.lean)

section

/-! # Regularity over the left singular quotient

Over a semiprime nil quotient of a left Bézout ring with right ACCP, an element
invertible modulo the left singular ideal has zero annihilator on either side.
The principal right ideals of successive local left identities for denominator
torsion would otherwise form a strict ascending chain.
-/

namespace DartLean.CrossedACCP

open MulOpposite

variable {R S : Type*} [Ring R] [Ring S]

/-- Right multiplication by an element has zero kernel. -/
def CancelsOnRight (a : S) : Prop := ∀ x : S, x * a = 0 → x = 0

theorem CancelsOnRight.cancel {a x y : S} (ha : CancelsOnRight a) (h : x * a = y * a) :
    x = y := sub_eq_zero.mp (ha _ (by rw [sub_mul, h, sub_self]))

theorem eq_zero_of_singular_idempotent {e : S} (he : IsIdempotentElem e)
    (hz : e ∈ singularIdeal S) : e = 0 := by
  have hess := mem_singularIdeal.mp hz
  have hbot : leftAnnihilator ({e} : Set S) ⊓ Ideal.span {e} = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
    have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx.2
    exact hxe.symm.trans (mem_leftAnnihilator_singleton.mp hx.1)
  exact Ideal.span_singleton_eq_bot.mp (by by_contra h; exact hess _ h hbot)

theorem cancels_one_sub_of_mem_singular {z : S} (hz : z ∈ singularIdeal S) :
    CancelsOnRight (1 - z) := by
  intro x hx
  have hxz : x * z = x := by rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hx
  have hbot : leftAnnihilator ({z} : Set S) ⊓ Ideal.span {x} = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => Ideal.mem_bot.mpr ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy.2
    have hmul := mem_leftAnnihilator_singleton.mp hy.1
    rwa [← hr, mul_assoc, hxz, hr] at hmul
  exact Ideal.span_singleton_eq_bot.mp (by by_contra h; exact (mem_singularIdeal.mp hz) _ h hbot)

theorem isEssential_span_of_cancelsOnRight [IsDedekindFiniteMonoid S] (hb : IsBezout S)
    {a : S} (ha : CancelsOnRight a) : IsEssential (Ideal.span {a}) := by
  intro V hV0 hV
  apply hV0
  refine eq_bot_iff.mpr fun v hv => Ideal.mem_bot.mpr ?_
  obtain ⟨d, p, q, s, t, hp, hq, hd⟩ := BezoutNilSupports.exists_left_gcd hb a v
  have hstep {r : S} : r * a ∈ V → r * a = 0 := fun h =>
    Ideal.mem_bot.mp (hV ▸ ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), h⟩)
  have heq (r : S) : r * d = (r * s) * a + (r * t) * v := by rw [hd, mul_add, mul_assoc, mul_assoc]
  have hps : p * s = 1 := by
    apply ha.cancel
    have hpt : (p * t) * v ∈ V := V.smul_mem _ hv
    have hz : a - (p * s) * a = (p * t) * v := by
      calc
        _ = ((p * s) * a + (p * t) * v) - (p * s) * a :=
          congrArg (· - (p * s) * a) (hp.trans (heq p))
        _ = _ := by abel
    have h0 := hstep (r := 1 - p * s) (by rwa [sub_mul, one_mul, hz])
    rw [sub_mul, sub_eq_zero] at h0
    exact h0.symm
  have hqs : q * s = 0 := by
    apply ha
    apply hstep
    have hz : (q * s) * a = v - (q * t) * v := by
      calc
        _ = ((q * s) * a + (q * t) * v) - (q * t) * v := by abel
        _ = _ := congrArg (· - (q * t) * v) (hq.trans (heq q)).symm
    rw [hz]
    exact V.sub_mem hv (V.smul_mem _ hv)
  have hq0 : q = 0 := by rw [← mul_one q, ← mul_eq_one_symm hps, ← mul_assoc, hqs, zero_mul]
  rw [hq, hq0, zero_mul]

theorem mem_singular_of_mul_eq_zero [IsDedekindFiniteMonoid S] (hb : IsBezout S)
    {a z : S} (ha : CancelsOnRight a) (haz : a * z = 0) : z ∈ singularIdeal S := by
  apply mem_singularIdeal.mpr
  refine IsEssential.mono ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    (isEssential_span_of_cancelsOnRight hb ha)
  exact mem_leftAnnihilator_singleton.mpr haz

theorem cancels_factor_right [IsDedekindFiniteMonoid S] (hb : IsBezout S)
    {a b : S} (hab : CancelsOnRight (a * b)) : CancelsOnRight b := by
  have ha : CancelsOnRight a := fun x hx => hab x (by rw [← mul_assoc, hx, zero_mul])
  intro x hx
  have hess := isEssential_span_of_cancelsOnRight hb ha
  have hbot : Ideal.span ({a} : Set S) ⊓ Ideal.span {x} = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => Ideal.mem_bot.mpr ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy.1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hy.2
    have h0 : r * (a * b) = 0 := by rw [← mul_assoc, hr, ← hs, mul_assoc, hx, mul_zero]
    rw [← hr, hab _ h0, zero_mul]
  exact Ideal.span_singleton_eq_bot.mp (by by_contra h; exact hess _ h hbot)

theorem dedekindFinite_singular_quotient [IsDedekindFiniteMonoid S] (hb : IsBezout S) :
    IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal) := by
  let q := Ideal.Quotient.mk (singularIdeal S).asIdeal
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  change q x * q y = 1 at hab
  have hz : 1 - x * y ∈ singularIdeal S :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by change q (1 - x * y) = 0; rw [map_sub, map_one, map_mul, hab, sub_self])
  have hxy : CancelsOnRight (x * y) := by simpa using cancels_one_sub_of_mem_singular hz
  have hy := cancels_factor_right hb hxy
  have hzy : (1 - y * x) * y ∈ singularIdeal S := by
    rw [show (1 - y * x) * y = y * (1 - x * y) by noncomm_ring]
    exact (singularIdeal S).mul_mem_left _ _ hz
  have hz' : 1 - y * x ∈ singularIdeal S := by
    refine mem_singularIdeal.mpr (IsEssential.mono ?_ (mem_singularIdeal.mp hzy))
    intro t ht
    apply mem_leftAnnihilator_singleton.mpr
    apply hy
    rw [mul_assoc]
    exact mem_leftAnnihilator_singleton.mp ht
  have heq : q (1 - y * x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz'
  rw [map_sub, map_one, map_mul, sub_eq_zero] at heq
  exact heq.symm

theorem isUnit_of_image_unit (f : R →+* S) (hf : Function.Surjective f)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R) {a : R} (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := hf (↑ha.unit⁻¹)
  refine isUnit_of_mul_sub_one_mem_jacobson (v := b) (hker _ ?_) (hker _ ?_)
  · rw [map_sub, map_mul, hb, IsUnit.mul_val_inv, map_one, sub_self]
  · rw [map_sub, map_mul, hb, IsUnit.val_inv_mul, map_one, sub_self]

theorem dedekindFinite_of_radical_ker (f : R →+* S) (hf : Function.Surjective f)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R) [IsDedekindFiniteMonoid R] :
    IsDedekindFiniteMonoid S := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  have hu : IsUnit (x * y) := isUnit_of_image_unit f hf hker (by rw [map_mul, hab]; exact isUnit_one)
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr
    ⟨y * ↑hu.unit⁻¹, by rw [← mul_assoc, IsUnit.mul_val_inv]⟩
  apply (hx.map f).mul_right_inj.mp
  rw [← mul_assoc, hab, one_mul, mul_one]

abbrev singularMap : S →+* S ⧸ (singularIdeal S).asIdeal :=
  Ideal.Quotient.mk (singularIdeal S).asIdeal

/-- Preimages of units modulo the left singular ideal. -/
def SingularDenominator (a : S) : Prop := IsUnit (singularMap a)

theorem SingularDenominator.cancelsOnRight {a : S} (ha : SingularDenominator a) :
    CancelsOnRight a := by
  change IsUnit (singularMap a) at ha
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := (singularIdeal S).asIdeal) (↑(ha.unit⁻¹))
  have hmem : 1 - a * b ∈ singularIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change singularMap (1 - a * b) = 0
    rw [map_sub, map_one, map_mul, hb, IsUnit.mul_val_inv ha, sub_self])
  have hab : CancelsOnRight (a * b) := by simpa using cancels_one_sub_of_mem_singular hmem
  intro x hx
  exact hab x (by rw [← mul_assoc, hx, zero_mul])

theorem SingularDenominator.mul {a b : S} (ha : SingularDenominator a)
    (hb : SingularDenominator b) : SingularDenominator (a * b) := by
  unfold SingularDenominator at *
  rw [map_mul]
  exact ha.mul hb

theorem SingularDenominator.factors [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)] {a b : S}
    (hab : SingularDenominator (a * b)) : SingularDenominator a ∧ SingularDenominator b := by
  unfold SingularDenominator at *
  rw [map_mul] at hab
  exact ⟨isUnit_of_mul_isUnit_left hab, isUnit_of_mul_isUnit_right hab⟩

theorem singularDenominator_ore [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)]
    (hb : IsBezout S) {a : S} (ha : SingularDenominator a) (r : S) :
    ∃ t c : S, SingularDenominator t ∧ t * r = c * a := by
  obtain ⟨d, p, q, u, v, hap, hrq, hdu⟩ := BezoutNilSupports.exists_left_gcd hb a r
  have hp : SingularDenominator p ∧ SingularDenominator d :=
    SingularDenominator.factors (hap ▸ ha)
  have h1 : u * p + v * q = 1 := by
    apply hp.2.cancelsOnRight.cancel
    rw [add_mul, mul_assoc, mul_assoc, ← hap, ← hrq, ← hdu, one_mul]
  have hpu : IsUnit (singularMap p) := hp.1
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
    (singularMap q * (↑(hpu.unit⁻¹) : S ⧸ (singularIdeal S).asIdeal))
  let z := q - c * p
  have hz : z ∈ singularIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp (by
    change singularMap (q - c * p) = 0
    rw [map_sub, map_mul, hc, mul_assoc, IsUnit.val_inv_mul hpu, mul_one, sub_self])
  refine ⟨1 - z * v, c + z * u, ?_, ?_⟩
  · unfold SingularDenominator
    have hzero : singularMap (z * v) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((singularIdeal S).mul_mem_right _ _ hz)
    rw [map_sub, map_one, hzero, sub_zero]
    exact isUnit_one
  · have heq : q - c * p = z * (u * p + v * q) := by rw [h1, mul_one]
    rw [hap, hrq]
    calc
      (1 - z * v) * (q * d) = (q - z * (v * q)) * d := by noncomm_ring
      _ = ((c + z * u) * p) * d := by
        congr 1
        rw [mul_add] at heq
        calc
          q - z * (v * q) = (q - c * p) - (z * (v * q)) + (c * p) := by abel
          _ = (c + z * u) * p := by rw [heq]; noncomm_ring
      _ = _ := mul_assoc _ _ _

/-- Elements killed on the left by a singular denominator. -/
def denominatorTorsion [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)]
    (hb : IsBezout S) : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {y : S | ∃ a : S, SingularDenominator a ∧ a * y = 0}
    ⟨1, by simp [SingularDenominator], mul_zero _⟩
    (by
      rintro x y ⟨a, ha, hax⟩ ⟨b, hb', hby⟩
      obtain ⟨t, c, ht, htc⟩ := singularDenominator_ore hb ha b
      refine ⟨t * b, ht.mul hb', ?_⟩
      have h₁ : (t * b) * x = 0 := by rw [htc, mul_assoc, hax, mul_zero]
      have h₂ : (t * b) * y = 0 := by rw [mul_assoc, hby, mul_zero]
      rw [mul_add, h₁, h₂, add_zero])
    (by
      rintro x ⟨a, ha, hax⟩
      exact ⟨a, ha, by rw [mul_neg, hax, neg_zero]⟩)
    (by
      rintro r y ⟨a, ha, hay⟩
      obtain ⟨t, c, ht, htc⟩ := singularDenominator_ore hb ha r
      exact ⟨t, ht, by rw [← mul_assoc, htc, mul_assoc, hay, mul_zero]⟩)
    (by
      rintro y r ⟨a, ha, hay⟩
      exact ⟨a, ha, by rw [← mul_assoc, hay, zero_mul]⟩)

theorem mem_denominatorTorsion [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)]
    {hb : IsBezout S} {y : S} :
    y ∈ denominatorTorsion hb ↔ ∃ a : S, SingularDenominator a ∧ a * y = 0 :=
  TwoSidedIdeal.mem_mk' ..

theorem denominatorTorsion_le [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)]
    (hb : IsBezout S) : denominatorTorsion hb ≤ singularIdeal S := by
  intro y hy
  obtain ⟨a, ha, hay⟩ := mem_denominatorTorsion.mp hy
  change y ∈ (singularIdeal S).asIdeal
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change singularMap y = 0
  apply (show IsUnit (singularMap a) from ha).mul_right_eq_zero.mp
  rw [← map_mul, hay, map_zero]

theorem mul_mem_denominatorTorsion_iff [IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal)]
    {hb : IsBezout S} {y a : S} (ha : SingularDenominator a) :
    y * a ∈ denominatorTorsion hb ↔ y ∈ denominatorTorsion hb := by
  refine ⟨?_, fun hy => (denominatorTorsion hb).mul_mem_right _ _ hy⟩
  intro hy
  obtain ⟨b, hb', h⟩ := mem_denominatorTorsion.mp hy
  exact mem_denominatorTorsion.mpr ⟨b, hb', ha.cancelsOnRight _ (by rwa [mul_assoc])⟩

private theorem eq_mul_pow_of_mul_eq_mul {a x k : R} (h : a * x = k * a) (n : ℕ) :
    a * x ^ n = k ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

theorem exists_mul_pow_eq_zero [IsDedekindFiniteMonoid S] (hb : IsBezout R)
    (f : R →+* S) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R) {a y : R}
    (ha : SingularDenominator (f a)) (hz : f a * f y = 0) : ∃ k : ℕ, a * y ^ k = 0 := by
  obtain ⟨z, hz', hzy⟩ := BezoutRadicalDivisibility.exists_mul_eq hb f hker
    ha.cancelsOnRight (show f (a * y) = 0 by rw [map_mul, hz])
  obtain ⟨k, hk⟩ := hnil z hz'
  exact ⟨k, by rw [eq_mul_pow_of_mul_eq_mul hzy.symm, hk, zero_mul]⟩

/-- A unit modulo the left singular ideal has zero right annihilator in a
semiprime nil quotient of a left Bézout ring with right ACCP. -/
theorem eq_zero_of_singularDenominator_mul
    (hb : IsBezout R) (hacc : P_88.right R) (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ a, f a = 0 → IsNilpotent a) (hS : P_11 S)
    {a y : S} (ha : SingularDenominator a) (hay : a * y = 0) : y = 0 := by
  have hker (v : R) (hv : f v = 0) : v ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr hv)
  let : IsDedekindFiniteMonoid R := T_151 (T_117 (Or.inr hacc))
  let : IsDedekindFiniteMonoid S := dedekindFinite_of_radical_ker f hf hker
  let : IsBezout R := hb
  have hB := IsBezout.of_surjective f hf
  let : IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal) :=
    dedekindFinite_singular_quotient hB
  let K := denominatorTorsion hB
  by_contra hy
  obtain ⟨y₀, hy₀⟩ := hf y
  obtain ⟨x, ⟨hx0, hxK⟩, hmax⟩ := BezoutACCP.exists_max_right hacc
    (fun x => f x ≠ 0 ∧ f x ∈ K) ⟨hy₀ ▸ hy, hy₀ ▸ mem_denominatorTorsion.mpr ⟨a, ha, hay⟩⟩
  have step {v b : R} (hb' : SingularDenominator (f b)) (hbv : f b * f v = 0)
      (hv : f (x * v) ≠ 0) :
      ∃ v' b' : R, SingularDenominator (f b') ∧ b' * v' = 0 ∧
        f (x * v') ≠ 0 ∧ (b * v = 0 → x * v' * (x * v) = x * v) := by
    obtain ⟨d, p, q, u, t, hbp, hxq, hd⟩ := BezoutNilSupports.exists_left_gcd hb b x
    have hfd : SingularDenominator (f d) := by
      have hh := congrArg f hbp
      rw [map_mul] at hh
      exact (SingularDenominator.factors (hh ▸ hb')).2
    have hq0 : f q ≠ 0 := fun h => hx0 (by rw [hxq, map_mul, h, zero_mul])
    have hqK : f q ∈ K := (mul_mem_denominatorTorsion_iff hfd).mp (by rwa [← map_mul, ← hxq])
    obtain ⟨w, hw⟩ := hmax q ⟨hq0, hqK⟩ ⟨d, hxq⟩
    let r := w * t
    let z := x * r
    have expand : x * v = (x * w * u) * (b * v) + z * (x * v) := by
      conv_lhs => rw [hxq, hw, hd]
      unfold z r
      noncomm_ring
    have fix : f (z * (x * v)) = f (x * v) := by
      simpa only [map_add, map_mul, hbv, mul_zero, zero_add] using (congrArg f expand).symm
    have hfix_pow (k : ℕ) : f (z ^ k * (x * v)) = f (x * v) := by
      induction k with
      | zero => rw [pow_zero, one_mul]
      | succ k ih => rw [pow_succ', mul_assoc, map_mul, ih, ← map_mul, fix]
    obtain ⟨A, hA, hArx⟩ := mem_denominatorTorsion.mp
      (show f (r * x) ∈ K from by rw [map_mul]; exact K.mul_mem_left _ _ hxK)
    obtain ⟨b', hb'A⟩ := hf A
    obtain ⟨k, hk⟩ := exists_mul_pow_eq_zero hb f hnil hker
      (show SingularDenominator (f b') by rwa [hb'A])
      (show f b' * f (r * x) = 0 by rwa [hb'A])
    let v' := (r * x) ^ k * r
    have hpower : x * v' = z ^ (k + 1) := by
      have aux (n : ℕ) : x * (r * x) ^ n = (x * r) ^ n * x := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
      rw [← mul_assoc, aux, mul_assoc, ← pow_succ]
    have hv' : f (x * v') ≠ 0 := by
      intro h
      apply hv
      rw [← hfix_pow (k + 1), ← hpower, map_mul, h, zero_mul]
    have hb'v' : b' * v' = 0 := by rw [← mul_assoc, hk, zero_mul]
    refine ⟨v', b', hb'A ▸ hA, hb'v', hv', fun h => ?_⟩
    have hfix : z * (x * v) = x * v := by
      rw [h, mul_zero, zero_add] at expand
      exact expand.symm
    rw [hpower]
    have hpow (n : ℕ) : z ^ n * (x * v) = x * v := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, ih, hfix]
    exact hpow _
  obtain ⟨v, hnxv⟩ : ∃ v : R, f (x * v) ≠ 0 ∧ f v ∈ K := by
    by_contra! h
    apply hx0 (hS _ fun s => ?_)
    obtain ⟨v, rfl⟩ := hf s
    rw [← map_mul, ← map_mul]
    by_contra hv
    exact h (v * x) (by rwa [← mul_assoc]) (by rw [map_mul]; exact K.mul_mem_left _ _ hxK)
  obtain ⟨B, hB', hBv⟩ := mem_denominatorTorsion.mp hnxv.2
  obtain ⟨b, hbB⟩ := hf B
  have hstarted : ∃ P : R, (∃ v b, P = x * v ∧ SingularDenominator (f b) ∧ b * v = 0) ∧
      f P ≠ 0 := by
    obtain ⟨v', b', hb', hb'v, hv', -⟩ := step (show SingularDenominator (f b) by rwa [hbB])
        (show f b * f v = 0 by rwa [hbB]) hnxv.1
    exact ⟨x * v', ⟨v', b', rfl, hb', hb'v⟩, hv'⟩
  obtain ⟨P₀, hP₀⟩ := hstarted
  obtain ⟨P, ⟨⟨v, b, rfl, hb', hbv⟩, hP⟩, hPmax⟩ :=
    BezoutACCP.exists_max_right hacc
      (fun p => (∃ v b, p = x * v ∧ SingularDenominator (f b) ∧ b * v = 0) ∧ f p ≠ 0) hP₀
  -- Apply the construction again with the exact annihilation equation.
  obtain ⟨v', b', hb', hb'v', hv', hfix⟩ := step hb' (by rw [← map_mul, hbv, map_zero]) hP
  have hfix' := hfix hbv
  obtain ⟨r, hr⟩ := hPmax _ ⟨⟨v', b', rfl, hb', hb'v'⟩, hv'⟩ ⟨x * v, hfix'.symm⟩
  have he : IsIdempotentElem (f (x * v')) := by
    change f (x * v') * f (x * v') = f (x * v')
    rw [← map_mul]
    congr 1
    calc
      (x * v') * (x * v') = (x * v') * ((x * v) * r) := congrArg ((x * v') * ·) hr
      _ = _ := by rw [← mul_assoc, hfix', ← hr]
  exact hv' (eq_zero_of_singular_idempotent he
    (denominatorTorsion_le hB (by rw [map_mul]; exact K.mul_mem_right _ _ hxK)))

end DartLean.CrossedACCP

end

-- (merged from DartLean/Slop/RingTheorems/T_102125/NilTransferBase.lean)

section

/-! # First-layer reductions for a nil kernel

A nonzero nil ideal has a nonzero first layer under the crossed principal
conditions. Right ACCP passes to a square-zero extension of a domain when
the kernel of the quotient map can be divided by lifts of nonzero domain
elements.
-/

namespace DartLean.CrossedACCP

open MulOpposite

variable {R S F : Type*} [Ring R] [Ring S] [Ring F]

theorem nil_ideal_ne_pow_two (hb : IsBezout R) (hacc : P_88.right R)
    (I : Ideal R) [I.IsTwoSided] (hnil : ∀ a ∈ I, IsNilpotent a)
    (hI : I ≠ ⊥) : I ≠ I ^ 2 := by
  intro hi
  obtain ⟨x₀, hxI, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨x, ⟨hxI, hx0⟩, hmax⟩ := BezoutACCP.exists_max_right hacc
    (fun x => x ∈ I ∧ x ≠ 0) ⟨hxI, hx₀⟩
  have hx2 : x ∈ I ^ 2 := hi ▸ hxI
  have mul_rep (z : R) (hz : z ∈ I ^ 2) : ∃ a ∈ I, ∃ d ∈ I, z = a * d := by
    change z ∈ I ^ (1 + 1) at hz
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one] at hz
    refine Submodule.mul_induction_on hz (fun a ha d hd => ⟨a, ha, d, hd, rfl⟩) ?_
    rintro y z ⟨a, ha, d, hd, rfl⟩ ⟨b, hb', e, he, rfl⟩
    obtain ⟨g, p, q, s, t, hp, hq, hg⟩ := BezoutNilSupports.exists_left_gcd hb d e
    refine ⟨a * p + b * q, I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ hb'),
      g, hg ▸ I.add_mem (Ideal.mul_mem_left _ _ hd) (Ideal.mul_mem_left _ _ he), ?_⟩
    rw [hp, hq, add_mul, mul_assoc, mul_assoc]
  obtain ⟨a, ha, d, hd, hxa⟩ := mul_rep x hx2
  obtain ⟨b, hh⟩ := hmax a ⟨ha, fun hz => hx0 (by rw [hxa, hz, zero_mul])⟩ ⟨d, hxa⟩
  have hBD := hnil (b * d) (Ideal.mul_mem_left _ _ hd)
  have he : x * (1 - b * d) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hh, ← hxa, sub_self]
  exact hx0 (hBD.isUnit_one_sub.mul_left_eq_zero.mp he)

private def principalRight (a : R) : {I : Ideal Rᵐᵒᵖ // I.IsPrincipal} :=
  ⟨Ideal.span {op a}, ⟨op a, rfl⟩⟩

private theorem principalRight_le {a b : R} : principalRight a ≤ principalRight b ↔
    ∃ c : R, a = b * c := by
  change Ideal.span ({op a} : Set Rᵐᵒᵖ) ≤ Ideal.span {op b} ↔ _
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.unop, (congrArg unop hc).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨op c, (op_mul _ _).symm⟩

theorem right_accp_of_divisible_kernel_square_zero [IsDomain F]
    (hacc : P_88.right R) (g : R →+* S) (hg : Function.Surjective g) (p : S →+* F)
    (hsq : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    (hdiv : ∀ d : R, p (g d) ≠ 0 → ∀ x : R, g x = 0 → ∃ y : R, g y = 0 ∧ y * d = x) :
    P_88.right S := by
  classical
  refine wellFoundedGT_of_forall_not_strictMono fun I hI => ?_
  choose c hc using fun n => (I n).property.principal
  let a (n : ℕ) : S := (c n).unop
  have hEq (n : ℕ) : principalRight (a n) = I n := by
    apply Subtype.ext
    exact (hc n).symm
  have hne (n : ℕ) : a (n + 1) ≠ 0 := by
    intro h
    have hlt : principalRight (a n) < principalRight (a (n + 1)) := by
      rw [hEq, hEq]; exact hI (Nat.lt_succ_self _)
    change Ideal.span {op (a n)} < Ideal.span {op (a (n + 1))} at hlt
    rw [h, op_zero, Ideal.span_singleton_eq_bot.mpr rfl] at hlt
    exact not_lt_bot hlt
  have hfactor (n : ℕ) : ∃ t, a n = a (n + 1) * t := by
    apply principalRight_le.mp
    rw [hEq, hEq]
    exact hI.monotone (Nat.le_succ _)
  have hcut : ∃ k : ℕ, ∀ n : ℕ, ∃ t, p t ≠ 0 ∧ a (k + n) = a (k + n + 1) * t := by
    by_cases h : ∃ n : ℕ, p (a n) ≠ 0
    · obtain ⟨k, hk⟩ := h
      have hnonzero (n : ℕ) : p (a (k + n)) ≠ 0 := by
        intro hz
        obtain ⟨u, hu⟩ := principalRight_le.mp (show principalRight (a k) ≤ principalRight (a (k + n)) by
          rw [hEq, hEq]; exact hI.monotone (Nat.le_add_right _ _))
        exact hk (by rw [hu, map_mul, hz, zero_mul])
      refine ⟨k, fun n => ?_⟩
      obtain ⟨t, ht⟩ := hfactor (k + n)
      exact ⟨t, fun hz => hnonzero n (by rw [ht, map_mul, hz, mul_zero]), ht⟩
    · push Not at h
      refine ⟨1, fun n => ?_⟩
      obtain ⟨t, ht⟩ := hfactor (1 + n)
      exact ⟨t, fun hz => hne n (by rw [Nat.add_comm n, ht]; exact hsq _ _ (h _) hz), ht⟩
  obtain ⟨k, hk⟩ := hcut
  choose t ht0 ht using hk
  choose v hv using fun n => hg (t n)
  choose b hb using fun n => hg (a (k + n))
  have lift (n : ℕ) (u : R) (hu : g u = a (k + n)) :
      ∃ w : R, g w = a (k + (n + 1)) ∧ u = w * v n := by
    have hgzero : g (u - b (n + 1) * v n) = 0 := by
      rw [map_sub, map_mul, hu, hb, hv, ← Nat.add_assoc, ← ht, sub_self]
    obtain ⟨y, hy, hyu⟩ := hdiv (v n) (by rw [hv]; exact ht0 n) _ hgzero
    refine ⟨b (n + 1) + y, ?_, ?_⟩
    · rw [map_add, hb, hy, add_zero]
    · rw [add_mul, hyu]; abel
  let u (n : ℕ) : { z : R // g z = a (k + n) } :=
    Nat.rec ⟨b 0, hb 0⟩ (fun n z =>
      ⟨(lift n z.val z.property).choose, (lift n z.val z.property).choose_spec.1⟩) n
  let J (n : ℕ) := principalRight (u n).val
  have hJ : Monotone J := monotone_nat_of_le_succ fun n =>
    principalRight_le.mpr ⟨v n, (lift n (u n).val (u n).property).choose_spec.2⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hacc ⟨J, hJ⟩
  have hrev : J (n + 1) ≤ J n := (hn (n + 1) (Nat.le_succ _)).ge
  obtain ⟨z, hz⟩ := principalRight_le.mp hrev
  have hz' : a (k + (n + 1)) = a (k + n) * g z := by
    rw [← (u (n + 1)).property, ← (u n).property, ← map_mul, hz]
  have hle := principalRight_le.mpr ⟨g z, hz'⟩
  rw [hEq, hEq] at hle
  exact (not_le_of_gt (hI (by omega))) hle

end DartLean.CrossedACCP

end

-- (merged from DartLean/Slop/RingTheorems/T_102125/Primitive.lean)

section

/-! # Primitive columns in a semiprime nil quotient

Maximize the principal right ideal of a lift whose left cyclic ideal is
independent from a copy of the complementary column and a nonsingular cyclic.
-/

namespace DartLean.CrossedACCP

variable {R S : Type*} [Ring R] [Ring S]

theorem primitive_map (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ a, f a = 0 → IsNilpotent a) {e : R}
    (he : TauCeti.IsPrimitiveIdempotent e) : TauCeti.IsPrimitiveIdempotent (f e) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (he.isIdempotentElem.map f)
    (fun h => he.ne_zero (he.isIdempotentElem.eq_zero_of_isNilpotent (hnil e h))) ?_
  intro a ha hea hae
  have h₁ : a * f (1 - e) = 0 := by rw [map_sub, map_one, mul_sub, mul_one, hae, sub_self]
  have h₂ : f (1 - e) * a = 0 := by rw [map_sub, map_one, sub_mul, one_mul, hea, sub_self]
  obtain ⟨d, hd, hdp, hd₁, hd₂⟩ :=
    exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent f (fun a ha => hnil a ha) a
      (RingHom.mem_range.mpr (hf a)) ha (1 - e) he.isIdempotentElem.one_sub h₁ h₂
  rw [mul_sub, mul_one, sub_eq_zero] at hd₁
  rw [sub_mul, one_mul, sub_eq_zero] at hd₂
  rcases he.eq_zero_or_eq hd hd₂.symm hd₁.symm with rfl | rfl
  · left; simpa using hdp.symm
  · exact Or.inr hdp.symm

private theorem left_principal_triple (hb : IsBezout R) (x y z : R) :
    ∃ d p q r a b c : R, x = p * d ∧ y = q * d ∧ z = r * d ∧
      d = a * x + b * y + c * z := by
  let : IsBezout R := hb
  obtain ⟨d, hd⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span ({x, y, z} : Set R))
    (Submodule.fg_span (Set.toFinite _))).principal
  have hmem {v : R} : v ∈ Ideal.span ({x, y, z} : Set R) ↔ ∃ a : R, a * d = v := by
    rw [hd]; exact Ideal.mem_span_singleton'
  obtain ⟨p, hp⟩ := hmem.mp (Ideal.subset_span (by simp : x ∈ ({x, y, z} : Set R)))
  obtain ⟨q, hq⟩ := hmem.mp (Ideal.subset_span (by simp : y ∈ ({x, y, z} : Set R)))
  obtain ⟨r, hr⟩ := hmem.mp (Ideal.subset_span (by simp : z ∈ ({x, y, z} : Set R)))
  have : d ∈ Submodule.span R ({x, y, z} : Set R) := hmem.mpr ⟨1, one_mul d⟩
  obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp this
  exact ⟨d, p, q, r, a, b, c, hp.symm, hq.symm, hr.symm, habc.symm⟩

private abbrev SplitTriple (x u v : S) : Prop :=
  ∀ a b c : S, a * x + b * u + c * v = 0 → a * x = 0 ∧ b * u = 0 ∧ c * v = 0

private theorem splitTriple_of_column {e x v : S} (he : IsIdempotentElem e)
    (hx : x * e = x) (hv : v * e = v)
    (h : Disjoint (Ideal.span {x} : Ideal S) (Ideal.span {v})) : SplitTriple x (1 - e) v := by
  intro a b c habc
  have h₁ : (a * x + b * (1 - e) + c * v) * e = 0 := by rw [habc, zero_mul]
  simp only [add_mul, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero, hx, hv, add_zero] at h₁
  have h₂ : a * x ∈ (Ideal.span {x} : Ideal S) ⊓ Ideal.span {v} := by
    refine ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    rw [eq_neg_of_add_eq_zero_left h₁]
    exact (Ideal.span {v}).neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have h₃ : a * x = 0 := Ideal.mem_bot.mp (h.eq_bot ▸ h₂)
  rw [h₃, zero_add] at h₁
  rw [h₃, h₁, zero_add, add_zero] at habc
  exact ⟨h₃, habc, h₁⟩

private theorem exists_nonsingular_preimage {d r v : S} (hvd : r * d = v)
    (hv0 : v ≠ 0) (hvN : Disjoint (Ideal.span {v} : Ideal S) (singularIdeal S).asIdeal) :
    ∃ w : S, w * d ≠ 0 ∧ (∀ a, a * (w * d) = 0 → a * w = 0) ∧
      Disjoint (Ideal.span {w} : Ideal S) (singularIdeal S).asIdeal ∧
      w * d ∈ (Ideal.span {v} : Ideal S) := by
  have hv : v ∉ singularIdeal S := fun hz =>
    hv0 (Ideal.mem_bot.mp (hvN.eq_bot ▸ ⟨Ideal.subset_span rfl, hz⟩))
  let m := LinearMap.mulRight S d
  let W := Submodule.comap m (Ideal.span ({v} : Set S) : Submodule S S)
  let K := W ⊓ LinearMap.ker m
  have hrW : r ∈ W := by
    change r * d ∈ (Ideal.span ({v} : Set S))
    rw [hvd]; exact Ideal.subset_span rfl
  have hn : ¬ IsEssentialIn K W := by
    intro he
    apply hv
    refine mem_singularIdeal.mpr fun I hI hbot => ?_
    obtain ⟨a₀, ha₀, ha₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    by_cases hz : a₀ * r = 0
    · exact ha₀0 (Ideal.mem_bot.mp (hbot ▸
        ⟨mem_leftAnnihilator_singleton.mpr (by rw [← hvd, ← mul_assoc, hz, zero_mul]), ha₀⟩))
    obtain ⟨b, hb0, hb⟩ := exists_smul_mem_of_isEssentialIn he (W.smul_mem a₀ hrW) hz
    have hBr : b * (a₀ * r) ∈ K := hb
    have hBr0 : b * (a₀ * r) ≠ 0 := hb0
    have hann : (b * a₀) * v = 0 := by
      rw [← hvd, ← mul_assoc, mul_assoc b]
      exact hBr.2
    have hbaMem : b * a₀ ∈ leftAnnihilator ({v} : Set S) ⊓ I :=
      ⟨mem_leftAnnihilator_singleton.mpr hann, I.smul_mem b ha₀⟩
    have hba := Ideal.mem_bot.mp (hbot ▸ hbaMem)
    exact hBr0 (by rw [← mul_assoc, hba, zero_mul])
  have hd : ∃ U : Submodule S S, U ≤ W ∧ U ≠ ⊥ ∧ K ⊓ U = ⊥ := by
    by_contra! h
    exact hn ⟨inf_le_left, fun U hU hU0 => h U hU hU0⟩
  obtain ⟨U, hUW, hU0, hKU⟩ := hd
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have hwW := hUW hw
  have hinj (a : S) (ha : a * (w * d) = 0) : a * w = 0 := by
    refine Ideal.mem_bot.mp (hKU ▸ ⟨⟨W.smul_mem a hwW, ?_⟩, U.smul_mem a hw⟩)
    change (a * w) * d = 0
    rwa [mul_assoc]
  have hwd0 : w * d ≠ 0 := fun h => hw0 (by simpa using hinj 1 (by rw [h, mul_zero]))
  have hwd : w * d ∈ (Ideal.span {v} : Ideal S) := hwW
  have hwN : Disjoint (Ideal.span {w} : Ideal S) (singularIdeal S).asIdeal := by
    refine disjoint_iff_inf_le.mpr fun x hx => Ideal.mem_bot.mpr ?_
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx.1
    have himage : x * d ∈ (Ideal.span {v} : Ideal S) := by
      rw [← ha, mul_assoc]
      exact Ideal.mul_mem_left _ _ hwd
    have hmem : x * d ∈ (Ideal.span {v} : Ideal S) ⊓ (singularIdeal S).asIdeal :=
      ⟨himage, (singularIdeal S).mul_mem_right _ _ hx.2⟩
    have hzero := Ideal.mem_bot.mp (hvN.eq_bot ▸ hmem)
    rw [← ha]
    exact hinj a (by rwa [← mul_assoc, ha])
  exact ⟨w, hwd0, hinj, hwN, hwd⟩

/-- A primitive column cannot contain a nonsingular cyclic and a disjoint
nonzero cyclic. The maximality takes place upstairs, so it only uses right
ACCP on the original ring. -/
theorem not_disjoint_cyclic_of_primitive (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* S) (hf : Function.Surjective f) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hS : P_11 S) {e : R} (he : TauCeti.IsPrimitiveIdempotent e) {y v : S}
    (hy0 : y ≠ 0) (hv0 : v ≠ 0) (hyE : y * f e = y) (hvE : v * f e = v)
    (hyv : Disjoint (Ideal.span {y} : Ideal S) (Ideal.span {v}))
    (hvN : Disjoint (Ideal.span {v} : Ideal S) (singularIdeal S).asIdeal) : False := by
  set E := f e with h_E
  have hE := primitive_map f hf hnil he
  have hei := he.isIdempotentElem
  have hEi := hE.isIdempotentElem
  have hker (a : R) (ha : f a = 0) : a ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr ha)
  let : IsDedekindFiniteMonoid R := T_151 (T_117 (Or.inr hacc))
  let : IsDedekindFiniteMonoid S := dedekindFinite_of_radical_ker f hf hker
  let P (x : R) : Prop := e * x = x ∧ f x ≠ 0 ∧ ∃ u v : S, v ≠ 0 ∧
    SplitTriple (f x) u v ∧ (∀ a : S, a * u = 0 ↔ a * (1 - E) = 0) ∧
      Disjoint (Ideal.span {v} : Ideal S) (singularIdeal S).asIdeal
  obtain ⟨r, hr⟩ : ∃ r : S, E * r * y ≠ 0 := by
    by_contra! h
    apply hy0 (hS y fun r => ?_)
    calc y * r * y = y * (E * r * y) := by simp only [← mul_assoc, hyE]
    _ = _ := by rw [h, mul_zero]
  obtain ⟨c, hc⟩ := hf (r * y)
  have hec : f (e * c) = E * r * y := by rw [map_mul, hc, mul_assoc]
  have hstart : P (e * c) := by
    refine ⟨by rw [← mul_assoc, hei.eq], hec ▸ hr, 1 - E, v, hv0, ?_, fun _ => Iff.rfl, hvN⟩
    rw [hec]
    apply splitTriple_of_column hEi (by simp only [mul_assoc, ← h_E, hyE]) hvE
    refine hyv.mono_left ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  obtain ⟨x, ⟨hex, hx0, u, v, hv0, hsep, hu, hvN⟩, hmax⟩ :=
    BezoutACCP.exists_max_right hacc P hstart
  obtain ⟨u₁, hu₁⟩ := hf u
  obtain ⟨v₁, hv₁⟩ := hf v
  obtain ⟨d, p, q, r, a, b, c, hp, hq, hr, hd⟩ := left_principal_triple hb x u₁ v₁
  set p' := e * p with h_p'
  set q' := (1 - E) * f q with h_q'
  have hp' : x = p' * d := by rw [h_p', mul_assoc, ← hp, hex]
  have hpd : f p' * f d = f x := by rw [← map_mul, ← hp']
  have huE : (1 - E) * u = u := by
    have h0 := (hu E).mpr (by rw [mul_sub, mul_one, hEi.eq, sub_self])
    rw [sub_mul, one_mul, h0, sub_zero]
  have hqd : q' * f d = u := by rw [h_q', mul_assoc, ← map_mul, ← hq, hu₁, huE]
  have hrd : f r * f d = v := by rw [← map_mul, ← hr, hv₁]
  obtain ⟨w, hwd0, hwd', hwN, hwd⟩ := exists_nonsingular_preimage hrd hv0 hvN
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp hwd
  have Pp : P p' := by
    refine ⟨by rw [h_p', ← mul_assoc, hei.eq], fun h => hx0 (by rw [← hpd, h, zero_mul]),
      q', w, fun h => hwd0 (by rw [h, zero_mul]), ?_, ?_, hwN⟩
    · intro l m n heq
      have hh := congrArg (· * f d) heq
      have hh' : l * f x + m * u + (n * k) * v = 0 := by
        simpa only [add_mul, mul_assoc, hpd, hqd, ← hk, zero_mul] using hh
      obtain ⟨-, hmu, hnk⟩ := hsep _ _ _ hh'
      have hmw : m * q' = 0 := by rw [h_q', ← mul_assoc, (hu m).mp hmu, zero_mul]
      have hn : n * w = 0 := hwd' n (by rw [← hk, ← mul_assoc]; exact hnk)
      rw [hmw, hn, add_zero, add_zero] at heq
      exact ⟨heq, hmw, hn⟩
    · intro z
      refine ⟨fun h => (hu z).mp ?_, fun h => ?_⟩
      · rw [← hqd, ← mul_assoc, h, zero_mul]
      · rw [h_q', ← mul_assoc, h, zero_mul]
  obtain ⟨l, hl⟩ := hmax p' Pp ⟨d, hp'⟩
  have hxl : f x * f l * f d = f x := by rw [← map_mul, ← hl, hpd]
  have hdeq : f d = f a * f x + f b * u + f c * v := by
    rw [hd, map_add, map_add, map_mul, map_mul, map_mul, hu₁, hv₁]
  set g := f x * f l * f a with h_g
  have hgx : g * f x = f x := by
    have h : (g - 1) * f x + (f x * f l * f b) * u + (f x * f l * f c) * v = 0 := by
      calc
        _ = f x * f l * f d - f x := by rw [hdeq, h_g]; noncomm_ring
        _ = 0 := sub_eq_zero.mpr hxl
    have hzero := (hsep _ _ _ h).1
    rwa [sub_mul, one_mul, sub_eq_zero] at hzero
  have hEx : E * f x = f x := by rw [h_E, ← map_mul, hex]
  have hEg : E * g = g := by rw [h_g, ← mul_assoc, ← mul_assoc, hEx]
  set j := g * E with h_j
  have hj : IsIdempotentElem j := by
    change (g * E) * (g * E) = g * E
    have hg : g * g = g := by
      calc
        g * g = g * (f x * f l * f a) := congrArg (g * ·) h_g
        _ = g := by rw [← mul_assoc, ← mul_assoc, hgx]
    calc
      _ = g * (E * g) * E := by simp only [mul_assoc]
      _ = _ := by rw [hEg, hg]
  have hjx : j * f x = f x := by rw [h_j, mul_assoc, hEx, hgx]
  have hj0 : j ≠ 0 := fun h => hx0 (by rw [h, zero_mul] at hjx; exact hjx.symm)
  have hjE : j * E = j := by rw [h_j, mul_assoc, hEi.eq]
  have hEj : E * j = j := by rw [h_j, ← mul_assoc, hEg]
  have hEq : j = E := (hE.eq_zero_or_eq hj hEj hjE).resolve_left hj0
  have hxann (z : S) : z * f x = 0 → z * E = 0 := by
    intro hz
    rw [← hEq]
    simp only [h_j, h_g, ← mul_assoc, hz, zero_mul]
  set A := f a * E + f b * (1 - E) with h_A
  have proj (s : S) : (s * f d = f x → s * A = E) ∧
      (s * f d = u → s * A = 1 - E) ∧ (s * f d = v → s * A = 0) := by
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · have h : (s * f a - 1) * f x + (s * f b) * u + (s * f c) * v = 0 := by
        calc
          _ = s * f d - (f x) := by rw [hdeq]; noncomm_ring
          _ = 0 := sub_eq_zero.mpr hh
      obtain ⟨h₁, h₂, -⟩ := hsep _ _ _ h
      have h₃ := hxann _ h₁
      rw [sub_mul, one_mul, sub_eq_zero] at h₃
      rw [h_A, mul_add, ← mul_assoc, ← mul_assoc, h₃, (hu _).mp h₂, add_zero]
    · have h : (s * f a) * f x + (s * f b - 1) * u + (s * f c) * v = 0 := by
        calc
          _ = s * f d - (u) := by rw [hdeq]; noncomm_ring
          _ = 0 := sub_eq_zero.mpr hh
      obtain ⟨h₁, h₂, -⟩ := hsep _ _ _ h
      have h₃ := (hu _).mp h₂
      rw [sub_mul, one_mul, sub_eq_zero] at h₃
      rw [h_A, mul_add, ← mul_assoc, ← mul_assoc, hxann _ h₁, h₃, zero_add]
    · have h : (s * f a) * f x + (s * f b) * u + (s * f c - 1) * v = 0 := by
        calc
          _ = s * f d - (v) := by rw [hdeq]; noncomm_ring
          _ = 0 := sub_eq_zero.mpr hh
      obtain ⟨h₁, h₂, -⟩ := hsep _ _ _ h
      rw [h_A, mul_add, ← mul_assoc, ← mul_assoc, hxann _ h₁, (hu _).mp h₂, add_zero]
  have hA : IsUnit A := isUnit_iff_exists_inv'.mpr ⟨f p' + q', by
    rw [add_mul, (proj _).1 hpd, (proj _).2.1 hqd]
    abel⟩
  have hr0 := hA.mul_left_eq_zero.mp ((proj _).2.2 hrd)
  exact hv0 (by rw [← hrd, hr0, zero_mul])

end DartLean.CrossedACCP

end

-- (merged from DartLean/Slop/RingTheorems/T_102125/EssentialSingular.lean)

section

/-! # The obstruction to an essential singular ideal

Two left principalizations at one maximal right cyclic ideal produce an exact
idempotent in the original ring. A nonzero corner from the singular ideal then
strictly enlarges that cyclic ideal.
-/

namespace DartLean.CrossedACCP

variable {R S : Type*} [Ring R] [Ring S]

private theorem left_annihilator_zero_of_essential_singular (hS : P_11 S)
    (hess : IsEssential (singularIdeal S).asIdeal) {x : S}
    (hx : ∀ z ∈ singularIdeal S, x * z = 0) : x = 0 := by
  let L := leftAnnihilator (singularIdeal S : Set S)
  have hL : L ⊓ (singularIdeal S).asIdeal = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => Ideal.mem_bot.mpr (hS y fun r => ?_)
    rw [mul_assoc]
    exact mem_leftAnnihilator.mp hy.1 _ ((singularIdeal S).mul_mem_left _ _ hy.2)
  have hL0 : L = ⊥ := by
    by_contra h
    exact hess L h (by rw [inf_comm]; exact hL)
  exact Ideal.mem_bot.mp (hL0 ▸ (mem_leftAnnihilator.mpr hx : x ∈ L))

private theorem exists_right_multiple_one_sub_pow (x a : R) (n : ℕ) :
    ∃ r : R, 1 - (1 - x * a) ^ n = x * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + a * (1 - x * a) ^ n, ?_⟩
    rw [mul_add, ← hr, ← mul_assoc, pow_succ']
    noncomm_ring

private theorem eq_mul_pow_of_mul_eq_mul' {a x k : R} (h : a * x = x * k) (n : ℕ) :
    a ^ n * x = x * k ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, ← pow_succ']

/-- If a nonzero semiprime ring is a nil quotient of a left Bézout ring with right
ACCP, its left singular ideal cannot be essential. -/
theorem not_isEssential_singular [Nontrivial S]
    (hb : IsBezout R) (hacc : P_88.right R) (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ a, f a = 0 → IsNilpotent a) (hS : P_11 S) :
    ¬ IsEssential (singularIdeal S).asIdeal := by
  intro hess
  have hker (v : R) (hv : f v = 0) : v ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr hv)
  let : IsDedekindFiniteMonoid R := T_151 (T_117 (Or.inr hacc))
  let : IsDedekindFiniteMonoid S := dedekindFinite_of_radical_ker f hf hker
  let : IsBezout R := hb
  have hB := IsBezout.of_surjective f hf
  let : IsDedekindFiniteMonoid (S ⧸ (singularIdeal S).asIdeal) :=
    dedekindFinite_singular_quotient hB
  have faith {a : S} (ha : a ≠ 0) : ∃ z ∈ singularIdeal S, a * z ≠ 0 := by
    by_contra! h
    exact ha (left_annihilator_zero_of_essential_singular hS hess h)
  let P (x : R) := f x ≠ 0 ∧ ∃ u ∈ singularIdeal S, u ≠ 0 ∧ f x * u = 0
  have hex : ∃ x : R, P x := by
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show (singularIdeal S).asIdeal ≠ ⊥ by simpa using hess ⊤ top_ne_bot)
    have hL : leftAnnihilator ({z} : Set S) ≠ ⊥ := by
      simpa using (mem_singularIdeal.mp hz) ⊤ top_ne_bot
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨x, rfl⟩ := hf a
    exact ⟨x, ha0, z, hz, hz0, mem_leftAnnihilator_singleton.mp ha⟩
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨x, ⟨hx0, u, hu, hu0, hxu⟩, hmax⟩ := BezoutACCP.exists_max_right hacc P hx₀
  have join (y : R) {v : S} (hv : v ∈ singularIdeal S) (hxv : f x * v = 0)
      (hyv : f y * v ≠ 0) : ∃ b d s t : R, x = x * b * d ∧ d = s * x + t * y := by
    obtain ⟨d, p, q, s, t, hp, hq, hd⟩ := BezoutNilSupports.exists_left_gcd hb x y
    have hdv : f d * v ≠ 0 := fun h => hyv (by rw [hq, map_mul, mul_assoc, h, mul_zero])
    have hpd : f p * (f d * v) = 0 := by rw [← mul_assoc, ← map_mul, ← hp, hxv]
    have hp0 : f p ≠ 0 := fun h => hx0 (by rw [hp, map_mul, h, zero_mul])
    obtain ⟨b, hb'⟩ := hmax p ⟨hp0, f d * v, (singularIdeal S).mul_mem_left _ _ hv, hdv, hpd⟩ ⟨d, hp⟩
    exact ⟨b, d, s, t, by rw [← hb', ← hp], hd⟩
  obtain ⟨r, hr⟩ : ∃ r, u * r * u ≠ 0 := by
    by_contra! h
    exact hu0 (hS _ h)
  obtain ⟨y, hy⟩ := hf (u * r)
  have hyZ : f y ∈ singularIdeal S := hy ▸ (singularIdeal S).mul_mem_right _ _ hu
  obtain ⟨b, d, s, t, hxd, hd⟩ := join y hu hxu (by rwa [hy])
  set c : R := 1 - b * d with hc
  have hxc : x * c = 0 := by
    change x * (1 - b * d) = 0
    rw [mul_sub, mul_one, ← mul_assoc, ← hxd, sub_self]
  have hleft : ¬ CancelsOnRight (f b * f d) := by
    intro hreg
    have hdreg := cancels_factor_right hB hreg
    have hsx : CancelsOnRight (f s * f x) := by
      intro a ha
      have hty : f t * f y ∈ singularIdeal S := (singularIdeal S).mul_mem_left _ _ hyZ
      have hi : leftAnnihilator ({f t * f y} : Set S) ⊓ Ideal.span {a} = ⊥ := by
        refine eq_bot_iff.mpr fun v hv => Ideal.mem_bot.mpr (hdreg v ?_)
        have h₁ := mem_leftAnnihilator_singleton.mp hv.1
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hv.2
        have h₂ : v * (f s * f x) = 0 := by rw [← hq, mul_assoc, ha, mul_zero]
        rw [hd, map_add, map_mul, map_mul, mul_add, h₁, h₂, add_zero]
      exact Ideal.span_singleton_eq_bot.mp (by
        by_contra h
        exact (mem_singularIdeal.mp hty) _ h hi)
    have hxreg := cancels_factor_right hB hsx
    have hcZ := mem_singular_of_mul_eq_zero hB hxreg
      (show f x * f c = 0 by rw [← map_mul, hxc, map_zero])
    have h1 : singularMap (f c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hcZ
    have hy0 : singularMap (f y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hyZ
    have h1' : singularMap (f b * f s) * singularMap (f x) = 1 := by
      simp only [hc, map_sub, map_one, map_mul, hd, map_add, hy0, mul_zero,
        add_zero, sub_eq_zero] at h1
      rw [map_mul, mul_assoc]
      exact h1.symm
    exact hu0 (eq_zero_of_singularDenominator_mul hb hacc f hf hnil hS
      (show SingularDenominator (f x) from isUnit_iff_exists_inv'.mpr ⟨_, h1'⟩) hxu)
  simp only [CancelsOnRight, not_forall] at hleft
  obtain ⟨a, ha, ha0⟩ := hleft
  obtain ⟨h, hh⟩ := hf a
  have hhbd : f h * (f b * f d) = 0 := by rwa [hh]
  have hhc : f h * f c = f h := by rw [hc, map_sub, map_one, map_mul, mul_sub, mul_one, hhbd, sub_zero]
  obtain ⟨z, hz, hhz⟩ := faith (hh ▸ ha0)
  have hv : f c * z ∈ singularIdeal S := (singularIdeal S).mul_mem_left _ _ hz
  have hxv : f x * (f c * z) = 0 := by rw [← mul_assoc, ← map_mul, hxc, map_zero, zero_mul]
  have hhv : f h * (f c * z) ≠ 0 := by rw [← mul_assoc, hhc]; exact hhz
  obtain ⟨B, D, A, T, hxD, hD⟩ := join h hv hxv hhv
  have h₂ : x = (x * B * A) * x + (x * B * T) * h := by
    calc
      x = (x * B) * D := hxD
      _ = _ := by rw [hD]; noncomm_ring
  have hT : (x * B * T) * (h * c) = 0 := by
    have hhx := congrArg (· * c) h₂
    simpa only [add_mul, mul_assoc, hxc, mul_zero, zero_add] using hhx.symm
  let g := B * T * h * b * d
  have hg : f g = 0 := by
    simp only [g, map_mul, mul_assoc, hhbd, mul_zero]
  have hgx : (1 - x * B * A) * x = x * g := by
    have hc' : h * b * d = h - h * c := by rw [hc]; noncomm_ring
    calc
      _ = (x * B * T) * h := by
        rw [sub_mul, one_mul]
        calc
          _ = ((x * B * A) * x + (x * B * T) * h) - (x * B * A) * x :=
            congrArg (· - (x * B * A) * x) h₂
          _ = _ := by abel
      _ = (x * B * T) * (h - h * c) := by rw [mul_sub, hT, sub_zero]
      _ = x * g := by rw [← hc']; unfold g; noncomm_ring
  obtain ⟨k, hk⟩ := hnil _ hg
  let E := 1 - (1 - x * B * A) ^ k
  have hEx : E * x = x := by
    change (1 - (1 - x * B * A) ^ k) * x = x
    rw [sub_mul, one_mul, eq_mul_pow_of_mul_eq_mul' hgx, hk, mul_zero, sub_zero]
  obtain ⟨q, hEq⟩ := exists_right_multiple_one_sub_pow x (B * A) k
  have hE : E = x * q := by simpa only [E, mul_assoc] using hEq
  have he : IsIdempotentElem E := by
    change E * E = E
    calc
      E * E = E * (x * q) := congrArg (E * ·) hE
      _ = E := by rw [← mul_assoc, hEx, ← hE]
  set F := 1 - E with hFdef
  have hF : IsIdempotentElem F := he.one_sub
  have hF0 : f F ≠ 0 := by
    intro hz
    have h1 : f x * f q = 1 := by
      rw [hFdef, map_sub, map_one, hE, map_mul, sub_eq_zero] at hz
      exact hz.symm
    exact hu0 ((isUnit_iff_exists_inv.mpr ⟨f q, h1⟩).mul_right_eq_zero.mp hxu)
  obtain ⟨z, hz, hzF⟩ := faith hF0
  set w := f F * z with hwdef
  have hw : w ∈ singularIdeal S := (singularIdeal S).mul_mem_left _ _ hz
  have hNF : Ideal.span ({f F} : Set S) ≠ ⊥ := fun h => hF0 (Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((mem_singularIdeal.mp hw) _ hNF)
  have haF : a * f F = a := (TauCeti.mem_span_singleton_iff_mul_eq_self (hF.map f)).mp ha.2
  obtain ⟨s', hs'⟩ : ∃ s' : S, f F * s' * a ≠ 0 := by
    by_contra! h
    apply ha0 (hS _ fun r => ?_)
    calc
      a * r * a = (a * f F) * r * a := by rw [haF]
      _ = a * (f F * r * a) := by simp only [mul_assoc]
      _ = 0 := by rw [h r, mul_zero]
  obtain ⟨l, hl⟩ := hf (s' * a)
  set Q := F * l * F with hQdef
  have hQ : f Q = f F * s' * a := by
    rw [hQdef, map_mul, map_mul, hl, mul_assoc, mul_assoc, haF, mul_assoc]
  have hzQ : Q ≠ 0 := fun h => hs' (by rw [← hQ, h, map_zero])
  have hFE : F * E = 0 := by rw [hFdef, sub_mul, one_mul, he.eq, sub_self]
  have hEF : E * F = 0 := by rw [hFdef, mul_sub, mul_one, he.eq, sub_self]
  have hQx : Q * x = 0 := by
    have hFx : F * x = 0 := by rw [hFdef, sub_mul, one_mul, hEx, sub_self]
    rw [hQdef, mul_assoc, hFx, mul_zero]
  have hEw : f E * w = 0 := by rw [hwdef, ← mul_assoc, ← map_mul, hEF, map_zero, zero_mul]
  have hQw : f Q * w = 0 := by
    rw [hQ, mul_assoc, mem_leftAnnihilator_singleton.mp ha.1, mul_zero]
  have hsum : (E + Q) * x = x := by rw [add_mul, hEx, hQx, add_zero]
  have hsum0 : f (E + Q) ≠ 0 := fun h => hx0 (by rw [← hsum, map_mul, h, zero_mul])
  obtain ⟨t', ht'⟩ := hmax (E + Q) ⟨hsum0, w, hw, hzF,
      by rw [map_add, add_mul, hEw, hQw, add_zero]⟩ ⟨x, hsum.symm⟩
  apply hzQ
  have hFQ : F * Q = Q := by rw [hQdef, ← mul_assoc, ← mul_assoc, hF.eq]
  have hFx : F * x = 0 := by rw [hFdef, sub_mul, one_mul, hEx, sub_self]
  calc
    Q = F * (E + Q) := by rw [mul_add, hFE, hFQ, zero_add]
    _ = 0 := by rw [ht', ← mul_assoc, hFx, zero_mul]

end DartLean.CrossedACCP

end

-- (merged from DartLean/Slop/RingTheorems/T_102125/QuotientGoldie.lean)

section

/-! # The semiprime nil quotient is left Goldie

Its primitive columns are either uniform and nonsingular or essentially
singular. The latter columns form a central corner and the essential-singular
obstruction makes that corner zero. The remaining columns supply finite
uniform dimension and nonsingularity.
-/

open scoped BigOperators

namespace DartLean.CrossedACCP

variable {R S : Type*} [Ring R] [Ring S]

private theorem column_dichotomy (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* S) (hf : Function.Surjective f) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hS : P_11 S) {e : R} (he : TauCeti.IsPrimitiveIdempotent e) :
    let V : Ideal S := Ideal.span {f e}
    IsEssentialIn ((singularIdeal S).asIdeal ⊓ V) V ∨
      (IsUniformSubmodule V ∧ Disjoint V (singularIdeal S).asIdeal) := by
  let V : Ideal S := Ideal.span {f e}
  let Z := (singularIdeal S).asIdeal
  have he' := primitive_map f hf hnil he
  change IsEssentialIn (Z ⊓ V) V ∨ IsUniformSubmodule V ∧ Disjoint V Z
  by_cases h : IsEssentialIn (Z ⊓ V) V
  · exact Or.inl h
  have hex : ∃ U : Ideal S, U ≤ V ∧ U ≠ ⊥ ∧ Disjoint U Z := by
    by_contra! hcon
    apply h
    refine ⟨inf_le_right, fun U hUV hU0 hUZ => ?_⟩
    have hu : Disjoint U Z := by
      rw [disjoint_iff, inf_comm]
      rwa [inf_assoc, inf_eq_right.mpr hUV] at hUZ
    exact hcon U hUV hU0 hu
  obtain ⟨U, hUV, hU0, hUZ⟩ := hex
  have prohibit {A B : Ideal S} (hA : A ≤ V) (hB : B ≤ V) (hA0 : A ≠ ⊥) (hB0 : B ≠ ⊥)
      (hAB : Disjoint A B) (hBZ : Disjoint B Z) : False := by
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA0
    obtain ⟨b, hbB, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB0
    have haV := (TauCeti.mem_span_singleton_iff_mul_eq_self he'.isIdempotentElem).mp (hA haA)
    have hbV := (TauCeti.mem_span_singleton_iff_mul_eq_self he'.isIdempotentElem).mp (hB hbB)
    have ha := (Ideal.span_singleton_le_iff_mem A).mpr haA
    have hb' := (Ideal.span_singleton_le_iff_mem B).mpr hbB
    exact not_disjoint_cyclic_of_primitive hb hacc f hf hnil hS he ha0 hb0 haV hbV
      (hAB.mono ha hb') (hBZ.mono_left hb')
  have hVZ : Disjoint V Z := by
    rw [disjoint_iff]
    by_contra hn
    exact prohibit inf_le_left hUV hn hU0 (hUZ.symm.mono_left inf_le_right) hUZ
  refine Or.inr ⟨⟨fun h0 => he'.ne_zero (Ideal.span_singleton_eq_bot.mp h0),
    fun A B hA hB hA0 hB0 hAB => ?_⟩, hVZ⟩
  exact prohibit hA hB hA0 hB0 (disjoint_iff.mpr hAB) (hVZ.mono_left hB)

/-- A column essentially covered by singular elements has no nonzero maps into a
nonsingular column. Here right multiplication realizes the column map. -/
private theorem cross_eq_zero_of_singular_column {e g : S}
    (he : IsIdempotentElem e) (hg : IsIdempotentElem g)
    (hess : IsEssentialIn ((singularIdeal S).asIdeal ⊓ Ideal.span {e}) (Ideal.span {e}))
    (hdisj : Disjoint (Ideal.span {g} : Ideal S) (singularIdeal S).asIdeal) (r : S) :
    e * r * g = 0 := by
  let x := e * r * g
  have hxg : x * g = x := by rw [show x = e * r * g from rfl, mul_assoc, hg.eq]
  have hxe : e * x = x := by rw [show x = e * r * g from rfl, ← mul_assoc, ← mul_assoc, he.eq]
  have hxcol := (TauCeti.mem_span_singleton_iff_mul_eq_self hg).mpr hxg
  suffices hxZ : x ∈ singularIdeal S by
    have hx : x ∈ (Ideal.span {g} : Ideal S) ⊓ (singularIdeal S).asIdeal := ⟨hxcol, hxZ⟩
    exact Ideal.mem_bot.mp (hdisj.eq_bot ▸ hx)
  refine mem_singularIdeal.mpr fun K hK hbot => ?_
  obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hae : a * e = 0
  · have hax : a * x = 0 := by rw [← hxe, ← mul_assoc, hae, zero_mul]
    have ha : a ∈ leftAnnihilator ({x} : Set S) ⊓ K := ⟨mem_leftAnnihilator_singleton.mpr hax, haK⟩
    exact ha0 (Ideal.mem_bot.mp (hbot ▸ ha))
  have haV := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (show (a * e) * e = a * e by
    rw [mul_assoc, he.eq])
  obtain ⟨b, hba0, hbaZ⟩ := exists_smul_mem_of_isEssentialIn hess haV hae
  have hbx : (b * a) * x ∈ (Ideal.span {g} : Ideal S) ⊓ (singularIdeal S).asIdeal := by
    refine ⟨Ideal.mul_mem_left _ _ hxcol, ?_⟩
    change (b * a) * x ∈ singularIdeal S
    rw [← hxe, ← mul_assoc]
    exact (singularIdeal S).mul_mem_right _ _ (by
      change b * a * e ∈ (singularIdeal S).asIdeal
      rw [mul_assoc]; exact hbaZ.1)
  have hz : (b * a) * x = 0 := Ideal.mem_bot.mp (hdisj.eq_bot ▸ hbx)
  have hmem : b * a ∈ leftAnnihilator ({x} : Set S) ⊓ K := ⟨mem_leftAnnihilator_singleton.mpr hz,
    K.smul_mem b haK⟩
  have hzero := Ideal.mem_bot.mp (hbot ▸ hmem)
  exact hba0 (by rw [smul_eq_mul, ← mul_assoc, hzero, zero_mul])

theorem isEssentialIn_singular_sum {ι : Type*} (e : ι → S)
    (he : OrthogonalIdempotents e) (I : Finset ι)
    (hess : ∀ i ∈ I, IsEssentialIn ((singularIdeal S).asIdeal ⊓ Ideal.span {e i}) (Ideal.span {e i})) :
    IsEssentialIn ((singularIdeal S).asIdeal ⊓ Ideal.span {∑ i ∈ I, e i})
      (Ideal.span {∑ i ∈ I, e i}) := by
  classical
  let pre (i : ι) := Submodule.comap (LinearMap.mulRight S (e i))
    ((singularIdeal S).asIdeal : Submodule S S)
  have hpre (i : ι) (hi : i ∈ I) : IsEssential (pre i) := by
    intro K hK hbot
    by_cases h : ∀ a ∈ K, a * e i = 0
    · obtain ⟨a, haK, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have haPre : a ∈ pre i := by
        change a * e i ∈ (singularIdeal S).asIdeal
        rw [h a haK]
        exact zero_mem _
      have ha : a ∈ pre i ⊓ K := ⟨haPre, haK⟩
      exact ha0 (Ideal.mem_bot.mp (hbot ▸ ha))
    · push Not at h
      obtain ⟨a, haK, ha0⟩ := h
      have haV := (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mpr
        (show (a * e i) * e i = a * e i by rw [mul_assoc, (he.idem i).eq])
      obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn (hess i hi) haV ha0
      have ha : r * a ∈ pre i ⊓ K :=
        ⟨show (r * a) * e i ∈ (singularIdeal S).asIdeal by rw [mul_assoc]; exact hr.1,
          K.smul_mem r haK⟩
      have hz := Ideal.mem_bot.mp (hbot ▸ ha)
      exact hr0 (by rw [smul_eq_mul, ← mul_assoc, hz, zero_mul])
  have allpre (J : Finset ι) (hJI : J ⊆ I) : IsEssential (J.inf pre) := by
    induction J using Finset.induction with
    | empty => simpa using isEssential_top (R := S) (M := S)
    | @insert j J hj ih =>
      rw [Finset.inf_insert]
      exact essential_inf (hpre j (hJI (Finset.mem_insert_self _ _)))
        (ih (Finset.subset_insert _ _ |>.trans hJI))
  refine ⟨inf_le_right, fun K hK hK0 hbot => ?_⟩
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (allpre I (fun _ hx => hx) _ hK0)
  have haV := hK ha.2
  have haZ : a ∈ singularIdeal S := by
    have hal := (TauCeti.mem_span_singleton_iff_mul_eq_self (he.isIdempotentElem_sum (s := I))).mp haV
    rw [← hal, Finset.mul_sum]
    exact Submodule.sum_mem (singularIdeal S).asIdeal fun i hi =>
      (Finset.inf_le (f := pre) hi : I.inf pre ≤ pre i) ha.1
  have hm : a ∈ ((singularIdeal S).asIdeal ⊓ Ideal.span {∑ i ∈ I, e i}) ⊓ K :=
    ⟨⟨haZ, haV⟩, ha.2⟩
  exact ha0 (Ideal.mem_bot.mp (hbot ▸ hm))

private theorem isEssential_singular_corner {e : S} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center S)
    (h : IsEssentialIn ((singularIdeal S).asIdeal ⊓ Ideal.span {e}) (Ideal.span {e})) :
    IsEssential (singularIdeal he.Corner).asIdeal := by
  let p := PIRegularSI.cproj he hc
  have hproj (x : he.Corner) : p x.val = x := PIRegularSI.cproj_corner he hc x
  have lift (z : he.Corner) (hz : z.val ∈ singularIdeal S) : z ∈ singularIdeal he.Corner := by
    refine mem_singularIdeal.mpr fun J hJ hbot => ?_
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have ha' : a.val ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((mem_singularIdeal.mp hz) (Ideal.span {a.val}) (fun h => ha' (Ideal.span_singleton_eq_bot.mp h)))
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ht.2
    have hpt : p t = p r * a := by rw [← hr, map_mul, hproj]
    have hsub : t * e = t := by rw [← hr, mul_assoc, Corner.val_mul he a]
    have hptval : (p t).val = t := by
      change e * t = t
      rw [← Semigroup.mem_center_iff.mp hc t, hsub]
    have hpz : p t * z = 0 := by rw [← hproj z, ← map_mul, mem_leftAnnihilator_singleton.mp ht.1, map_zero]
    have htJ : p t ∈ leftAnnihilator ({z} : Set he.Corner) ⊓ J :=
      ⟨mem_leftAnnihilator_singleton.mpr hpz, by rw [hpt]; exact Ideal.mul_mem_left _ _ ha⟩
    have hzero : p t = 0 := Ideal.mem_bot.mp (hbot ▸ htJ)
    exact ht0 (hptval.symm.trans (congrArg (fun x : he.Corner => x.val) hzero))
  intro J hJ hbot
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have ha' : a.val ≠ 0 := fun h => ha0 (Subtype.ext h)
  have haE : a.val ∈ Ideal.span ({e} : Set S) :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (Corner.val_mul he a)
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr haE
  obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (h.2 _ hle (fun hz => ha' (Ideal.span_singleton_eq_bot.mp hz)))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ht.2
  have hpt : p t = p r * a := by rw [← hr, map_mul, hproj]
  have hptval : (p t).val = t := by
    change e * t = t
    rw [← Semigroup.mem_center_iff.mp hc t]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp ht.1.2
  have htJ : p t ∈ (singularIdeal he.Corner).asIdeal ⊓ J :=
    ⟨lift _ (by rw [hptval]; exact ht.1.1), by rw [hpt]; exact Ideal.mul_mem_left _ _ ha⟩
  have hzero : p t = 0 := Ideal.mem_bot.mp (hbot ▸ htJ)
  exact ht0 (hptval.symm.trans (congrArg (fun x : he.Corner => x.val) hzero))

/-- Reduction of a corner along a surjective ring homomorphism. -/
def cornerMap (f : R →+* S) {e : R} (he : IsIdempotentElem e) : he.Corner →+* (he.map f).Corner where
  toFun x := ⟨f x.val, (Subsemigroup.mem_corner_iff (he.map f)).mpr
    ⟨by rw [← map_mul, Corner.mul_val he], by rw [← map_mul, Corner.val_mul he]⟩⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem cornerMap_surjective (f : R →+* S) (hf : Function.Surjective f) {e : R}
    (he : IsIdempotentElem e) : Function.Surjective (cornerMap f he) := by
  intro z
  obtain ⟨r, hr⟩ := hf z.val
  refine ⟨Corner.proj he r, Subtype.ext ?_⟩
  change f (e * r * e) = z.val
  rw [map_mul, map_mul, hr, Corner.mul_val (he.map f), Corner.val_mul (he.map f)]

theorem nil_cornerMap (f : R →+* S) (hnil : ∀ a, f a = 0 → IsNilpotent a) {e : R}
    (he : IsIdempotentElem e) {z : he.Corner} (hz : cornerMap f he z = 0) : IsNilpotent z := by
  obtain ⟨n, hn⟩ := hnil z.val (congrArg Subtype.val hz)
  have hp (k : ℕ) : (z ^ (k + 1)).val = z.val ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ z, pow_succ z.val]
      change (z ^ (k + 1)).val * z.val = _
      rw [ih]
  refine ⟨n + 1, Subtype.ext ?_⟩
  change (z ^ (n + 1)).val = (0 : R)
  rw [hp, pow_succ, hn, zero_mul]

/-- Left Goldie passes to the semiprime quotient by a nil ideal under the crossed
principal conditions. -/
theorem goldie_left_quotient (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* S) (hf : Function.Surjective f) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hS : P_11 S) : P_86.left S := by
  classical
  obtain ⟨n, e, he, hprim⟩ :=
    exists_completeOrthogonalIdempotents_isPrimitiveIdempotent (T_117 (Or.inr hacc))
  let E i := f (e i)
  have hE : CompleteOrthogonalIdempotents E := he.map f
  let bad := Finset.univ.filter fun i => ¬ Disjoint (Ideal.span {E i} : Ideal S) (singularIdeal S).asIdeal
  let F := ∑ i ∈ bad, E i
  have hF : IsIdempotentElem F := hE.toOrthogonalIdempotents.isIdempotentElem_sum
  have essential_bad (i) (hi : i ∈ bad) : IsEssentialIn
      ((singularIdeal S).asIdeal ⊓ Ideal.span {E i}) (Ideal.span {E i}) :=
    (column_dichotomy hb hacc f hf hnil hS (hprim i)).resolve_right
      fun h => (Finset.mem_filter.mp hi).2 h.2
  have disjoint_good (i) (hi : i ∉ bad) : Disjoint (Ideal.span {E i} : Ideal S) (singularIdeal S).asIdeal :=
    not_not.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have cross (i j) (hi : i ∈ bad) (hj : j ∉ bad) (r : S) :
      E i * r * E j = 0 := cross_eq_zero_of_singular_column (hE.idem i) (hE.idem j) (essential_bad i hi) (disjoint_good j hj) r
  have hFc : F ∈ Set.center S := by
    refine Semigroup.mem_center_iff.mpr fun r => ?_
    have hrow (i) (hi : i ∈ bad) : E i * r = ∑ j ∈ bad, E i * r * E j := by
      rw [← Finset.mul_sum]
      calc
        _ = E i * r * (∑ j, E j) := by rw [hE.complete, mul_one]
        _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => cross i j hi hj r).symm
    have hcol (i) (hi : i ∈ bad) : r * E i = ∑ j ∈ bad, E j * r * E i := by
      calc
        _ = (∑ j, E j) * r * E i := by rw [hE.complete, one_mul]
        _ = ∑ j, E j * r * E i := by simp only [Finset.sum_mul]
        _ = _ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          apply hS
          intro s
          calc
            _ = E j * r * (E i * s * E j) * r * E i := by noncomm_ring
            _ = 0 := by rw [cross i j hi hj s]; simp
    change r * (∑ i ∈ bad, E i) = (∑ i ∈ bad, E i) * r
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_congr rfl hcol, Finset.sum_comm]
  have hF0 : F = 0 := by
    by_contra hFne
    obtain ⟨a, ha, hfa⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f (fun a ha => hnil a ha)
      F (hf F) hF
    have hker (a : R) (ha : f a = 0) : a ∈ Ring.jacobson R :=
      CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
        (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr ha)
    let : IsDedekindFiniteMonoid R := T_151 (T_117 (Or.inr hacc))
    let : IsDedekindFiniteMonoid S := dedekindFinite_of_radical_ker f hf hker
    have hac : a ∈ Set.center R := BezoutCentralLift.mem_center_of_image hb f hker ha (hfa ▸ hFc)
    have : IsBezout R := hb
    have hBa := IsBezout.of_surjective (PIRegularSI.cproj ha hac)
      (fun z => ⟨z.val, PIRegularSI.cproj_corner ha hac z⟩)
    have hS' := SerialSemiprimeSI.P_11_corner hS (ha.map f)
    have hfne : f a ≠ 0 := fun hz => hFne (hfa ▸ hz)
    have : Nontrivial (ha.map f).Corner :=
      nontrivial_of_ne 1 0 (fun h => hfne (congrArg Subtype.val h))
    have hess' := isEssential_singular_corner (ha.map f) (hfa ▸ hFc)
      (by rw [hfa]; exact isEssentialIn_singular_sum E hE.toOrthogonalIdempotents bad essential_bad)
    exact not_isEssential_singular hBa (ACCPCorner.P_88_right_corner ha hacc) (cornerMap f ha)
      (cornerMap_surjective f hf ha) (fun _ hz => nil_cornerMap f hnil ha hz) hS' hess'
  have hnobad (i : Fin n) : i ∉ bad := by
    intro hi
    have hsum : E i * F = E i := hE.toOrthogonalIdempotents.mul_sum_of_mem hi
    rw [hF0, mul_zero] at hsum
    exact (primitive_map f hf hnil (hprim i)).ne_zero hsum.symm
  have hunif (i : Fin n) : IsUniformSubmodule (Ideal.span ({E i} : Set S)) := by
    rcases column_dichotomy hb hacc f hf hnil hS (hprim i) with h | h
    · have hi : (Ideal.span ({E i} : Set S) : Ideal S) ≠ ⊥ := fun h =>
        (primitive_map f hf hnil (hprim i)).ne_zero (Ideal.span_singleton_eq_bot.mp h)
      have hd := (disjoint_good i (hnobad i)).symm.eq_bot
      exact False.elim (h.2 _ le_rfl hi (by rw [inf_assoc, inf_idem, hd]))
    · exact h.1
  have hN : IsLeftNonsingular S := by
    intro z hz
    have hzz : z ∈ singularIdeal S := mem_singularIdeal.mpr hz
    have hzE (i : Fin n) : z * E i = 0 := by
      have hm : z * E i ∈ (Ideal.span ({E i} : Set S) : Ideal S) ⊓ (singularIdeal S).asIdeal :=
        ⟨Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), (singularIdeal S).mul_mem_right _ _ hzz⟩
      exact Ideal.mem_bot.mp ((disjoint_good i (hnobad i)).eq_bot ▸ hm)
    calc z = z * (∑ i, E i) := by rw [hE.complete, mul_one]
    _ = _ := by simp [Finset.mul_sum, hzE]
  have hu (I : Finset (Fin n)) : IsUniformSum I.card (Ideal.span ({∑ i ∈ I, E i} : Set S)) := by
    induction I using Finset.induction with
    | empty => simp [IsUniformSum]
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      exact isUniformSum_span_add (hE.idem i) (hE.toOrthogonalIdempotents.isIdempotentElem_sum)
        (hE.toOrthogonalIdempotents.mul_sum_of_notMem hi)
        (by simp [Finset.sum_mul, hE.toOrthogonalIdempotents.mul_eq, hi]) (hunif i) ih
  have hu' := hu Finset.univ
  rw [hE.complete, Ideal.span_singleton_one] at hu'
  have hdim := hasFiniteUniformDimension_of_isUniformSum hu' isEssential_top
  exact ⟨hdim, wellFoundedGT_leftAnnihilator_of_isLeftNonsingular hdim hN⟩

end DartLean.CrossedACCP

end

-- (merged from DartLean/Slop/RingTheorems/T_102125/NilTransfer.lean)

section

/-! # Transfer across a nil kernel

Robson's matrix-unit argument for Bézout orders (Proc. London Math. Soc.
(3) 17 (1967), Theorems 4.1 and 4.3, mirrored) gives full rank-one corners.
In a block with nonzero nil kernel, the first kernel layer in such a corner
is a nonzero divisible bimodule. Its right ACCP and the bounded left
generation supplied by fullness force the image corner to be a division
ring.
-/

open scoped BigOperators nonZeroDivisors

namespace DartLean.CrossedACCP

open OreLocalization

universe u

variable {R : Type u} [Ring R]

private theorem isUnit_of_divisible_layer {C F : Type*} [Ring C] [Ring F] [IsDomain F]
    [OreSet (nonZeroDivisors F)] (p : C →+* F) (hp : Function.Surjective p)
    (hacc : P_88.right C) (U : Ideal C) [U.IsTwoSided] (hU : U ≠ ⊥)
    (hkill : ∀ a, p a = 0 → ∀ x : U, a • x = 0)
    (hdiv : ∀ d : C, p d ≠ 0 → ∀ x ∈ U, ∃ y ∈ U, x = y * d)
    (hArt : ∀ A : Ideal F, ∀ [A.IsTwoSided], A ≠ ⊥ → IsArtinianRing (F ⧸ A))
    {n : ℕ}
    (hgen : let _ := BezoutHighestLayer.moduleOfSurjective (M := U) p hp hkill
      ∀ S : Submodule F U, S.FG → ∃ v : Fin n → U, Submodule.span F (Set.range v) = S)
    {d : C} (hd : p d ≠ 0) : IsUnit (p d) := by
  let : Module F U := BezoutHighestLayer.moduleOfSurjective (M := U) p hp hkill
  by_contra hnu
  have hd' (r : F) : r * p d ≠ 1 := fun h => hnu (isUnit_iff_exists_inv'.mpr ⟨r, h⟩)
  obtain ⟨g, hg, hcyc⟩ := BezoutDivisibleLayer.exists_generator p hacc U ⟨d, hd, hd'⟩ hdiv
  let x : U := ⟨g, hg⟩
  have hx : x ≠ 0 := by
    intro he
    have hg0 : g = 0 := congrArg Subtype.val he
    refine hU (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨r, hr⟩ := hcyc y hy
    simp [hr, hg0]
  obtain ⟨v, hv, hgd⟩ := hdiv d hd g hg
  obtain ⟨r, hr⟩ := hcyc v hv
  let t := 1 - r * d
  have ht : p t ≠ 0 := by
    change p (1 - r * d) ≠ 0
    rw [map_sub, map_one, map_mul, sub_ne_zero, ne_comm]
    exact hd' _
  let M := BezoutHighestLayer.rightMul p hp hkill
  have hxt : M t x = 0 := Subtype.ext (by
    change g * (1 - r * d) = 0
    rw [mul_sub, mul_one, ← mul_assoc, ← hr, ← hgd, sub_self])
  have surj (d : C) (hd : p d ≠ 0) : Function.Surjective (M d) := fun y => by
    obtain ⟨z, hz, hzt⟩ := hdiv d hd y y.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzt.symm⟩
  obtain ⟨a, ha, hax⟩ := OreModuleBound.torsion_of_surjective_end hgen (M t) (surj t ht) hxt
  let A := Module.annihilator F U
  have haA : a ∈ A := Module.mem_annihilator.mpr fun y => by
    obtain ⟨b, hb⟩ := hcyc y y.property
    have hy : M b x = y := Subtype.ext hb.symm
    rw [← hy, ← map_smul, hax, map_zero]
  have hA : A ≠ ⊥ := fun he => ha (Ideal.mem_bot.mp (he ▸ haA))
  have hl := BezoutLayerLength.isFiniteLength_of_bounded_generators
    (hArt A hA) (fun _ h => Module.mem_annihilator.mp h) hgen
  have : IsNoetherian F U := (isFiniteLength_iff_isNoetherian_isArtinian.mp hl).1
  exact hx (IsNoetherian.injective_of_surjective_endomorphism (M t) (surj t ht)
    (hxt.trans (map_zero (M t)).symm))

private theorem corner_div_pow_of_completion {S : Type*} [Ring S] [IsDedekindFiniteMonoid S]
    (hb : IsBezout R) (f : R →+* S) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    {e : R} (he : IsIdempotentElem e) {k : ℕ} (hk : k ≠ 0) {t : he.Corner}
    (ht : IsUnit (f (Corner.addOneSub he t)))
    (x : Corner.cornerIdeal he (RingHom.ker f ^ k)) :
    ∃ y : Corner.cornerIdeal he (RingHom.ker f ^ k), y.val * t = x.val := by
  let N := RingHom.ker f
  let g : R ⧸ N →+* S := Ideal.Quotient.lift N f fun _ hx => RingHom.mem_ker.mp hx
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun a ha => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr ha)
  let : IsDedekindFiniteMonoid (R ⧸ N) := ⟨fun {a b} hab => hg (by
    rw [map_mul, map_one]
    exact mul_eq_one_symm (by rw [← map_mul, hab, map_one]))⟩
  have hJN : N ≤ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent fun a ha => hnil a (RingHom.mem_ker.mp ha)
  have ht' (b : R ⧸ N) (hb : b * Ideal.Quotient.mk N (Corner.addOneSub he t) = 0) : b = 0 := by
    apply hg
    rw [map_zero]
    apply ht.mul_left_eq_zero.mp
    have h := congrArg g hb
    rw [map_mul, map_zero] at h
    exact h
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨y, hy, hyx⟩ := BezoutRadicalDivisibility.exists_mul_eq_pow hb N hJN
    (Corner.addOneSub he t) ht' k' x.property
  refine ⟨⟨Corner.proj he y, ?_⟩, ?_⟩
  · exact (N ^ (k' + 1)).mul_mem_right _ ((N ^ (k' + 1)).mul_mem_left _ hy)
  · apply Subtype.ext
    change e * y * e * t.val = x.val.val
    calc
      _ = e * (y * Corner.addOneSub he t) * e := by
        rw [mul_assoc (e * y), Corner.mul_val he t]
        conv_rhs => rw [mul_assoc e, mul_assoc y, Corner.addOneSub_mul_e he t]
        noncomm_ring
      _ = _ := by rw [hyx, Corner.mul_val he x.val, Corner.val_mul he x.val]

private theorem isUnit_single_add_complement {D : Type*} [DivisionRing D] {n : ℕ}
    (j : Fin n) (a : D) (ha : a ≠ 0) :
    IsUnit (Matrix.single j j a + (1 - Matrix.single j j 1)) := by
  classical
  let d (i : Fin n) := if i = j then a else 1
  have hd : IsUnit d := Pi.isUnit_iff.mpr fun i => by
    by_cases h : i = j <;> simp [d, h, ha, isUnit_iff_ne_zero]
  have he : Matrix.diagonal d = Matrix.single j j a + (1 - Matrix.single j j 1) := by
    ext i k
    by_cases h : i = k
    · subst k
      by_cases hj : i = j
      · subst i; simp [d]
      · simp [d, hj, Ne.symm hj]
    · have h' : ¬ (j = i ∧ j = k) := fun hij => h (hij.1.symm.trans hij.2)
      simp [d, h, h']
  rw [← he]
  exact hd.map (Matrix.diagonalRingHom (Fin n) D)

private theorem isUnit_completion_of_nonzero_corner {D : Type u} [DivisionRing D] {n : ℕ}
    (f : R →+* Matrix (Fin n) (Fin n) D) (u : (Matrix (Fin n) (Fin n) D)ˣ)
    (j : Fin n) {e : R} (he : IsIdempotentElem e)
    (hef : f e = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D)) {t : he.Corner}
    (ht : BezoutRankOneCorner.cornerMap f u j he hef t ≠ 0) :
    IsUnit (f (Corner.addOneSub he t)) := by
  let g := BezoutRankOneCorner.cornerMap f u j he hef
  have hc : BezoutRankOneCorner.conjugate f u (Corner.addOneSub he t) =
      Matrix.single j j (g t) + (1 - Matrix.single j j 1) := by
    rw [Corner.addOneSub, map_add, map_sub, map_one,
      (BezoutRankOneCorner.conjugate_eq_iff f u e _).mpr hef,
      (BezoutRankOneCorner.conjugate_eq_iff f u t.val _).mpr
        (BezoutRankOneCorner.map_corner_eq f u j he hef t)]
  rw [(BezoutRankOneCorner.conjugate_eq_iff f u _ _).mp hc]
  exact (u.isUnit.mul (isUnit_single_add_complement j (g t) ht)).mul u⁻¹.isUnit

private theorem rankOne_corner_image_eq_of_nil
    {D : Type u} [DivisionRing D] {n : ℕ} [NeZero n]
    (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* Matrix (Fin n) (Fin n) D) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hK : RingHom.ker f ≠ ⊥)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r)
    (j : Fin n) (u : (Matrix (Fin n) (Fin n) D)ˣ)
    {e : R} (he : IsIdempotentElem e)
    (hef : f e = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))
    (hMU : ∀ i k, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single i k 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D))
    (hfull : ∃ c d : Fin n → R, ∑ i, c i * e * d i = 1) :
    ∀ a : D, ∃ x : R, f x = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j a *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D) := by
  classical
  let g := BezoutRankOneCorner.cornerMap f u j he hef
  let F := g.range
  let p : he.Corner →+* F := g.rangeRestrict
  have hp : Function.Surjective p := g.rangeRestrict_surjective
  have hleft := BezoutRankOneCorner.exists_left_fraction f u j he hef hMU hfrac
  let : OreSet (nonZeroDivisors F) := T_254Aux.oreSetOfExists (fun a s => by
    have hs : ((s.val : F) : D) ≠ 0 := fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (Subtype.ext h)
    obtain ⟨b, c, hb, hbc⟩ := hleft ((a : D) * ((s.val : F) : D)⁻¹)
    refine ⟨⟨b, mem_nonZeroDivisors_of_ne_zero (fun h => hb (congrArg Subtype.val h))⟩,
      c, Subtype.ext ?_⟩
    change (b : D) * (a : D) = (c : D) * ((s.val : F) : D)
    rw [← hbc, ← mul_assoc (b : D), mul_assoc ((b : D) * (a : D)), inv_mul_cancel₀ hs, mul_one])
  let N := RingHom.ker f
  let N2 := N ^ 2
  let q := Ideal.Quotient.mk N2
  have hN2 : N2 ≤ N := by
    change N ^ (1 + 1) ≤ N
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
    exact Ideal.mul_le_right
  let fA := Ideal.Quotient.lift N2 f fun r hr => RingHom.mem_ker.mp (hN2 hr)
  have hfa (x : R) : fA (q x) = f x := rfl
  have hKA : RingHom.ker fA ≠ ⊥ := by
    intro hbot
    apply nil_ideal_ne_pow_two hb hacc N (fun _ hx => hnil _ (RingHom.mem_ker.mp hx)) hK
    refine le_antisymm (fun x hx => ?_) hN2
    have hxq : q x ∈ RingHom.ker fA := RingHom.mem_ker.mpr (RingHom.mem_ker.mp hx)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (hbot ▸ hxq))
  have hsq (a b : R ⧸ N2) (ha : fA a = 0) (hb : fA b = 0) : a * b = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a * b ∈ N ^ (1 + 1)
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha) (RingHom.mem_ker.mpr hb)
  have hKA2 : RingHom.ker fA ^ (1 + 1) = ⊥ := by
    rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]
    exact le_antisymm (Ideal.mul_le.mpr fun a ha b hb =>
      Ideal.mem_bot.mpr (hsq a b (RingHom.mem_ker.mp ha) (RingHom.mem_ker.mp hb))) bot_le
  have hnilA : IsNilpotent (RingHom.ker fA) := ⟨2, by rw [hKA2, Ideal.zero_eq_bot]⟩
  let heA := he.map q
  let qC := cornerMap q he
  have hqC : Function.Surjective qC := cornerMap_surjective q Ideal.Quotient.mk_surjective he
  have hfAe : fA (q e) = (u : Matrix (Fin n) (Fin n) D) * Matrix.single j j 1 *
      (↑u⁻¹ : Matrix (Fin n) (Fin n) D) := hef
  let gA := BezoutRankOneCorner.cornerMap fA u j heA hfAe
  have hgA (x : he.Corner) : gA (qC x) = g x := by
    change (BezoutRankOneCorner.conjugate fA u (q x.val)) j j =
      (BezoutRankOneCorner.conjugate f u x.val) j j
    rw [BezoutRankOneCorner.conjugate_apply, BezoutRankOneCorner.conjugate_apply, hfa]
  let pA : heA.Corner →+* F := gA.codRestrict F fun x => by
    obtain ⟨y, rfl⟩ := hqC x
    rw [hgA]
    exact ⟨y, rfl⟩
  have hpp (x : he.Corner) : pA (qC x) = p x := Subtype.ext (hgA x)
  have hpA : Function.Surjective pA := fun z => by
    obtain ⟨y, rfl⟩ := hp z
    exact ⟨qC y, hpp y⟩
  have hfA0 (x : heA.Corner) (hx : pA x = 0) : fA x.val = 0 := by
    rw [BezoutRankOneCorner.map_corner_eq fA u j heA hfAe,
      show gA x = 0 from congrArg Subtype.val hx, Matrix.single_zero, mul_zero, zero_mul]
  have hdivQ (d : he.Corner) (hd : pA (qC d) ≠ 0) (x : he.Corner) (hx : qC x = 0) :
      ∃ y : he.Corner, qC y = 0 ∧ y * d = x := by
    have hd' : g d ≠ 0 := fun hz => hd (by rw [hpp]; exact Subtype.ext hz)
    have hx' : x.val ∈ N2 := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx)
    obtain ⟨y, hy⟩ := corner_div_pow_of_completion hb f hnil he (by decide : (2 : ℕ) ≠ 0)
      (isUnit_completion_of_nonzero_corner f u j he hef hd')
      (⟨x, hx'⟩ : Corner.cornerIdeal he (RingHom.ker f ^ 2))
    exact ⟨y.val, Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr y.property), hy⟩
  have haccA := right_accp_of_divisible_kernel_square_zero
    (ACCPCorner.P_88_right_corner he hacc) qC hqC pA
    (fun a b ha hb => Subtype.ext (hsq _ _ (hfA0 a ha) (hfA0 b hb))) hdivQ
  obtain ⟨c, d, hfull⟩ := hfull
  have hfullA : ∑ i, q (c i) * q e * q (d i) = 1 := by
    simpa only [map_sum, map_mul, map_one] using (congrArg q hfull)
  let U := Corner.cornerIdeal heA (RingHom.ker fA ^ 1)
  have hUne : U ≠ ⊥ := BezoutHighestLayer.cornerIdeal_ne_bot heA (q ∘ c) (q ∘ d) hfullA _
    (by simpa only [Submodule.pow_one] using hKA)
  have hkill (t : heA.Corner) (ht : pA t = 0) (x : U) : t • x = 0 := by
    have htN : t ∈ Corner.cornerIdeal heA (RingHom.ker fA) := RingHom.mem_ker.mpr (hfA0 t ht)
    exact Subtype.ext (BezoutHighestLayer.corner_mul_eq_zero heA hKA2 htN x.property).1
  have : IsBezout R := hb
  have hbA := IsBezout.of_surjective q Ideal.Quotient.mk_surjective
  have hgen := BezoutHighestLayer.exists_span_layer_generators heA hbA (q ∘ c) (q ∘ d) hfullA pA hpA hkill
  have hdiv (t : heA.Corner) (ht : pA t ≠ 0) (x : heA.Corner) (hx : x ∈ U) :
      ∃ y ∈ U, x = y * t := by
    have ht' : gA t ≠ 0 := fun h => ht (Subtype.ext h)
    obtain ⟨y, hy⟩ := BezoutHighestLayer.exists_mul_eq_of_isUnit_completion heA hbA fA hnilA
      (Nat.zero_lt_succ 0) (isUnit_completion_of_nonzero_corner fA u j heA hfAe ht') ⟨x, hx⟩
    exact ⟨y, y.property, hy.symm⟩
  have hker (a : R) (ha : f a = 0) : a ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr ha)
  have hArt : ∀ A : Ideal F, ∀ [A.IsTwoSided], A ≠ ⊥ → IsArtinianRing (F ⧸ A) :=
    BezoutRegularQuotient.isArtinianRing_rank_one_quotient f u j he hef hMU hker hb hacc hfrac
  have hunit (s : F) (hs : s ≠ 0) : IsUnit s := by
    obtain ⟨t, rfl⟩ := hpA s
    exact isUnit_of_divisible_layer pA hpA haccA U hUne hkill hdiv hArt hgen hs
  intro a
  obtain ⟨s, r, hs, hsr⟩ := hleft a
  have hsu := hunit s (fun h => hs (congrArg Subtype.val h))
  obtain ⟨t, ht⟩ := hp ((↑hsu.unit⁻¹ : F) * r)
  have ht' : g t = a := by
    change ((p t : F) : D) = a
    rw [ht]
    change ((↑hsu.unit⁻¹ : F) : D) * (r : D) = a
    rw [← hsr, ← mul_assoc]
    have hmul := congrArg (fun x : F => (x : D)) hsu.val_inv_mul
    rw [show ((↑hsu.unit⁻¹ : F) : D) * (s : D) = 1 from hmul, one_mul]
  exact ⟨t.val, by rw [← ht']; exact BezoutRankOneCorner.map_corner_eq f u j he hef t⟩

theorem injective_or_surjective_of_nil_matrix_fractions
    {D : Type u} [DivisionRing D] {n : ℕ} [NeZero n]
    (hb : IsBezout R) (hacc : P_88.right R)
    (f : R →+* Matrix (Fin n) (Fin n) D) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hfrac : ∀ x, ∃ s r : R, IsUnit (f s) ∧ f s * x = f r) :
    Function.Injective f ∨ Function.Surjective f := by
  by_cases hK : RingHom.ker f = ⊥
  · exact Or.inl ((injective_iff_map_eq_zero f).mpr fun a ha => Ideal.mem_bot.mp
      (hK ▸ (RingHom.mem_ker.mpr ha : a ∈ RingHom.ker f)))
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    obtain ⟨u, e, he, hef, hMU, hfull⟩ :=
      BezoutMatrixFractions.exists_full_lift hb f hfrac hnil j
    exact Or.inr (BezoutMatrixFractions.surjective_of_conjugate_corner f u hMU j
      (rankOne_corner_image_eq_of_nil hb hacc f hnil hK hfrac j u he hef hMU hfull))

end DartLean.CrossedACCP

end


section

open scoped nonZeroDivisors

namespace DartLean.CrossedACCP

open OreLocalization

universe u

variable {R : Type u} [Ring R]

private theorem semiperfect_of_simple_quotient {S : Type u} [Ring S] [IsSemisimpleRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hnil : ∀ a, f a = 0 → IsNilpotent a) :
    P_25 R := by
  have hJ : Ring.jacobson R = RingHom.ker f :=
    jacobson_eq_ker_of_isNilpotent f hf (IsSemisimpleRing.jacobson_eq_bot S) hnil
  let φ : R ⧸ Ring.jacobson R ≃+* S :=
    (Ideal.quotEquivOfEq hJ).trans (RingHom.quotientKerEquivOfSurjective hf)
  have heq (x : R) : φ (Ideal.Quotient.mk (Ring.jacobson R) x) = f x := by simp [φ]
  have h24 : P_24 R := φ.symm.isArtinianRing
  refine ⟨h24, fun x hx => ?_⟩
  obtain ⟨e, he, hfe⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
    (fun a ha => hnil a ha) (f x) ⟨x, rfl⟩ (by rw [← heq]; exact hx.map φ)
  exact ⟨e, he, φ.injective (by simpa only [heq] using hfe)⟩

private theorem goldie_left_of_nil_quotient {S : Type u} [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hb : IsBezout R) (hacc : P_88.right R) (h11 : P_11 S) (h86 : P_86.left S) :
    P_86.left R := by
  classical
  have hker (a : R) (ha : f a = 0) : a ∈ Ring.jacobson R :=
    CenterTopRegular.le_jacobson_of_forall_isNilpotent (I := RingHom.ker f)
      (fun z hz => hnil z (RingHom.mem_ker.mp hz)) (RingHom.mem_ker.mpr ha)
  let := GoldieSemiprime.oreSet h11 h86
  let Q := OreLocalization (nonZeroDivisors S) S
  let g : S →+* Q := GoldieQuotient.ι
  have hg : Function.Injective g := GoldieQuotient.ι_injective
  obtain ⟨n, D, d, _, _, φ, e, he, hc, heq⟩ :=
    BezoutGoldieBlocks.exists_completeOrthogonalIdempotents_of_quotient f hf hnil hker hb h11 h86
  let A (i : Fin n) := (he.idem i).Corner
  let B (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let ψ : R →+* ∀ i, B i := φ.toRingHom.comp (g.comp f)
  let η : R ≃+* ∀ i, A i := he.ringEquivOfIsMulCentral fun i => Set.mem_center_iff.mp (hc i)
  by_cases hn : Nonempty (Fin n)
  · let : Nonempty (Fin n) := hn
    refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_86 A η fun i => ?_
    let π : R →+* A i := PIRegularSI.cproj (he.idem i) (hc i)
    have hπs : Function.Surjective π :=
      fun x => ⟨x.val, PIRegularSI.cproj_corner _ _ x⟩
    let p : A i →+* B i :=
      { toFun := fun x => ψ x.val i
        map_one' := by change ψ (e i) i = 1; simp [show ψ (e i) = Pi.single i 1 from heq i]
        map_zero' := by change ψ 0 i = 0; simp
        map_add' := fun x y => by change ψ (x.val + y.val) i = _; rw [map_add]; rfl
        map_mul' := fun x y => by change ψ (x.val * y.val) i = _; rw [map_mul]; rfl }
    have hpπ (x : R) : p (π x) = ψ x i := by
      change ψ (e i * x) i = _
      rw [map_mul, show ψ (e i) = Pi.single i 1 from heq i]
      change Pi.single i (1 : B i) i * ψ x i = ψ x i
      simp
    have hnilp (x : A i) (hx : p x = 0) : IsNilpotent x := by
      have hEx : e i * x.val = x.val := Corner.mul_val (he.idem i) x
      have hz : ψ x.val = 0 := by
        calc
          _ = ψ (e i * x.val) := congrArg ψ hEx.symm
          _ = _ := by
            rw [map_mul, show ψ (e i) = Pi.single i 1 from heq i]
            funext j
            change (Pi.single i (1 : B i) j) * ψ x.val j = 0
            by_cases hj : j = i
            · subst j
              rw [Pi.single_eq_same, one_mul]
              exact hx
            · simp [Pi.single_eq_of_ne hj]
      have hfx : f x.val = 0 :=
        hg (φ.injective (show φ (g (f x.val)) = φ (g 0) by rw [map_zero, map_zero]; exact hz))
      obtain ⟨k, hk⟩ := hnil x.val hfx
      have hpow (m : ℕ) : (x ^ (m + 1)).val = x.val ^ (m + 1) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ x, pow_succ x.val]
          change (x ^ (m + 1)).val * x.val = _
          rw [ih]
      refine ⟨k + 1, Subtype.ext ?_⟩
      change (x ^ (k + 1)).val = (0 : R)
      rw [hpow, pow_succ, hk, zero_mul]
    have hfrac (x : B i) : ∃ s r : A i, IsUnit (p s) ∧ p s * x = p r := by
      obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq (φ.symm (Pi.single i x))
      obtain ⟨a', rfl⟩ := hf a
      obtain ⟨s', hsf⟩ := hf (s : S)
      have hsunit : IsUnit (ψ s') := by
        change IsUnit (φ (g (f s')))
        rw [hsf]
        exact (GoldieQuotient.isUnit_ι s).map φ.toMonoidHom
      have hsmul : ψ s' * Pi.single i x = ψ a' := by
        change φ (g (f s')) * Pi.single i x = φ (g (f a'))
        rw [hsf, ← φ.apply_symm_apply (Pi.single i x), ← map_mul]
        exact congrArg φ hs
      refine ⟨π s', π a', ?_, ?_⟩
      · rw [hpπ]; exact hsunit.map (Pi.evalRingHom B i).toMonoidHom
      · rw [hpπ, hpπ]
        exact (by simpa using congrFun hsmul i)
    have hbi : IsBezout (A i) := IsBezout.of_surjective π hπs
    have hachi := ACCPCorner.P_88_right_corner (he.idem i) hacc
    rcases injective_or_surjective_of_nil_matrix_fractions hbi hachi p hnilp hfrac with hi | hs
    · have hfrac' (x : B i) : ∃ r s : A i, IsUnit (p s) ∧ p s * x = p r := by
        obtain ⟨s, r, hsu, hr⟩ := hfrac x
        exact ⟨r, s, hsu, hr⟩
      exact T_116_mirror.mpr ⟨GoldieOrder.P_89_left_of_left_fractions (ι := p) hi hfrac' inferInstance,
        GoldieOrder.finiteUniformDimension_of_left_fractions (ι := p) hi hfrac'⟩
    · have h25 := semiperfect_of_simple_quotient p hs hnilp
      exact T_10 (T_49.mp (BezoutACCP.isPrincipalIdealRing_of_semiperfect h25 hbi hachi)).1
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have : Subsingleton R := η.injective.subsingleton
    exact T_10 (show IsNoetherianRing R from inferInstance)

end DartLean.CrossedACCP

namespace DartLean

variable {R : Type u} [Ring R]

/-- A left Bézout ring with ACC on principal right ideals is left Goldie. -/
@[dart_ring_theorem]
theorem T_102125 : P_88.right R ∧ P_67.left R → P_86.left R := by
  rintro ⟨hacc, hb⟩
  let N := (primeRadical R).asIdeal
  let f := Ideal.Quotient.mk N
  have hnil (a : R) (ha : f a = 0) : IsNilpotent a :=
    isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  have hS : P_11 (R ⧸ N) := MarkovMaxPICore.P_11_quotient_primeRadical
  have h86 := CrossedACCP.goldie_left_quotient hb hacc f Ideal.Quotient.mk_surjective hnil hS
  exact CrossedACCP.goldie_left_of_nil_quotient f Ideal.Quotient.mk_surjective hnil hb hacc hS h86

theorem T_102125_mirror : P_88.left R ∧ P_67.right R → P_86.right R := by
  rintro ⟨hacc, hb⟩
  exact T_102125 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R hacc, hb⟩

end DartLean

end
