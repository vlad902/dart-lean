module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.Injectivity.InjectiveHull
public import DartLean.Slop.Injectivity.QuotientInjective
public import DartLean.Slop.Injectivity.SimpleInjectiveRules
public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.QuasiFrobenius.FrobeniusLocal
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.RingProperties.P_84.Meta
public import DartLean.Slop.RingProperties.P_91.Def
public import DartLean.Slop.RingTheorems.T_102199.LocalCases
public import DartLean.Slop.RingTheorems.T_112
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Ideal
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.NatEmbedding

@[expose] public section

/-! # Commutator ideals, principal colons, and annihilator closure -/

/-! ## The commutator ideal of a duo ring

In a duo ring every principal ideal is normal. The commutator ideal, and every power of it,
commutes with every principal ideal. This lets a coefficient in a commutator power move across a
fixed element while staying in that power.

For a local left self-injective duo ring with simple essential left socle, the annihilator of the
proper commutator ideal is an injective hull of a simple module over the commutator quotient.
Right multiplication maps that quotient onto the endomorphism ring of the hull. The quotient
injectivity argument also applies to cyclic quotients embedded into the regular module.
-/

namespace DartLean.T102199

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- The left ideal spanned by additive commutators. In a left duo ring it is two-sided. -/
def commutatorIdeal (R : Type u) [Ring R] : Ideal R :=
  Ideal.span {x | ∃ a b : R, a * b - b * a = x}

theorem sub_mul_comm_mem_commutatorIdeal (a b : R) : a * b - b * a ∈ commutatorIdeal R :=
  Ideal.subset_span ⟨a, b, rfl⟩

/-- In a local ring the commutator ideal is proper if and only if all commutators are nonunits. -/
theorem commutatorIdeal_ne_top_iff [IsLocalRing R] :
    commutatorIdeal R ≠ ⊤ ↔ ∀ a b : R, ¬ IsUnit (a * b - b * a) := by
  constructor
  · intro h a b hab
    exact h (Ideal.eq_top_of_isUnit_mem _ (sub_mul_comm_mem_commutatorIdeal a b) hab)
  · intro h
    have hl : commutatorIdeal R ≤ IsLocalRing.nonunitsIdeal R :=
      Ideal.span_le.mpr (by rintro _ ⟨a, b, rfl⟩; exact h a b)
    exact ne_top_of_le_ne_top IsLocalRing.nonunitsIdeal_ne_top hl

private theorem exists_commutatorIdeal_mul_eq (hduo : P_84.left R) {x z : R}
    (hz : z ∈ commutatorIdeal R) : ∃ t ∈ commutatorIdeal R, t * x = x * z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    obtain ⟨a', ha⟩ := DuoDistributive.exists_mul_eq_of_duo hduo x a
    obtain ⟨b', hb⟩ := DuoDistributive.exists_mul_eq_of_duo hduo x b
    refine ⟨a' * b' - b' * a', sub_mul_comm_mem_commutatorIdeal _ _, ?_⟩
    rw [sub_mul, mul_sub, mul_assoc a' b' x, hb, ← mul_assoc a' x b, ha, mul_assoc x a b,
      mul_assoc b' a' x, ha, ← mul_assoc b' x a, hb, mul_assoc x b a]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, he⟩ := hy
    obtain ⟨v, hv, hf⟩ := hz
    exact ⟨u + v, add_mem hu hv, by rw [add_mul, mul_add, he, hf]⟩
  | smul a z _ hz =>
    obtain ⟨a', ha⟩ := DuoDistributive.exists_mul_eq_of_duo hduo x a
    obtain ⟨t, ht, he⟩ := hz
    refine ⟨a' * t, Ideal.mul_mem_left _ _ ht, ?_⟩
    change (a' * t) * x = x * (a * z)
    rw [mul_assoc, he, ← mul_assoc a' x z, ha, mul_assoc]

private theorem exists_mul_commutatorIdeal_eq (hduo : P_84.right R) {x z : R}
    (hz : z ∈ commutatorIdeal R) : ∃ t ∈ commutatorIdeal R, x * t = z * x := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    obtain ⟨a', ha⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo a x
    obtain ⟨b', hb⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo b x
    refine ⟨a' * b' - b' * a', sub_mul_comm_mem_commutatorIdeal _ _, ?_⟩
    rw [mul_sub, sub_mul, mul_assoc a b x, hb, ← mul_assoc a x b', ha, mul_assoc x a' b',
      mul_assoc b a x, ha, ← mul_assoc b x a', hb, mul_assoc x b' a']
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, he⟩ := hy
    obtain ⟨v, hv, hf⟩ := hz
    exact ⟨u + v, add_mem hu hv, by rw [add_mul, mul_add, he, hf]⟩
  | smul a z _ hz =>
    obtain ⟨a', ha⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo a x
    obtain ⟨t, ht, he⟩ := hz
    refine ⟨a' * t, Ideal.mul_mem_left _ _ ht, ?_⟩
    change x * (a' * t) = (a * z) * x
    rw [← mul_assoc, ← ha, mul_assoc, he, ← mul_assoc]

/-- The commutator ideal in a duo ring commutes with every cyclic ideal. -/
theorem commute_commutatorIdeal (hl : P_84.left R) (hr : P_84.right R) (x : R) :
    Commute (Ideal.span {x}) (commutatorIdeal R) := by
  have := hl (Ideal.span {x})
  have := hl (commutatorIdeal R)
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro y hy z hz
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨t, ht, htx⟩ := exists_commutatorIdeal_mul_eq hl (x := x) hz
    rw [mul_assoc, ← htx, ← mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ ht) (Ideal.mem_span_singleton_self _)
  · apply Ideal.mul_le.mpr
    intro z hz y hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨t, ht, he⟩ := exists_mul_commutatorIdeal_eq hr (x := x) (Ideal.mul_mem_right a _ hz)
    rw [← mul_assoc, ← he]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) ht

theorem commute_commutatorIdeal_pow (hl : P_84.left R) (hr : P_84.right R) (x : R)
    (n : ℕ) : Commute (Ideal.span {x}) (commutatorIdeal R ^ n) := by
  have := hl (Ideal.span {x})
  have := hl (commutatorIdeal R)
  change Ideal.span {x} * commutatorIdeal R ^ n = commutatorIdeal R ^ n * Ideal.span {x}
  induction n with
  | zero => rw [Submodule.pow_zero, Ideal.IsTwoSided.mul_one, Ideal.one_eq_top, Ideal.top_mul]
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ, ← Ideal.mul_assoc, (commute_commutatorIdeal hl hr x).eq,
      Ideal.mul_assoc, ih, ← Ideal.mul_assoc]

/-- A coefficient moves across an element within the same power of the commutator ideal. -/
theorem exists_mul_eq_of_mem_commutatorIdeal_pow (hl : P_84.left R) (hr : P_84.right R)
    (n : ℕ) {x z : R} (hz : z ∈ commutatorIdeal R ^ n) :
    ∃ t ∈ commutatorIdeal R ^ n, x * t = z * x := by
  have := hl (commutatorIdeal R ^ n)
  have h := commute_commutatorIdeal_pow hl hr x n
  have hm := Ideal.mul_mem_mul hz (Ideal.mem_span_singleton_self x)
  rw [← h.eq] at hm
  refine Submodule.mul_induction_on hm ?_ ?_
  · intro y hy b hb
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    -- Move the coefficient from the cyclic factor across `x` using right duoness.
    obtain ⟨c, hc⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr a x
    exact ⟨c * b, Ideal.mul_mem_left _ _ hb, by rw [← mul_assoc, ← hc]⟩
  · rintro a b ⟨c, hc, hac⟩ ⟨d, hd, hbd⟩
    exact ⟨c + d, add_mem hc hd, by rw [mul_add, hac, hbd]⟩

/-- The two-sided ideal powers of the commutator ideal have the same left and right
annihilators. -/
theorem mul_pow_commutatorIdeal_eq_zero_iff (hl : P_84.left R) (hr : P_84.right R)
    (n : ℕ) (x : R) :
    (∀ a ∈ commutatorIdeal R ^ n, a * x = 0) ↔
      (∀ a ∈ commutatorIdeal R ^ n, x * a = 0) := by
  have := hl (commutatorIdeal R ^ n)
  have he := (commute_commutatorIdeal_pow hl hr x n).eq
  constructor
  · intro h a ha
    have hm := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) ha
    rw [he] at hm
    obtain ⟨b, hb, he⟩ := Ideal.mem_mul_span_singleton.mp hm
    rw [← he, h b hb]
  · intro h a ha
    obtain ⟨b, hb, he⟩ := exists_mul_eq_of_mem_commutatorIdeal_pow hl hr n ha
    rw [← he, h b hb]

/-- The double right annihilator of an ideal in a left duo ring. For a
commutator power this is also the right annihilator of its left annihilator. -/
def doubleRightAnnihilator (hl : P_84.left R) (I : Ideal R) : Ideal R :=
  let _ := hl I
  let _ := hl (rightAnnihilatorIdeal I)
  rightAnnihilatorIdeal (rightAnnihilatorIdeal I)

/-- The ideals used to form the separated commutator quotient are multiplicative:
the product of the double annihilators of two powers lies in the double
annihilator of the sum of their exponents. -/
theorem mul_doubleRightAnnihilator_commutatorIdeal_pow_le (hl : P_84.left R) (m n : ℕ) :
    doubleRightAnnihilator hl (commutatorIdeal R ^ m) *
        doubleRightAnnihilator hl (commutatorIdeal R ^ n) ≤
      doubleRightAnnihilator hl (commutatorIdeal R ^ (m + n)) := by
  let H := commutatorIdeal R
  let _ : H.IsTwoSided := hl H
  change doubleRightAnnihilator hl (H ^ m) * doubleRightAnnihilator hl (H ^ n) ≤
    doubleRightAnnihilator hl (H ^ (m + n))
  rw [Ideal.IsTwoSided.pow_add]
  let _ := hl (doubleRightAnnihilator hl (H ^ n))
  apply Ideal.mul_le.mpr
  intro x hx y hy z hz
  rw [← mul_assoc]
  apply hy
  intro b hb
  rw [← mul_assoc]
  apply hx
  intro a ha
  rw [← mul_assoc]
  exact hz _ (Ideal.mul_mem_mul ha hb)

/-- A ring quotient that embeds as a left ideal of a left duo, left self-injective ring
is left self-injective. -/
theorem quotient_injective_of_embedding (hl : P_84.left R) (hi : P_80.left R)
    {I : Ideal R} [I.IsTwoSided] (f : (R ⧸ I) →ₗ[R] R) (hf : Function.Injective f) :
    Module.Injective (R ⧸ I) (R ⧸ I) := by
  refine Module.Baer.injective fun J g => ?_
  obtain ⟨G, hG⟩ := hi.out (f.comp (J.subtype.restrictScalars R))
    (hf.comp Subtype.val_injective) (f.comp (g.restrictScalars R))
  have hG_eq (x : R) : G x = x * G 1 := by
    simpa only [smul_eq_mul, mul_one] using G.map_smul x (1 : R)
  have := hl (LinearMap.range f)
  obtain ⟨a, ha⟩ := Ideal.mul_mem_right (G 1) (LinearMap.range f) (LinearMap.mem_range_self f 1)
  refine ⟨LinearMap.toSpanSingleton (R ⧸ I) (R ⧸ I) a, fun q hq => hf ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change f ((Ideal.Quotient.mk I x) * a) = f (g ⟨Ideal.Quotient.mk I x, hq⟩)
  rw [show (Ideal.Quotient.mk I x) * a = x • a from rfl, map_smul, smul_eq_mul, ha, ← mul_assoc]
  have hxf : f (Ideal.Quotient.mk I x) = x * f 1 := by
    have hx : x • (1 : R ⧸ I) = Ideal.Quotient.mk I x := by
      change Ideal.Quotient.mk I (x * 1) = Ideal.Quotient.mk I x
      rw [mul_one]
    simpa only [hx, smul_eq_mul] using f.map_smul x (1 : R ⧸ I)
  rw [← hxf, ← hG_eq]
  exact hG ⟨Ideal.Quotient.mk I x, hq⟩

/-- A quotient with a simple essential submodule over the original ring is left self-injective
when the original ring is left duo, left self-injective and left Kasch. -/
theorem quotient_injective_of_essential_simple (hl : P_84.left R) (hi : P_80.left R)
    (hk : P_81.left R) {I : Ideal R} [I.IsTwoSided] {S : Submodule R (R ⧸ I)}
    (hs : IsSimpleModule R S) (he : IsEssential S) : Module.Injective (R ⧸ I) (R ⧸ I) := by
  obtain ⟨J, _, ⟨e⟩⟩ := hk S hs
  obtain ⟨f, hf⟩ := hi.out S.subtype S.subtype_injective (J.subtype.comp e.toLinearMap)
  refine quotient_injective_of_embedding hl hi f ((LinearMap.ker_eq_bot).mp ?_)
  by_contra hne
  have hinter : S ⊓ LinearMap.ker f ≠ ⊥ := he _ hne
  obtain ⟨x, ⟨hxS, hxf⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp hinter
  apply hx0
  have hg := hf ⟨x, hxS⟩
  change f x = (e ⟨x, hxS⟩ : R) at hg
  have hxe : e ⟨x, hxS⟩ = 0 := Subtype.ext (hg.symm.trans (LinearMap.mem_ker.mp hxf))
  exact congrArg Subtype.val (e.injective (hxe.trans (map_zero e).symm))

/-- The quotient by a principal left annihilator is left self-injective. -/
theorem quotient_leftAnnihilator_singleton_injective (hl : P_84.left R) (hi : P_80.left R)
    (x : R) [I : (leftAnnihilator ({x} : Set R)).IsTwoSided] :
    Module.Injective (R ⧸ leftAnnihilator ({x} : Set R)) (R ⧸ leftAnnihilator ({x} : Set R)) := by
  let g : R →ₗ[R] R := LinearMap.mulRight R x
  have hker : LinearMap.ker g = leftAnnihilator ({x} : Set R) := by
    ext z
    simp [g]
  exact quotient_injective_of_embedding hl hi
    (Submodule.liftQ _ g hker.ge) (by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le)

/-- Right multiplication induces a ring map to the opposite of the endomorphism ring of
an annihilator. -/
def annihilatorRightMul (hl : P_84.left R) (K : Ideal R) :
    R →+* (Module.End R ↥(leftAnnihilator (K : Set R)))ᵐᵒᵖ where
  toFun r := op
    { toFun := fun x => ⟨(x : R) * r, by
        have := hl (leftAnnihilator (K : Set R))
        exact Ideal.mul_mem_right _ _ x.property⟩
      map_add' := fun x y => Subtype.ext (add_mul (x : R) (y : R) r)
      map_smul' := fun a x => Subtype.ext (mul_assoc a (x : R) r) }
  map_one' := by
    apply unop_injective
    ext x
    exact mul_one _
  map_mul' r s := by
    apply unop_injective
    ext x
    exact (mul_assoc (x : R) r s).symm
  map_zero' := by
    apply unop_injective
    ext x
    exact mul_zero _
  map_add' r s := by
    apply unop_injective
    ext x
    exact mul_add (x : R) r s

/-- The right multiplication map factors through `R ⧸ K`. -/
def quotientAnnihilatorRightMul (hl : P_84.left R) (K : Ideal R) [K.IsTwoSided] :
    R ⧸ K →+* (Module.End R ↥(leftAnnihilator (K : Set R)))ᵐᵒᵖ :=
  Ideal.Quotient.lift K (annihilatorRightMul hl K) (by
    intro r hr
    apply unop_injective
    ext x
    exact x.property r hr)

/-- If the left regular module is injective, every endomorphism of an annihilator extends
to the regular module and hence is right multiplication. -/
theorem quotientAnnihilatorRightMul_surjective (hl : P_84.left R) (hi : P_80.left R)
    (K : Ideal R) [K.IsTwoSided] : Function.Surjective (quotientAnnihilatorRightMul hl K) := by
  intro g
  let E := leftAnnihilator (K : Set R)
  obtain ⟨G, hG⟩ := hi.out E.subtype E.subtype_injective (E.subtype.comp g.unop)
  refine ⟨Ideal.Quotient.mk K (G 1), unop_injective ?_⟩
  rw [quotientAnnihilatorRightMul, Ideal.Quotient.lift_mk]
  ext x
  change (x : R) * G 1 = g.unop x
  calc
    (x : R) * G 1 = G (x : R) := by
      simpa only [smul_eq_mul, mul_one] using (G.map_smul (x : R) (1 : R)).symm
    _ = g.unop x := hG x

/-- If the left and right annihilators of `K` agree, the left annihilator is a module over
`R ⧸ K`. -/
theorem leftAnnihilator_isTorsionBySet {K : Ideal R}
    (hK : ∀ x : R, (∀ a ∈ K, a * x = 0) ↔ (∀ a ∈ K, x * a = 0)) :
    Module.IsTorsionBySet R ↥(leftAnnihilator (K : Set R)) (K : Set R) := by
  intro x a
  exact Subtype.ext ((hK x).mpr x.property a a.property)

/-- The submodule annihilated by `K` in the injective regular module is injective over `R ⧸ K`. -/
theorem leftAnnihilator_injective_quotient (hi : P_80.left R) (K : Ideal R) [K.IsTwoSided]
    (hK : ∀ x : R, (∀ a ∈ K, a * x = 0) ↔ (∀ a ∈ K, x * a = 0)) :
    letI := (leftAnnihilator_isTorsionBySet hK).module
    Module.Injective (R ⧸ K) ↥(leftAnnihilator (K : Set R)) := by
  let E := leftAnnihilator (K : Set R)
  let htor : Module.IsTorsionBySet R ↥E (K : Set R) := leftAnnihilator_isTorsionBySet hK
  let _ := htor.module
  let _ : IsScalarTower R (R ⧸ K) E := htor.isScalarTower
  refine Module.Baer.injective fun J g => ?_
  let J' := preimageIdeal K J
  let p : J' →ₗ[R] J :=
    { toFun := fun x => ⟨Ideal.Quotient.mk K x, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk K) (x : R) (y : R))
      map_smul' := fun _ _ => Subtype.ext rfl }
  obtain ⟨G, hG⟩ := Module.Baer.of_injective hi J'
    (E.subtype.comp ((g.restrictScalars R).comp p))
  have hG_eq (x : R) : G x = x * G 1 := by
    simpa only [smul_eq_mul, mul_one] using G.map_smul x (1 : R)
  have hmem : G 1 ∈ E := (hK _).mp fun r hr => by
    rw [← hG_eq]
    have hp : p ⟨r, le_preimageIdeal J hr⟩ = 0 :=
      Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hr)
    simpa only [LinearMap.comp_apply, hp, LinearMap.restrictScalars_apply, map_zero,
      Submodule.subtype_apply, ZeroMemClass.coe_zero] using hG r (le_preimageIdeal J hr)
  refine ⟨LinearMap.toSpanSingleton (R ⧸ K) E ⟨G 1, hmem⟩, fun q hq => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  apply Subtype.ext
  change r * G 1 = (g ⟨Ideal.Quotient.mk K r, hq⟩ : R)
  rw [← hG_eq]
  exact hG r hq

/-- The endomorphisms of a quotient module are the same over the original ring and over
the quotient. -/
def quotientEndRingEquiv (K : Ideal R) [K.IsTwoSided] (M : Type u)
    [AddCommGroup M] [Module R M] [Module (R ⧸ K) M] [IsScalarTower R (R ⧸ K) M] :
    Module.End R M ≃+* Module.End (R ⧸ K) M where
  toFun := LinearMap.quotientOfRestrictScalars
  invFun := LinearMap.restrictScalars R
  left_inv f := by ext; rfl
  right_inv f := by ext; rfl
  map_add' f g := by ext; rfl
  map_mul' f g := by ext; rfl

/-- The left annihilator of the commutator ideal is a module over the commutator quotient. -/
theorem commutatorAnnihilator_isTorsionBySet (hl : P_84.left R) (hr : P_84.right R) :
    Module.IsTorsionBySet R ↥(leftAnnihilator ((commutatorIdeal R : Ideal R) : Set R))
      (commutatorIdeal R : Set R) := by
  apply leftAnnihilator_isTorsionBySet
  simpa only [Submodule.pow_one] using mul_pow_commutatorIdeal_eq_zero_iff hl hr 1

/-- In a duo left self-injective ring the commutator quotient maps onto the endomorphism ring
of its annihilator, with opposite multiplication. -/
theorem exists_surjective_commutatorQuotient_end (hl : P_84.left R) (hr : P_84.right R)
    (hi : P_80.left R) :
    let K := commutatorIdeal R
    letI : K.IsTwoSided := hl K
    let E := leftAnnihilator (K : Set R)
    letI := (commutatorAnnihilator_isTorsionBySet hl hr).module
    ∃ β : R ⧸ K →+* (Module.End (R ⧸ K) ↥E)ᵐᵒᵖ, Function.Surjective β := by
  let K := commutatorIdeal R
  let _ : K.IsTwoSided := hl K
  let E := leftAnnihilator (K : Set R)
  let htor := commutatorAnnihilator_isTorsionBySet hl hr
  let _ := htor.module
  let _ : IsScalarTower R (R ⧸ K) E := htor.isScalarTower
  let e := (quotientEndRingEquiv K E).op
  exact ⟨e.toRingHom.comp (quotientAnnihilatorRightMul hl K),
    e.surjective.comp (quotientAnnihilatorRightMul_surjective hl hi K)⟩

/-- The commutator quotient is commutative. -/
theorem isMulCommutative_commutatorQuotient [(commutatorIdeal R).IsTwoSided] :
    IsMulCommutative (R ⧸ commutatorIdeal R) := by
  constructor
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply sub_eq_zero.mp
  rw [← map_mul, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (sub_mul_comm_mem_commutatorIdeal x y)

/-- The commutator quotient surjects onto the ordinary endomorphism ring of its annihilator. -/
theorem exists_surjective_commutatorQuotient_end_unop (hl : P_84.left R) (hr : P_84.right R)
    (hi : P_80.left R) :
    let K := commutatorIdeal R
    letI : K.IsTwoSided := hl K
    let E := leftAnnihilator (K : Set R)
    letI := (commutatorAnnihilator_isTorsionBySet hl hr).module
    ∃ β : R ⧸ K →+* Module.End (R ⧸ K) ↥E, Function.Surjective β := by
  let K := commutatorIdeal R
  let _ : K.IsTwoSided := hl K
  let E := leftAnnihilator (K : Set R)
  let _ := (commutatorAnnihilator_isTorsionBySet hl hr).module
  obtain ⟨β, hβ⟩ := exists_surjective_commutatorQuotient_end hl hr hi
  let _ : IsMulCommutative (R ⧸ K) := isMulCommutative_commutatorQuotient
  let _ : CommRing (R ⧸ K) := IsMulCommutative.instCommRing
  have hop : Function.Surjective β.op := by
    intro y
    obtain ⟨x, hx⟩ := hβ y.unop
    exact ⟨op x, op_injective.eq_iff.mpr hx⟩
  exact ⟨(RingEquiv.opOp _).symm.toRingHom.comp
    (β.op.comp (RingEquiv.toOpposite (R ⧸ K)).toRingHom),
    (RingEquiv.opOp _).symm.surjective.comp (hop.comp (RingEquiv.toOpposite (R ⧸ K)).surjective)⟩

/-- An essential left socle lies in the annihilator of a commutator ideal contained in
the Jacobson radical. -/
theorem socle_isEssentialIn_leftAnnihilator {K : Ideal R} (hKJ : K ≤ Ring.jacobson R)
    (hess : IsEssential (Ring.socle R))
    (hK : ∀ x : R, (∀ a ∈ K, a * x = 0) ↔ (∀ a ∈ K, x * a = 0)) :
    IsEssentialIn (Ring.socle R) (leftAnnihilator (K : Set R)) :=
  ⟨fun x hx => (hK x).mp fun _ ha => jacobson_mul_socle_eq_zero (hKJ ha) hx,
    fun A _ hA => hess A hA⟩

/-- For a local ring the commutator ideal lies in the Jacobson radical if it is proper. -/
theorem commutatorIdeal_le_jacobson [IsLocalRing R] (h : commutatorIdeal R ≠ ⊤) :
    commutatorIdeal R ≤ Ring.jacobson R := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal]
  exact Ideal.span_le.mpr (by
    rintro _ ⟨a, b, rfl⟩
    exact commutatorIdeal_ne_top_iff.mp h a b)

/-- The annihilator of a proper commutator ideal is the injective hull of a simple module
over the commutator quotient when the original regular module has simple essential socle. -/
theorem exists_commutatorQuotient_injectiveHull [IsLocalRing R]
    (hl : P_84.left R) (hr : P_84.right R) (hi : P_80.left R)
    (hK : commutatorIdeal R ≠ ⊤) (hs : IsSimpleModule R (Ring.socle R))
    (he : IsEssential (Ring.socle R)) :
    let K := commutatorIdeal R
    letI : K.IsTwoSided := hl K
    let E := leftAnnihilator (K : Set R)
    letI := (commutatorAnnihilator_isTorsionBySet hl hr).module
    ∃ (S : Type u) (_ : AddCommGroup S) (_ : Module (R ⧸ K) S) (ι : S →ₗ[R ⧸ K] ↥E),
      IsSimpleModule (R ⧸ K) S ∧ IsInjectiveHull ι := by
  let K := commutatorIdeal R
  let _ : K.IsTwoSided := hl K
  let E := leftAnnihilator (K : Set R)
  let _ : Module (R ⧸ K) E := (commutatorAnnihilator_isTorsionBySet hl hr).module
  let _ : IsScalarTower R (R ⧸ K) E :=
    (commutatorAnnihilator_isTorsionBySet hl hr).isScalarTower
  let S := Ring.socle R
  let htor : Module.IsTorsionBySet R ↥S (K : Set R) := fun {x a} =>
    Subtype.ext (jacobson_mul_socle_eq_zero (commutatorIdeal_le_jacobson hK a.property) x.property)
  let _ : Module (R ⧸ K) S := htor.module
  let _ : IsScalarTower R (R ⧸ K) S := htor.isScalarTower
  have hK' : ∀ x : R, (∀ a ∈ K, a * x = 0) ↔ (∀ a ∈ K, x * a = 0) := by
    simpa only [K, Submodule.pow_one] using mul_pow_commutatorIdeal_eq_zero_iff hl hr 1
  have hSE : IsEssentialIn S E :=
    socle_isEssentialIn_leftAnnihilator (commutatorIdeal_le_jacobson hK) he hK'
  let j : S →ₗ[R] E := Submodule.inclusion hSE.le
  let ι : S →ₗ[R ⧸ K] E := LinearMap.quotientOfRestrictScalars j
  refine ⟨S, inferInstance, inferInstance, ι, (isSimpleModule_quotient_iff (J := K)).2 hs,
    ⟨Submodule.inclusion_injective hSE.le, leftAnnihilator_injective_quotient hi K hK', ?_⟩⟩
  have heι : IsEssential (LinearMap.range j) := by
    change IsEssential (LinearMap.range (Submodule.inclusion hSE.le))
    rw [Submodule.range_inclusion]
    exact hSE.isEssential_comap_subtype
  let e := (submoduleOrderIso (R := R) (J := K) (M := E)).symm
  have heq : e (LinearMap.range j) = LinearMap.range ι := by
    ext x
    rfl
  exact heq ▸ heι.orderIso e

end DartLean.T102199

/-! ## Mixed principal-ideal colons in duo rings

Comparing normality coefficients for two sums of generators puts every
commutator in the sum of the two opposite colons. The calculation works
directly in the ring because its error terms lie in the principal ideals
being compared.
-/

namespace DartLean.T102199

variable {R : Type*} [Ring R]

theorem commutatorIdeal_le_sup_colon (hl : P_84.left R) (hr : P_84.right R) (x y : R) :
    commutatorIdeal R ≤ (Ideal.span {y}).colon ({x} : Set R) ⊔
      (Ideal.span {x}).colon ({y} : Set R) := by
  let X : Ideal R := Ideal.span {x}
  let Y : Ideal R := Ideal.span {y}
  let D : Ideal R := X.colon ({y} : Set R)
  let _ : X.IsTwoSided := hl X
  let _ : Y.IsTwoSided := hl Y
  let _ : D.IsTwoSided := hl D
  apply Ideal.span_le.mpr
  rintro _ ⟨t, s, rfl⟩
  obtain ⟨u, hu⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr s (x + y)
  obtain ⟨v, hv⟩ := DuoDistributive.exists_mul_eq_of_duo hl (t * x + y) u
  rw [mul_add, add_mul] at hu hv
  have hxy : s * x - x * u = y * u - s * y := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (y * u)]
    exact hu
  have hty : v * (t * x) - t * x * u = y * u - v * y := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (y * u)]
    exact hv
  have hx : s * x - x * u ∈ Y := hxy.symm ▸
    Y.sub_mem (Y.mul_mem_right u (Ideal.mem_span_singleton_self y))
      (Y.mul_mem_left s (Ideal.mem_span_singleton_self y))
  have htx : v * (t * x) - t * x * u ∈ Y := hty.symm ▸
    Y.sub_mem (Y.mul_mem_right u (Ideal.mem_span_singleton_self y))
      (Y.mul_mem_left v (Ideal.mem_span_singleton_self y))
  have hy : (v - s) * y ∈ X := by
    rw [show (v - s) * y = (y * u - s * y) - (y * u - v * y) by
      rw [sub_mul]; abel, ← hxy, ← hty]
    have xX : x ∈ X := Ideal.mem_span_singleton_self x
    exact X.sub_mem (X.sub_mem (X.mul_mem_left s xX) (X.mul_mem_right u xX))
      (X.sub_mem (X.mul_mem_left v (X.mul_mem_left t xX))
        (X.mul_mem_right u (X.mul_mem_left t xX)))
  have hD : (v - s) * t ∈ D :=
    D.mul_mem_right t (Submodule.mem_colon_singleton.mpr hy)
  refine Submodule.mem_sup.mpr ⟨t * s - s * t - (v - s) * t, ?_, (v - s) * t, hD, by abel⟩
  apply Submodule.mem_colon_singleton.mpr
  change (t * s - s * t - (v - s) * t) * x ∈ Y
  rw [show (t * s - s * t - (v - s) * t) * x =
      t * (s * x - x * u) - (v * (t * x) - t * x * u) by noncomm_ring]
  exact Y.sub_mem (Y.mul_mem_left t hx) htx

end DartLean.T102199

/-! ## The finite active family obstruction

Left self-injectivity interpolates right multipliers on cyclic ideals that are independent
modulo an ideal killed by those multipliers. Left duality then obstructs an infinite family
whose coordinates all admit a nonzero product.
-/

namespace DartLean.T102199

universe u

variable {R : Type u} [Ring R]

/-- Independently prescribed products on generators can be interpolated by one multiplier.
Relations among the generators have their individual terms in the common ideal `W`, whose
elements are killed by each prescribed multiplier. -/
theorem exists_mul_eq_of_independent_mod {ι : Type u} (hinj : Module.Injective R R)
    {W : Ideal R} {B : ι → Ideal R} {b d : ι → R} (hb : ∀ i, b i ∈ B i)
    (hind : ∀ i, B i ⊓ (W ⊔ ⨆ j : {j // j ≠ i}, B j) ≤ W)
    (hd : ∀ i, ∀ x ∈ W, x * d i = 0) :
    ∃ t : R, ∀ i, b i * t = b i * d i := by
  classical
  let φ : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R b
  let ψ : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun i => b i * d i
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro f hf
    have hsum : ∑ j ∈ f.support, f j * b j ∈ W := by
      change φ f ∈ W
      rw [LinearMap.mem_ker.mp hf]
      exact W.zero_mem
    rw [LinearMap.mem_ker]
    change (∑ j ∈ f.support, f j * (b j * d j)) = 0
    refine Finset.sum_eq_zero fun i hi => ?_
    have hother : ∑ j ∈ f.support.erase i, f j * b j ∈ (⨆ j : {j // j ≠ i}, B j) := by
      refine Submodule.sum_mem _ fun j hj => ?_
      exact (le_iSup (fun j : {j // j ≠ i} => B j) ⟨j, (Finset.mem_erase.mp hj).1⟩)
        ((B j).mul_mem_left _ (hb j))
    have hterm : f i * b i ∈ W := by
      apply hind i
      refine ⟨(B i).mul_mem_left _ (hb i), ?_⟩
      rw [← Finset.sum_erase_add _ _ hi] at hsum
      have hw : (∑ j ∈ f.support.erase i, f j * b j) + f i * b i ∈
          W ⊔ (⨆ j : {j // j ≠ i}, B j) := Submodule.mem_sup_left hsum
      have hsum' := (W ⊔ ⨆ j : {j // j ≠ i}, B j).sub_mem hw (Submodule.mem_sup_right hother)
      rwa [add_sub_cancel_left] at hsum'
    rw [← mul_assoc, hd i _ hterm]
  let K := LinearMap.ker φ
  let φ' : ((ι →₀ R) ⧸ K) →ₗ[R] R := K.liftQ φ le_rfl
  let ψ' : ((ι →₀ R) ⧸ K) →ₗ[R] R := K.liftQ ψ hker
  have hφ' : Function.Injective φ' := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨T, hT⟩ := hinj.out φ' hφ' ψ'
  refine ⟨T 1, fun i => ?_⟩
  have heval := hT (K.mkQ (Finsupp.single i 1))
  simp only [φ', ψ', Submodule.liftQ_apply, Submodule.mkQ_apply, φ, ψ,
    Finsupp.linearCombination_single, one_smul] at heval
  calc b i * T 1 = T (b i) := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    _ = b i * d i := heval

variable [IsLocalRing R]

private def coordinateKernel {ι : Type*} (hsc : P_32 R) (b : ι → R) : Ideal R where
  carrier := {x | ∀ i, b i * x = 0}
  zero_mem' := fun i => mul_zero (b i)
  add_mem' := fun hx hy i => by rw [mul_add, hx i, hy i, add_zero]
  smul_mem' := fun a x hx i => by
    change b i * (a * x) = 0
    rw [← mul_assoc]
    exact hsc _ _ (hx i) a

/-- Left duality produces one multiplier detecting all the chosen coordinate vectors and
annihilating the elements with every coordinate zero. -/
private theorem exists_detecting_multiplier {ι : Type u} [Nonempty ι]
    (hd : P_91.left R) (hduo : P_84.left R) {s : R} (hs0 : s ≠ 0)
    (hs : ∀ x : R, x ≠ 0 → ∃ a : R, x * a = s) {b e : ι → R}
    (he : ∀ i, b i * e i = s) (horth : ∀ i j, i ≠ j → b i * e j = 0) :
    ∃ c : R, (∀ x : R, (∀ i, b i * x = 0) → x * c = 0) ∧ ∀ i, e i * c ≠ 0 := by
  classical
  have hsc := T_112_of_left hduo
  have hcoeff (i : ι) (a : R) : b i * (a * e i) = 0 ↔ a ∈ Ring.jacobson R := by
    constructor
    · intro hz
      refine IsLocalRing.mem_jacobson_of_not_isUnit fun hu => hs0 ?_
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have hh := hsc (b i) (a * e i) hz v
      rwa [mul_assoc, ← mul_assoc v, hv, one_mul, he] at hh
    · intro ha
      by_contra hz
      obtain ⟨v, hv⟩ := hs (b i * (a * e i)) hz
      obtain ⟨q, hq⟩ := (P_84_iff R).mp hduo (e i) v
      have hq' : b i * ((1 - a * q) * e i) = 0 := by
        rw [sub_mul, one_mul, mul_sub, he,
          show b i * (a * q * e i) = b i * (a * e i) * v by
            rw [mul_assoc a, ← hq]; noncomm_ring,
          hv, sub_self]
      obtain ⟨r, hr⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
        ((Ring.jacobson R).mul_mem_right q ha)).exists_left_inv
      have hh := hsc (b i) ((1 - a * q) * e i) hq' r
      apply hs0
      rwa [mul_assoc, ← mul_assoc r, hr, one_mul, he] at hh
  let K := coordinateKernel hsc b
  let φ : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R e
  let σ : (ι →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun _ => 1
  let D := Submodule.comap σ (Ring.jacobson R)
  have heval (j : ι) (f : ι →₀ R) : b j * φ f = b j * (f j * e j) := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, mul_add, hf, hg, Finsupp.add_apply, add_mul, mul_add]
    | single i a =>
      simp only [φ, Finsupp.linearCombination_single, smul_eq_mul]
      by_cases h : j = i
      · subst i
        rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne h, zero_mul, mul_zero, ← mul_assoc]
        exact hsc _ _ (horth _ _ h) _
  let N : Ideal R := K ⊔ Submodule.map φ D
  have heN (i : ι) : e i ∉ N := by
    intro hi
    obtain ⟨k, hk, y, hy, heq⟩ := Submodule.mem_sup.mp hi
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hy
    let g := f - Finsupp.single i 1
    have hg : φ g ∈ K := by
      have hφg : φ g = -k := by
        rw [show g = f - Finsupp.single i 1 from rfl, map_sub]
        simp only [φ, Finsupp.linearCombination_single, one_smul]
        change φ f - e i = -k
        rw [← heq]
        abel
      exact hφg.symm ▸ K.neg_mem hk
    have hgj (j : ι) : g j ∈ Ring.jacobson R := (hcoeff j _).mp
      ((heval j g).symm ▸ (show ∀ j, b j * φ g = 0 from hg) j)
    have hgJ : σ g ∈ Ring.jacobson R := by
      simp only [σ, Finsupp.linearCombination_apply, smul_eq_mul, mul_one, Finsupp.sum]
      exact Submodule.sum_mem _ fun j _ => hgj j
    have hfJ : σ f ∈ Ring.jacobson R := hf
    have h1 := (Ring.jacobson R).sub_mem hfJ hgJ
    rw [show g = f - Finsupp.single i 1 from rfl, map_sub, sub_sub_cancel] at h1
    have h1J : (1 : R) ∈ Ring.jacobson R := by
      simpa only [σ, Finsupp.linearCombination_single, one_smul] using h1
    exact (Ring.jacobson_lt_top R).ne ((Ring.jacobson R).eq_top_iff_one.mpr h1J)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨c, hc, hne⟩ : ∃ c : R, (∀ x ∈ N, x * c = 0) ∧ e i₀ * c ≠ 0 := by
    by_contra h
    push Not at h
    apply heN i₀
    rw [← SetLike.mem_coe, ← hd N]
    exact h
  refine ⟨c, fun x hx => hc x (Submodule.mem_sup_left (show x ∈ K from hx)), fun i hi => hne ?_⟩
  have hsN : e i - e i₀ ∈ N := by
    apply Submodule.mem_sup_right
    refine Submodule.mem_map.mpr ⟨Finsupp.single i 1 - Finsupp.single i₀ 1, ?_, ?_⟩
    · change σ _ ∈ Ring.jacobson R
      simp only [map_sub, σ, Finsupp.linearCombination_single, one_smul, sub_self, zero_mem]
    · simp [φ, map_sub]
  have hzero := hc _ hsN
  rwa [sub_mul, hi, zero_sub, neg_eq_zero] at hzero

/-- An independent family with nonzero products by the square of a common ideal is finite.
The element `s` is a nonzero element of the least nonzero left ideal. -/
theorem finite_of_independent_mod_of_nonzero_product {ι : Type u}
    (hduo : P_84.left R) (hduo' : P_84.right R) (hd : P_91.left R)
    (hinj : Module.Injective R R) {s : R} (hs0 : s ≠ 0)
    (hs : ∀ x : R, x ≠ 0 → ∃ a : R, a * x = s)
    {W D : Ideal R} {B : ι → Ideal R} {b : ι → R} (hb : ∀ i, b i ∈ B i)
    (hind : ∀ i, B i ⊓ (W ⊔ ⨆ j : {j // j ≠ i}, B j) ≤ W)
    (hWD : ∀ x ∈ W, ∀ d ∈ D, x * d = 0)
    (hactive : ∀ i, ∃ d ∈ D, ∃ d' ∈ D, b i * (d * d') ≠ 0) : Finite ι := by
  classical
  by_contra hι
  have : Infinite ι := not_finite_iff_infinite.mp hι
  let _ : D.IsTwoSided := hduo D
  have hsc := T_112_of_left hduo
  have hsright (x : R) (hx : x ≠ 0) : ∃ v : R, x * v = s := by
    obtain ⟨a, ha⟩ := hs x hx
    obtain ⟨v, hv⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo' a x
    exact ⟨v, hv.symm.trans ha⟩
  have hpatch (d : ι → R) (hdD : ∀ i, d i ∈ D) : ∃ z : R, ∀ i, b i * z = b i * d i :=
    exists_mul_eq_of_independent_mod hinj hb hind fun i x hx => hWD x hx (d i) (hdD i)
  have hsparse (i : ι) (d : R) (hdD : d ∈ D) :
      ∃ p : R, b i * p = b i * d ∧ ∀ j, j ≠ i → b j * p = 0 := by
    obtain ⟨p, hp⟩ := hpatch (fun j => if j = i then d else 0) (fun j => by
      split_ifs
      · exact hdD
      · exact D.zero_mem)
    exact ⟨p, by simpa using hp i, fun j hji => by simpa [hji] using hp j⟩
  choose d hdD d' hd'D hdd using hactive
  have hex (i : ι) : ∃ e : R, b i * e = s ∧ ∀ j, j ≠ i → b j * e = 0 := by
    have hdi : b i * d i ≠ 0 := fun h => hdd i (by rw [← mul_assoc, h, zero_mul])
    obtain ⟨v, hv⟩ := hsright _ hdi
    obtain ⟨e, he, hj⟩ := hsparse i (d i * v) (D.mul_mem_right v (hdD i))
    exact ⟨e, he.trans (by rwa [← mul_assoc]), hj⟩
  choose e he heorth using hex
  obtain ⟨c, hc, hce⟩ := exists_detecting_multiplier hd hduo hs0 hsright he
    (fun i j hij => heorth j i hij)
  let P : Ideal R :=
    { carrier := {x | ∃ F : Finset ι, ∀ i ∉ F, b i * x = 0}
      zero_mem' := ⟨∅, fun _ _ => mul_zero _⟩
      add_mem' := by
        rintro x y ⟨F, hF⟩ ⟨G, hG⟩
        refine ⟨F ∪ G, fun i hi => ?_⟩
        rw [mul_add, hF i (fun h => hi (Finset.mem_union_left _ h)),
          hG i (fun h => hi (Finset.mem_union_right _ h)), add_zero]
      smul_mem' := by
        rintro a x ⟨F, hF⟩
        exact ⟨F, fun i hi => mul_assoc (b i) a x ▸ hsc _ _ (hF i hi) a⟩ }
  -- A nonzero product at one coordinate can be rescaled to its detecting vector.
  have hx (i : ι) (u : R) (d₀ : R) (hd₀ : d₀ ∈ D) (hne : b i * (d₀ * u) ≠ 0) :
      ∃ p ∈ P, ∀ j, b j * (p * u - e i) = 0 := by
    obtain ⟨v, hv⟩ := hs _ hne
    obtain ⟨w, hw⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hduo' v (b i)
    obtain ⟨p, hp, hpj⟩ := hsparse i (w * d₀) (D.mul_mem_left w hd₀)
    refine ⟨p, ⟨{i}, fun j hj => hpj j (by simpa only [Finset.mem_singleton] using hj)⟩, fun j => ?_⟩
    rw [mul_sub]
    by_cases h : j = i
    · subst j
      have hpu : b i * (p * u) = s := by
        calc b i * (p * u) = b i * p * u := (mul_assoc _ _ _).symm
          _ = v * (b i * (d₀ * u)) := by rw [hp, ← mul_assoc (b i), ← hw]; noncomm_ring
          _ = s := hv
      rw [he, hpu, sub_self]
    · rw [heorth i j h, ← mul_assoc, hpj j h, zero_mul, sub_self]
  obtain ⟨z, hz⟩ := hpatch d' hd'D
  have hactive_z (i : ι) : b i * (d i * z) ≠ 0 := by
    obtain ⟨a, ha⟩ := (P_84_iff R).mp hduo (b i) (d i)
    rw [← mul_assoc, ha, mul_assoc, hz, ← mul_assoc, ← ha, mul_assoc]
    exact hdd i
  let Q : Ideal R := Submodule.map (LinearMap.mulRight R c) P
  have hzQ : z * c ∈ Q := by
    rw [← SetLike.mem_coe, ← hd Q]
    intro t ht
    obtain ⟨u, hu⟩ := (P_84_iff R).mp hduo c t
    have hkill (i : ι) (d₀ : R) (hd₀ : d₀ ∈ D) : b i * (d₀ * u) = 0 := by
      by_contra hn
      obtain ⟨p, hp, hpk⟩ := hx i u d₀ hd₀ hn
      have hpc : (p * c) * t = 0 :=
        ht (p * c) (Submodule.mem_map_of_mem hp)
      have hzero := hc _ hpk
      rw [sub_mul, mul_assoc p u, ← hu, ← mul_assoc, hpc, zero_sub, neg_eq_zero] at hzero
      exact hce i hzero
    have hzuc : (z * u) * c = 0 := hc _ fun i => by
      rw [← mul_assoc, hz, mul_assoc]
      exact hkill i (d' i) (hd'D i)
    rwa [mul_assoc, hu, ← mul_assoc]
  obtain ⟨p, hp, hpz⟩ := Submodule.mem_map.mp hzQ
  change p * c = z * c at hpz
  obtain ⟨F, hF⟩ : ∃ F : Finset ι, ∀ i ∉ F, b i * p = 0 := hp
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset F
  have hact : b i * (d i * (z - p)) ≠ 0 := by
    have hzero : b i * (d i * p) = 0 := by
      rw [← mul_assoc]
      exact hsc _ _ (hF i hi) _
    rw [mul_sub, mul_sub, hzero, sub_zero]
    exact hactive_z i
  obtain ⟨q, -, hq⟩ := hx i (z - p) (d i) (hdD i) hact
  have hzero := hc _ hq
  rw [sub_mul, mul_assoc q, sub_mul, hpz, sub_self, mul_zero, zero_sub, neg_eq_zero] at hzero
  exact hce i hzero

omit [IsLocalRing R] in
/-- Pairwise covers of an ideal idempotent modulo `U` refine to a cover inside the ideal
for every finite list of the complementary terms. -/
private theorem refine_ideal_cover {ι : Type u} (hduo : P_84.left R) {U D : Ideal R}
    (hUD : U ≤ D) (hD : D ≤ D * D ⊔ U) {F : ι → Ideal R} (hUF : ∀ i, U ≤ F i)
    (hcover : ∀ i j, i ≠ j → D ≤ F i ⊔ F j) (i : ι) (G : Finset {j // j ≠ i}) :
    D ≤ (D ⊓ F i) ⊔ (D ⊓ ⨅ j ∈ G, F j) := by
  classical
  have hD' : D ≤ F i ⊔ ⨅ j ∈ G, F j := by
    induction G using Finset.induction_on with
    | empty => simp
    | insert j G hj ih =>
      rw [Finset.iInf_insert]
      refine hD.trans (sup_le ?_ ((hUF i).trans le_sup_left))
      refine (Ideal.mul_mono (hcover i j j.property.symm) ih).trans ?_
      let _ : (F i).IsTwoSided := hduo _
      let _ : (F j).IsTwoSided := hduo _
      rw [Ideal.sup_mul, Ideal.mul_sup (I := F j)]
      exact sup_le (Ideal.mul_le_left.trans le_sup_left) (sup_le
        (Ideal.mul_le_right.trans le_sup_left) (Ideal.mul_le_inf.trans le_sup_right))
  refine hD.trans (sup_le ?_ ((le_inf hUD (hUF i)).trans le_sup_left))
  let _ : D.IsTwoSided := hduo _
  refine (Ideal.mul_mono le_rfl hD').trans ?_
  rw [Ideal.mul_sup]
  exact sup_le (Ideal.mul_le_inf.trans le_sup_left) (Ideal.mul_le_inf.trans le_sup_right)

/-- A family whose distinct pairs cover an ideal idempotent modulo `U` is finite if every
member contains `U` and misses the ideal. The annihilator equalities orient the two products
required by the finite active family theorem. -/
theorem finite_of_pairwise_ideal_cover {ι : Type u} (hduo : P_84.left R) (hduo' : P_84.right R)
    (hd : P_91.left R) (hinj : Module.Injective R R) {s : R} (hs0 : s ≠ 0)
    (hs : ∀ x : R, x ≠ 0 → ∃ a : R, a * x = s) {U D : Ideal R} (hUD : U ≤ D)
    (hD : D ≤ D * D ⊔ U)
    (hAnnD : ∀ x : R, (∀ y ∈ D, y * x = 0) ↔ (∀ y ∈ D, x * y = 0))
    (hAnnU : ∀ x : R, (∀ y ∈ U, y * x = 0) ↔ (∀ y ∈ U, x * y = 0))
    {F : ι → Ideal R} (hUF : ∀ i, U ≤ F i) (havoid : ∀ i, ¬ D ≤ F i)
    (hcover : ∀ i j, i ≠ j → D ≤ F i ⊔ F j) : Finite ι := by
  classical
  let _ : D.IsTwoSided := hduo _
  let _ (i : ι) : (F i).IsTwoSided := hduo _
  let W := rightAnnihilatorIdeal D
  let B (i : ι) := rightAnnihilatorIdeal (F i)
  have hB (i : ι) : ¬ B i ≤ W := by
    intro h
    apply havoid i
    intro d hdD
    rw [← SetLike.mem_coe, ← hd (F i)]
    exact fun y hy => (show ∀ x ∈ D, x * y = 0 from h hy) d hdD
  choose b hb hbW using fun i => not_le_iff_exists_mem_notMem.mp (hB i)
  refine finite_of_independent_mod_of_nonzero_product hduo hduo' hd hinj hs0 hs
    (W := W) (D := D) hb ?_ (fun x hx d hdD => (hAnnD x).mp hx d hdD) ?_
  · rintro i x ⟨hxB, hxW⟩
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hxW
    obtain ⟨G, hG⟩ := Submodule.mem_iSup_iff_exists_finset.mp hy
    let A : Ideal R := D ⊓ ⨅ j ∈ G, F j
    let _ : A.IsTwoSided := hduo _
    have hyA : y ∈ rightAnnihilatorIdeal A := by
      have hle : (⨆ j ∈ G, B j) ≤ rightAnnihilatorIdeal A := iSup₂_le fun j hj q hq a ha => by
        have ha' : a ∈ ⨅ k : {k // k ≠ i}, ⨅ _ : k ∈ G, F k := ha.2
        exact (show ∀ a ∈ F j, a * q = 0 from hq) a
          ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp ha' j) hj)
      exact hle hG
    intro a ha
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp
      (refine_ideal_cover hduo hUD hD hUF hcover i G ha)
    have h₁ := (show ∀ x ∈ F i, x * (w + y) = 0 from hxB) a₁ ha₁.2
    have h₂ := (show ∀ x ∈ D, x * w = 0 from hw) a₂ ha₂.1
    have h₃ := (mem_rightAnnihilatorIdeal.mp hyA) a₂ ha₂
    rw [add_mul, h₁, mul_add, h₂, h₃, add_zero, add_zero]
  · intro i
    by_contra h
    push Not at h
    have hbDD : ∀ x ∈ D * D, b i * x = 0 := by
      let K := coordinateKernel (T_112_of_left hduo) (fun _ : Unit => b i)
      have hclosed : D * D ≤ K := Ideal.mul_le.mpr fun x hx y hy => by
        change ∀ _ : Unit, b i * (x * y) = 0
        exact fun _ => h x hx y hy
      exact fun x hx => (show ∀ _ : Unit, b i * x = 0 from hclosed hx) ()
    have hbU := (hAnnU (b i)).mp fun x hx => (show ∀ x ∈ F i, x * b i = 0 from hb i) x (hUF i hx)
    apply hbW i
    refine (hAnnD (b i)).mpr fun x hx => ?_
    obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp (hD hx)
    rw [mul_add, hbDD y hy, hbU u hu, add_zero]

/-- Maximal order ideals of the lattice that contain `lo` and omit `target`. -/
def AvoidingIdealFamily {L : Type*} [SemilatticeSup L] (lo target : L) :=
  { I : Order.Ideal L // lo ∈ I ∧ Maximal (fun I : Order.Ideal L => target ∉ I) I }

/-- A principal order ideal avoiding the target extends to a maximal one still avoiding it. -/
theorem exists_maximal_avoiding {L : Type*} [SemilatticeSup L] {x target : L}
    (hx : ¬ target ≤ x) :
    ∃ I : Order.Ideal L, x ∈ I ∧ Maximal (fun I : Order.Ideal L => target ∉ I) I := by
  let S : Set (Order.Ideal L) := {I | target ∉ I}
  have hupper (C : Set (Order.Ideal L)) (hCS : C ⊆ S) (hc : IsChain (· ≤ ·) C)
      (j : Order.Ideal L) (hj : j ∈ C) : ∃ J ∈ S, ∀ I ∈ C, I ≤ J := by
    have hc' : Set.Nonempty (SetLike.coe '' C : Set (Set L)) := ⟨j, ⟨j, hj, rfl⟩⟩
    have hIdeal := Order.isIdeal_sUnion_of_isChain (C := SetLike.coe '' C)
      (by simp [Order.Ideal.isIdeal]) (hc.image_of_map_rel _ _ _ (by simp)) hc'
    refine ⟨hIdeal.toIdeal, ?_, ?_⟩
    · intro hm
      obtain ⟨_, ⟨i, hi, rfl⟩, hti⟩ := Set.mem_sUnion.1 (Order.Ideal.mem_toIdeal hIdeal |>.1 hm)
      exact hCS hi hti
    · intro I hI a ha
      exact (Order.Ideal.mem_toIdeal hIdeal).2 (Set.mem_sUnion.2 ⟨I, ⟨I, hI, rfl⟩, ha⟩)
  obtain ⟨I, hle, hmax⟩ := zorn_le_nonempty₀ S hupper (Order.Ideal.principal x) (by exact hx)
  exact ⟨I, hle Order.Ideal.mem_principal_self, hmax⟩

private theorem exists_pairwise_cover_of_infinite {L : Type*} [SemilatticeSup L] [OrderBot L]
    (lo target : L) [Infinite (AvoidingIdealFamily lo target)] :
    ∃ F : ℕ → L, (∀ i, lo ≤ F i) ∧ (∀ i, ¬ target ≤ F i) ∧
      ∀ i j, i ≠ j → target ≤ F i ⊔ F j := by
  let X := AvoidingIdealFamily lo target
  let O (a : L) : Set X := {I | a ∈ I.val}
  let _ : TopologicalSpace X := TopologicalSpace.generateFrom (Set.range O)
  have hopen (a : L) : IsOpen (O a) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩
  have hbasis : TopologicalSpace.IsTopologicalBasis (Set.range O) := by
    refine ⟨?_, ?_, rfl⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ I hI
      refine ⟨O (a ⊔ b), ⟨_, rfl⟩, I.val.sup_mem hI.1 hI.2, fun J hJ => ?_⟩
      exact Order.Ideal.sup_mem_iff.mp hJ
    · refine Set.eq_univ_of_forall fun I => ?_
      exact Set.mem_sUnion.mpr ⟨O ⊥, ⟨⊥, rfl⟩, I.val.bot_mem⟩
  have hsep {a b : L} (h : target ≤ a ⊔ b) : Disjoint (O a) (O b) := by
    refine Set.disjoint_left.mpr fun I ha hb => I.property.2.1 ?_
    exact I.val.lower h (I.val.sup_mem ha hb)
  let _ : T2Space X := ⟨by
    intro I J hij
    have hn : ¬ I.val ≤ J.val := fun h =>
      hij (Subtype.ext (le_antisymm h (I.property.2.2 J.property.2.1 h)))
    obtain ⟨a, haI, haJ⟩ : ∃ a : L, a ∈ I.val ∧ a ∉ J.val :=
      not_le_iff_exists_mem_notMem.mp hn
    have hcover : target ∈ J.val ⊔ Order.Ideal.principal a := by
      by_contra ht
      exact not_le_of_gt (Order.Ideal.lt_sup_principal_of_notMem haJ)
        (J.property.2.2 ht le_sup_left)
    obtain ⟨b, hbJ, a', ha', hba'⟩ := Order.Ideal.mem_sup.mp hcover
    have hab : target ≤ a ⊔ b := hba'.trans (sup_le_sup le_rfl (Order.Ideal.mem_principal.mp ha'))
      |>.trans (le_of_eq (sup_comm b a))
    exact ⟨O a, O b, hopen _, hopen _, haI, hbJ, hsep hab⟩⟩
  obtain ⟨V, hInf, hOpen, hDisj⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  have hsub (i : ℕ) : ∃ a : L, lo ≤ a ∧ ¬ target ≤ a ∧ O a ⊆ V i := by
    obtain ⟨I, hI⟩ := (hInf i).nonempty
    obtain ⟨_, ⟨a, rfl⟩, ha, hva⟩ := hbasis.exists_subset_of_mem_open hI (hOpen i)
    refine ⟨lo ⊔ a, le_sup_left, fun h => I.property.2.1 ?_, fun J hj => hva ?_⟩
    · exact I.val.lower h (I.val.sup_mem I.property.1 ha)
    · exact J.val.lower le_sup_right hj
  choose F hlo hav hFV using hsub
  refine ⟨F, hlo, hav, fun i j hij => ?_⟩
  by_contra h
  obtain ⟨I, hi, hI⟩ := exists_maximal_avoiding h
  let K : X := ⟨I, I.lower ((hlo i).trans le_sup_left) hi, hI⟩
  have hiK : K ∈ O (F i) := I.lower le_sup_left hi
  have hjK : K ∈ O (F j) := I.lower le_sup_right hi
  exact Set.disjoint_left.mp (hDisj hij) (hFV i hiK) (hFV j hjK)

/-- The maximal families avoiding the idempotent residual form a finite type. -/
theorem finite_avoidingIdealFamily (hduo : P_84.left R) (hduo' : P_84.right R) (hd : P_91.left R)
    (hinj : Module.Injective R R) {s : R} (hs0 : s ≠ 0)
    (hs : ∀ x : R, x ≠ 0 → ∃ a : R, a * x = s) {U D : Ideal R} (hUD : U ≤ D)
    (hD : D ≤ D * D ⊔ U)
    (hAnnD : ∀ x : R, (∀ y ∈ D, y * x = 0) ↔ (∀ y ∈ D, x * y = 0))
    (hAnnU : ∀ x : R, (∀ y ∈ U, y * x = 0) ↔ (∀ y ∈ U, x * y = 0)) :
    Finite (AvoidingIdealFamily U D) := by
  by_contra h
  have : Infinite (AvoidingIdealFamily U D) := not_finite_iff_infinite.mp h
  obtain ⟨F, hUF, havoid, hcover⟩ := exists_pairwise_cover_of_infinite U D
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (ULift.{u} ℕ)))
    (finite_of_pairwise_ideal_cover hduo hduo' hd hinj hs0 hs hUD hD hAnnD hAnnU
      (F := fun n : ULift.{u} ℕ => F n.down) (fun n => hUF n.down) (fun n => havoid n.down)
      (fun i j hij => hcover i.down j.down (fun h => hij (ULift.ext h))))

end DartLean.T102199

/-! ## Closed ideals and their cosets

In the left-handed proof, the closed ideals are the right annihilators.
Left self-injectivity supplies finite sums of closed ideals and compactness
for their cosets.
-/

namespace DartLean.T102199

universe u v

variable {R : Type u} [Ring R]

/-- A left ideal is closed when its underlying set is a right annihilator. -/
def IsClosedIdeal (I : Ideal R) : Prop :=
  ∃ S : Set R, ∀ x : R, x ∈ I ↔ ∀ s ∈ S, s * x = 0

theorem isClosedIdeal_iff (I : Ideal R) :
    IsClosedIdeal I ↔ ∀ x : R, (∀ a ∈ leftAnnihilator (I : Set R), a * x = 0) → x ∈ I := by
  constructor
  · rintro ⟨S, hS⟩ x hx
    exact (hS x).mpr fun a ha => hx a fun y hy => (hS y).mp hy a ha
  · intro h
    exact ⟨leftAnnihilator (I : Set R), fun x =>
      ⟨fun hx _ ha => ha _ hx, h x⟩⟩

theorem isClosedIdeal_rightAnnihilatorIdeal (I : Ideal R) [I.IsTwoSided] :
    IsClosedIdeal (rightAnnihilatorIdeal I) := ⟨I, fun _ => Iff.rfl⟩

theorem isClosedIdeal_doubleRightAnnihilator (hl : P_84.left R) (I : Ideal R) :
    IsClosedIdeal (doubleRightAnnihilator hl I) := by
  let _ := hl I
  let _ := hl (rightAnnihilatorIdeal I)
  exact isClosedIdeal_rightAnnihilatorIdeal _

theorem IsClosedIdeal.iInf {ι : Sort v} {I : ι → Ideal R}
    (hI : ∀ i, IsClosedIdeal (I i)) : IsClosedIdeal (⨅ i, I i) := by
  classical
  choose S hS using hI
  refine ⟨⋃ i, S i, fun x => ?_⟩
  simp only [Submodule.mem_iInf, hS, Set.mem_iUnion]
  exact ⟨fun h s ⟨i, hi⟩ => h i s hi, fun h i s hs => h s ⟨i, hs⟩⟩

theorem IsClosedIdeal.sup (hinj : P_80.left R) {I J : Ideal R}
    (hI : IsClosedIdeal I) (hJ : IsClosedIdeal J) : IsClosedIdeal (I ⊔ J) := by
  rw [isClosedIdeal_iff] at hI hJ ⊢
  intro x hx
  obtain ⟨y, z, rfl, hy, hz⟩ := exists_add_of_inf_rightAnn hinj
    (leftAnnihilator (I : Set R)) (leftAnnihilator (J : Set R))
    (x := x) (fun a ha => hx a fun b hb => by
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hb
      rw [mul_add, ha.1 _ hi, ha.2 _ hj, zero_add])
  exact Submodule.add_mem_sup (hI y hy) (hJ z hz)

theorem isClosedIdeal_span_finset (hl : P_84.left R) (hr : P_84.right R)
    (hinj : P_80.left R) (s : Finset R) : IsClosedIdeal (Ideal.span (s : Set R)) := by
  classical
  rw [isClosedIdeal_iff]
  intro x hx
  let a (i : Fin s.card) := (s.equivFin.symm i : R)
  have ha (i : Fin s.card) : a i ∈ s := (s.equivFin.symm i).property
  obtain ⟨c, rfl⟩ := exists_sum_of_leftAnn_le hinj (a := a) (b := x) fun z hz => by
    apply hx
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => simpa [a] using hz (s.equivFin ⟨y, hy⟩)
    | zero => simp
    | add y w _ _ hy hw => rw [mul_add, hy, hw, zero_add]
    | smul b y _ hy =>
      obtain ⟨d, hd⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr b y
      change z * (b * y) = 0
      rw [hd, ← mul_assoc, hy, zero_mul]
  let _ := hl (Ideal.span (s : Set R))
  exact Submodule.sum_mem _ fun i _ =>
    Ideal.mul_mem_right _ _ (Ideal.subset_span (ha i))

theorem exists_mem_cosets_of_isClosedIdeal {ι : Type u} (hinj : P_80.left R)
    (I : ι → Ideal R) (c : ι → R) (hI : ∀ i, IsClosedIdeal (I i))
    (hfin : ∀ s : Finset ι, ∃ d : R, ∀ i ∈ s, d - c i ∈ I i) :
    ∃ d : R, ∀ i, d - c i ∈ I i := by
  choose S hS using hI
  obtain ⟨d, hd⟩ := exists_mul_sub_eq_zero_of_finitely_solvable hinj S c
    (fun s => by
      obtain ⟨d, hd⟩ := hfin s
      exact ⟨d, fun i hi => (hS i _).mp (hd i hi)⟩)
  exact ⟨d, fun i => (hS i _).mpr (hd i)⟩

/-- Inverse images of closed ideals under left multiplication are closed. -/
theorem IsClosedIdeal.of_mul_mem {I J : Ideal R} (hI : IsClosedIdeal I) (a : R)
    (hJ : ∀ x : R, x ∈ J ↔ a * x ∈ I) : IsClosedIdeal J := by
  obtain ⟨S, hS⟩ := hI
  refine ⟨(fun s => s * a) '' S, fun x => ?_⟩
  rw [hJ, hS]
  constructor
  · intro h t ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [mul_assoc, h s hs]
  · intro h s hs
    rw [← mul_assoc]
    exact h (s * a) ⟨s, hs, rfl⟩

/-- Left multiplication takes a closed ideal to a closed ideal. -/
theorem IsClosedIdeal.span_singleton_mul (hr : P_84.right R) (hinj : P_80.left R) {I : Ideal R}
    (hI : IsClosedIdeal I) (y : R) : IsClosedIdeal (Ideal.span {y} * I) := by
  let L := leftAnnihilator (I : Set R)
  let f : R →ₗ[R] R ⧸ L := (L.mkQ).comp (LinearMap.toSpanSingleton R R y)
  have hmul {x : R} : x ∈ Ideal.span {y} * I ↔ ∃ z ∈ I, y * z = x := by
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        obtain ⟨t, ht⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr r y
        exact ⟨t * b, I.mul_mem_left t hb, by rw [← mul_assoc, ← ht]⟩
      · intro a b ha hb
        obtain ⟨c, hc, rfl⟩ := ha
        obtain ⟨d, hd, rfl⟩ := hb
        exact ⟨c + d, add_mem hc hd, mul_add _ _ _⟩
    · rintro ⟨z, hz, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz
  refine ⟨{a | a * y ∈ L}, fun x => ⟨?_, ?_⟩⟩
  · intro hx a ha
    obtain ⟨b, hb, rfl⟩ := hmul.mp hx
    rw [← mul_assoc]
    exact (show a * y ∈ L from ha) _ hb
  · intro hx
    let g : R →ₗ[R] R := LinearMap.toSpanSingleton R R x
    have hker : LinearMap.ker f ≤ LinearMap.ker g := by
      intro a ha
      change L.mkQ (a * y) = 0 at ha
      exact hx a ((Submodule.Quotient.mk_eq_zero L).mp ha)
    let grest : f.range →ₗ[R] R :=
      ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨e, he⟩ := (show Module.Injective R R from hinj).out f.range.subtype
      f.range.subtype_injective grest
    have h (a : R) : e (L.mkQ (a * y)) = a * x := by
      have he' := he ⟨f a, LinearMap.mem_range_self f a⟩
      change e (L.mkQ (a * y)) =
        (LinearMap.ker f).liftQ g hker (f.quotKerEquivRange.symm ⟨f a, _⟩) at he'
      rw [LinearMap.quotKerEquivRange_symm_apply_image] at he'
      exact he'
    have heq (a : R) : e (L.mkQ a) = a * e (L.mkQ 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    refine hmul.mpr ⟨e (L.mkQ 1), ?_, ?_⟩
    · apply (isClosedIdeal_iff I).mp hI
      intro a ha
      rw [← heq, show L.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero L).mpr ha, map_zero]
    · have h₁ := h 1
      rwa [one_mul, one_mul, heq y] at h₁

theorem IsClosedIdeal.rightAnnihilator_inf (hl : P_84.left R) (hinj : P_80.left R)
    (A B : Ideal R) :
    @rightAnnihilatorIdeal R _ (A ⊓ B) (hl (A ⊓ B)) =
      @rightAnnihilatorIdeal R _ A (hl A) ⊔ @rightAnnihilatorIdeal R _ B (hl B) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, z, rfl, hy, hz⟩ := exists_add_of_inf_rightAnn hinj A B hx
    exact Submodule.add_mem_sup hy hz
  · intro hx w hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add, hy w hw.1, hz w hw.2, zero_add]

/-- In a linearly compact module, finitely solvable linear equations have a
joint solution, since the nonempty fibres are cosets of kernels. -/
theorem exists_equations_of_linearlyCompact {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsLinearlyCompact R M) {ι : Type*} (f : ι → M →ₗ[R] N) (c : ι → N)
    (hfin : ∀ s : Finset ι, ∃ d : M, ∀ i ∈ s, f i d = c i) :
    ∃ d : M, ∀ i, f i d = c i := by
  classical
  choose d hd using fun i => hfin {i}
  have hd' (i : ι) := hd i i (Finset.mem_singleton_self i)
  have hmem (i : ι) (x : M) : x - d i ∈ LinearMap.ker (f i) ↔ f i x = c i := by
    rw [LinearMap.mem_ker, map_sub, hd', sub_eq_zero]
  obtain ⟨x, hx⟩ := hM.system (fun i => LinearMap.ker (f i)) d fun s => by
    obtain ⟨x, hx⟩ := hfin s
    exact ⟨x, fun i hi => (hmem i x).mpr (hx i hi)⟩
  exact ⟨x, fun i => (hmem i x).mp (hx i)⟩

/-- If the left ideal (W) is linearly compact, every ideal containing its
right annihilator is closed. A fixed socle generator detects each point outside
the ideal after solving finitely compatible equations in (W). -/
theorem isClosedIdeal_of_rightAnnihilatorIdeal_le
    (hl : P_84.left R) (hr : P_84.right R) (hinj : P_80.left R)
    {s : R} (hs0 : s ≠ 0) (hs : ∀ t : R, t ≠ 0 → ∃ a : R, a * t = s)
    (W I : Ideal R) (hW : IsLinearlyCompact R W)
    (hWI : @rightAnnihilatorIdeal R _ W (hl W) ≤ I) : IsClosedIdeal I := by
  classical
  let _ := hl W
  rw [isClosedIdeal_iff]
  intro b hb
  by_contra hbI
  let ι := Option I
  let f (i : ι) : W →ₗ[R] R :=
    (LinearMap.mulRight R (i.elim b Subtype.val)).comp W.subtype
  let c (i : ι) := i.elim s (fun _ => 0)
  have hfin (t : Finset ι) : ∃ w : W, ∀ i ∈ t, f i w = c i := by
    let F := (t.filterMap id (by rintro a a' x ha ha'; simpa using ha.trans ha'.symm)).image
      Subtype.val
    let L := leftAnnihilator (F : Set R)
    have hF : Ideal.span (F : Set R) ≤ I := Ideal.span_le.mpr (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact i.property)
    have hL : L = leftAnnihilator (Ideal.span (F : Set R) : Set R) := by
      apply le_antisymm ?_ (leftAnnihilator_antitone Ideal.subset_span)
      intro a ha x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact ha x hx
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, hx, hy, zero_add]
      | smul t x _ hx =>
        obtain ⟨z, hz⟩ := SimpleInjectiveRules.exists_mul_eq_of_P_84_right hr t x
        change a * (t * x) = 0
        rw [hz, ← mul_assoc, hx, zero_mul]
    have hn : ∃ w ∈ W ⊓ L, w * b ≠ 0 := by
      by_contra! h
      obtain ⟨w, z, rfl, hw, hz⟩ := exists_add_of_inf_rightAnn hinj W L h
      refine hbI (I.add_mem (hWI hw) (hF ?_))
      exact (isClosedIdeal_iff _).mp (isClosedIdeal_span_finset hl hr hinj F) z
        (by rwa [← hL])
    obtain ⟨w, hw, hwb⟩ := hn
    obtain ⟨a, ha⟩ := hs (w * b) hwb
    refine ⟨⟨a * w, W.mul_mem_left a hw.1⟩, ?_⟩
    intro i hi
    cases i with
    | none =>
      change (a * w) * b = s
      rwa [mul_assoc]
    | some i =>
      change (a * w) * (i : R) = 0
      rw [mul_assoc, (show w ∈ L from hw.2) i (Finset.mem_image.mpr
        ⟨i, (Finset.mem_filterMap _).mpr ⟨some i, hi, rfl⟩, rfl⟩), mul_zero]
  obtain ⟨w, hw⟩ := exists_equations_of_linearlyCompact hW f c hfin
  have hwI : (w : R) ∈ leftAnnihilator (I : Set R) := fun x hx => hw (some ⟨x, hx⟩)
  exact hs0 ((hw none).symm.trans (hb w hwI))

theorem isLinearlyCompact_quotient_module_of_closed_above
    (hinj : P_80.left R) (K : Ideal R) [K.IsTwoSided]
    (hclosed : ∀ I : Ideal R, K ≤ I → IsClosedIdeal I) :
    IsLinearlyCompact R (R ⧸ K) := by
  classical
  intro ι I c hfin
  choose d hd using fun i => Ideal.Quotient.mk_surjective (b := c i)
  let J (i : ι) : Ideal R := Submodule.comap K.mkQ (I i)
  have hJ (i : ι) : K ≤ J i := fun x hx => by
    change Ideal.Quotient.mk K x ∈ I i
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]
    exact zero_mem _
  obtain ⟨x, hx⟩ := exists_mem_cosets_of_isClosedIdeal hinj J d
    (fun i => hclosed _ (hJ i)) fun s => by
      obtain ⟨y, hy⟩ := hfin s
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (b := y)
      exact ⟨x, fun i hi => (show Ideal.Quotient.mk K (x - d i) ∈ I i by
        rw [map_sub, hd]
        exact hy i hi)⟩
  exact ⟨Ideal.Quotient.mk K x, fun i => by
    have h : Ideal.Quotient.mk K (x - d i) ∈ I i := hx i
    rwa [map_sub, hd] at h⟩

end DartLean.T102199
