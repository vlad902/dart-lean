module

public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.Divisibility.CompactChainOreBasic
public import DartLean.Slop.Divisibility.CompactChainOreFinish
public import DartLean.Slop.Divisibility.CompactChainOreZeroLayer
public import DartLean.Slop.Completion.CompactMinimumObstruction
public import DartLean.Slop.Completion.AnnihilatorAvoidance
public import DartLean.Slop.Valuation.NormalGoldmanValuation
public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.RingTheorems.T_100078
public import DartLean.Slop.RingTheorems.T_70
public import DartLean.Slop.RingTheorems.T_101287

@[expose] public section

/-! # The right Ore condition for right linearly compact left chain rings

A prime factor of the classical left quotient detects the image of its radical.
Compactness then gives a least obstruction to each required Ore equation.
-/

namespace DartLean.CompactChainOre

universe v

open MulOpposite AnnihilatorAvoidance

section PrimeChain

variable {A : Type v} [Ring A] [IsLocalRing A]

omit [IsLocalRing A] in
private theorem leftAnnihilator_total_of_rightChain (hch : UniserialNoeth.RC A) (a b : A) :
    leftAnnihilator ({a} : Set A) ≤ leftAnnihilator {b} ∨
    leftAnnihilator {b} ≤ leftAnnihilator {a} := by
  rcases hch a b with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inr fun x hx => mem_leftAnnihilator_singleton.mpr
      (by rw [hr, ← mul_assoc, mem_leftAnnihilator_singleton.mp hx, zero_mul])
  · exact Or.inl fun x hx => mem_leftAnnihilator_singleton.mpr
      (by rw [hr, ← mul_assoc, mem_leftAnnihilator_singleton.mp hx, zero_mul])

private theorem exists_strict_ann (hch : UniserialNoeth.RC A) (hp : P_9 A)
    {a : A} (ha : a ≠ 0) (hAnn : leftAnnihilator ({a} : Set A) ≠ ⊥) :
    ∃ b : A, b ≠ 0 ∧ leftAnnihilator ({b} : Set A) ≠ ⊥ ∧
      leftAnnihilator ({b} : Set A) < leftAnnihilator ({a} : Set A) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAnn
  have hxa := mem_leftAnnihilator_singleton.mp hx
  have hex : ∃ t, x * t * a ≠ 0 := by
    by_contra! hcon
    exact (hp x a hcon).elim hx0 ha
  obtain ⟨t, ht⟩ := hex
  obtain ⟨u, hxu⟩ : ∃ u : Aˣ, x * (u : A) * a ≠ 0 := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := t) (b := 1 - t) (by abel) with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨u, hu ▸ ht⟩
    · refine ⟨u, ?_⟩
      rw [hu, mul_sub, sub_mul, mul_one, hxa, zero_sub, neg_ne_zero]
      exact ht
  let b := (u : A) * a
  refine ⟨b, fun h => ha (u.isUnit.mul_right_eq_zero.mp h), ?_, ?_⟩
  · have hy : x * (↑u⁻¹ : A) ≠ 0 := fun h => hx0 (u⁻¹.isUnit.mul_left_eq_zero.mp h)
    refine (Submodule.ne_bot_iff _).mpr ⟨_, mem_leftAnnihilator_singleton.mpr ?_, hy⟩
    change x * (↑u⁻¹ : A) * ((u : A) * a) = 0
    rw [mul_assoc, ← mul_assoc (↑u⁻¹ : A), Units.inv_mul, one_mul, hxa]
  · have hnot : ¬ leftAnnihilator ({a} : Set A) ≤ leftAnnihilator ({b} : Set A) := by
      intro h
      exact hxu (by simpa only [b, mul_assoc] using mem_leftAnnihilator_singleton.mp (h hx))
    exact lt_of_le_not_ge ((leftAnnihilator_total_of_rightChain hch a b).resolve_left hnot) hnot

/-- A prime right chain ring of finite left uniform dimension with a nonzero linearly
compact left ideal is a domain. -/
theorem isDomain_of_prime_chain (hch : UniserialNoeth.RC A) (hp : P_9 A)
    (hdim : HasFiniteUniformDimension A A) {V : Ideal A} (hV : V ≠ ⊥)
    (hLC : IsLinearlyCompact A V) : IsDomain A := by
  classical
  by_contra hdom
  have hzd : ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ b * a = 0 := by
    by_contra! h
    let : NoZeroDivisors A := ⟨fun {a b} hab => or_iff_not_imp_left.mpr fun ha =>
      by_contra fun hb => h b a hb ha hab⟩
    exact hdom (NoZeroDivisors.to_isDomain A)
  obtain ⟨a, b, ha, hb, hba⟩ := hzd
  have hAnn : leftAnnihilator ({a} : Set A) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨b, mem_leftAnnihilator_singleton.mpr hba, hb⟩
  have hnonsing : ¬ IsLeftNonsingular A := by
    intro hn
    let C := {c : A // c ≠ 0 ∧ leftAnnihilator ({c} : Set A) ≠ ⊥}
    have pred (c : C) : ∃ d : C, leftAnnihilator ({d.val} : Set A) < leftAnnihilator {c.val} := by
      obtain ⟨d, hd, hd', hlt⟩ := exists_strict_ann hch hp c.property.1 c.property.2
      exact ⟨⟨d, hd, hd'⟩, hlt⟩
    choose next hnext using pred
    let f : ℕ → C := fun n => next^[n] ⟨a, ha, hAnn⟩
    have hlt : ∀ n, leftAnnihilator ({(f (n + 1)).val} : Set A) <
        leftAnnihilator {(f n).val} := fun n => by
      simpa only [f, Function.iterate_succ_apply'] using hnext (f n)
    exact not_strictAnti_of_isClosedSubmodule hdim
      (fun n => isClosedSubmodule_leftAnnihilator hn {(f n).val}) hlt
  rw [isLeftNonsingular_iff_singularSubmodule_eq_bot] at hnonsing
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnonsing
  let U := V ⊓ singularSubmodule A A
  have hU : U ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    have hex : ∃ t, z * t * v ≠ 0 := by
      by_contra! h
      exact (hp z v h).elim hz0 hv0
    obtain ⟨t, ht⟩ := hex
    exact (Submodule.ne_bot_iff _).mpr ⟨z * t * v,
      ⟨V.mul_mem_left _ hv,
        mem_singularSubmodule_self.mpr (isEssential_leftAnnihilator_mul_right
          (isEssential_leftAnnihilator_mul_right (mem_singularSubmodule_self.mp hz) t) v)⟩, ht⟩
  let f : U →ₗ[A] V := Submodule.inclusion (inf_le_left : U ≤ V)
  have hUlc : IsLinearlyCompact A U := by
    let e := LinearEquiv.ofInjective f (Submodule.inclusion_injective _)
    exact (hLC.of_le f.range).of_surjective e.symm.toLinearMap e.symm.surjective
  obtain ⟨p, hpU, hcut⟩ := exists_cut_eq_bot hUlc hU
    (fun p _ q _ => (leftAnnihilator_total_of_rightChain hch p q).imp
      (inf_le_inf_left U) (inf_le_inf_left U))
    (fun X Y _ _ hX hY => by
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
      have hex : ∃ t, x * t * y ≠ 0 := by
        by_contra! h
        exact (hp x y h).elim hx0 hy0
      obtain ⟨t, ht⟩ := hex
      exact ⟨x, hx, t * y, Y.mul_mem_left _ hy, by rwa [← mul_assoc]⟩)
  exact (mem_singularSubmodule_self.mp hpU.2) U hU (by simpa only [cut, inf_comm] using hcut)

end PrimeChain

end DartLean.CompactChainOre

namespace DartLean.CompactChainOre

universe u

open MulOpposite OreLocalization GoldieQuotientHelpers

section PrimeImages

variable {L E : Type u} [Ring L] [Ring E] [OreSet (nonZeroDivisors L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- Linear compactness passes along a surjective semilinear map, even if the scalar
map is not surjective. A congruence downstairs pulls back to one upstairs. -/
private theorem compact_of_surjective_semilinear {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {f : R →+* S}
    (h : IsLinearlyCompact R M) (g : M →ₛₗ[f] N) (hg : Function.Surjective g) :
    IsLinearlyCompact S N := by
  intro α I c hc
  classical
  choose b hb using fun i => hg (c i)
  have hc' (s : Finset α) : ∃ x : M, ∀ i ∈ s, x - b i ∈ (I i).comap g := by
    obtain ⟨z, hz⟩ := hc s
    obtain ⟨x, rfl⟩ := hg z
    exact ⟨x, fun i hi => Submodule.mem_comap.mpr (by rw [map_sub, hb]; exact hz i hi)⟩
  obtain ⟨x, hx⟩ := h.system (fun i => (I i).comap g) b hc'
  exact ⟨g x, fun i => by simpa only [map_sub, hb] using Submodule.mem_comap.mp (hx i)⟩

private theorem chain_of_surjective {A B : Type u} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) (hA : P_76.left A) : P_76.left B := by
  intro I J
  rcases hA (I.comap f) (J.comap f) with h | h
  · exact Or.inl ((Ideal.comap_le_comap_iff_of_surjective f hf _ _).mp h)
  · exact Or.inr ((Ideal.comap_le_comap_iff_of_surjective f hf _ _).mp h)

variable [IsLocalRing (OreLocalization (nonZeroDivisors L) L)] (hL : P_76.left L) (π : OreLocalization (nonZeroDivisors L) L →+* E)
  (hπ : Function.Surjective π)

local notation "η" => π.comp ι

/-- The image of the denominator ideal is a right ideal in every factor of the left quotient. -/
private def primeImage : Ideal Eᵐᵒᵖ where
  carrier := {x | ∃ p ∈ denominatorIdeal, op (η p) = x}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩
    exact ⟨p + r, add_mem hp hr, by simp only [map_add, op_add]⟩
  smul_mem' := by
    rintro x _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := hπ x.unop
    obtain ⟨a, ha, he⟩ := exists_mul_ι_eq hL hp q
    refine ⟨a, ha, ?_⟩
    change op (π (ι a)) = x * op (π (ι p))
    rw [← op_unop x, ← hq, ← op_mul, ← map_mul, he]

local notation "V" => primeImage hL π hπ

private theorem mem_primeImage {x : Eᵐᵒᵖ} :
    x ∈ V ↔ ∃ p ∈ denominatorIdeal, op (η p) = x := Iff.rfl

private theorem compact_primeImage (hLC : P_170.right L) : IsLinearlyCompact Eᵐᵒᵖ V := by
  let P : Ideal Lᵐᵒᵖ :=
    { carrier := {x | x.unop ∈ (denominatorIdeal (L := L))}
      zero_mem' := by change (0 : L) ∈ denominatorIdeal; exact zero_mem _
      add_mem' := fun {a b} ha hb => by
        change (a + b).unop ∈ denominatorIdeal
        exact (denominatorIdeal (L := L)).add_mem ha hb
      smul_mem' := fun r x hx => by
        change (r * x).unop ∈ denominatorIdeal
        exact (denominatorIdeal (L := L)).mul_mem_right r.unop hx }
  let f : P →ₛₗ[(η).op] V :=
    { toFun := fun x => ⟨(η).op x, ⟨x.val.unop, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add ((η).op) x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_mul ((η).op) r x.val) }
  apply compact_of_surjective_semilinear ((p170_left_iff_isLinearlyCompact Lᵐᵒᵖ).mp hLC |>.of_le P) f
  rintro ⟨x, p, hp, rfl⟩
  exact ⟨⟨op p, hp⟩, rfl⟩

private theorem mul_denom_mem_primeImage (s : nonZeroDivisors L) {x : Eᵐᵒᵖ} (hx : x ∈ V) :
    x * op (η (s : L)) ∈ V := by
  obtain ⟨p, hp, rfl⟩ := (mem_primeImage hL π hπ).mp hx
  exact ⟨(s : L) * p, Ideal.mul_mem_left _ _ hp, by rw [map_mul, op_mul]⟩

private theorem exists_mul_denom_mem_primeImage {q : Q} (hq : q ∈ Ring.jacobson Q) :
    ∃ s : nonZeroDivisors L, op (π q) * op (η (s : L)) ∈ V := by
  obtain ⟨p, s, hsq⟩ := GoldieQuotient.exists_mul_eq q
  exact ⟨s, p, show ι p ∈ Ring.jacobson Q by rw [← hsq]; exact Ideal.mul_mem_left _ _ hq,
    by
      change op (π (ι p)) = op (π q) * op (π (ι (s : L)))
      rw [← op_mul, ← map_mul, hsq]⟩

/-- If the radical has nonzero image in a prime factor, the image of the denominator
ideal there is essential. Every point of the radical lies in a left-denominator
translate, and equal finite uniform dimensions make the smaller image essential
in each translate. -/
private theorem essential_primeImage (hprime : P_9 E)
    (hfin : HasFiniteUniformDimension Eᵐᵒᵖ V) {q : Q} (hq : q ∈ Ring.jacobson Q)
    (hq0 : π q ≠ 0) : IsEssential (V : Submodule Eᵐᵒᵖ Eᵐᵒᵖ) := by
  intro X hX
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  have hex : ∃ t : E, x.unop * t * π q ≠ 0 := by
    by_contra! hcon
    exact (hprime x.unop (π q) hcon).elim (fun h => hx0 (unop_injective h)) hq0
  obtain ⟨t, ht⟩ := hex
  obtain ⟨r, hr⟩ := hπ t
  obtain ⟨w, hw⟩ := hπ x.unop
  let y := w * r * q
  have hy : y ∈ Ring.jacobson Q := Ideal.mul_mem_left _ _ hq
  have hy0 : op (π y) ≠ 0 := fun h =>
    ht (by simpa only [y, map_mul, hr, hw, unop_op, unop_zero] using congrArg unop h)
  have hyX : op (π y) ∈ X := by
    simpa only [y, map_mul, hw, op_mul, op_unop, mul_assoc, smul_eq_mul] using
      X.smul_mem (op (π q) * op (π r)) hx
  obtain ⟨s, hs⟩ := exists_mul_denom_mem_primeImage hL π hπ hy
  let d := op (η (s : L))
  have hd : IsUnit d := IsUnit.op ((GoldieQuotient.isUnit_ι s).map π)
  let f : Eᵐᵒᵖ →ₗ[Eᵐᵒᵖ] Eᵐᵒᵖ := LinearMap.mulRight _ d
  have hf : Function.Injective f := hd.mul_left_injective
  let g : V →ₗ[Eᵐᵒᵖ] V :=
    (f.comp (V : Submodule _ _).subtype).codRestrict V (fun x => mul_denom_mem_primeImage hL π hπ s x.property)
  have hg : Function.Injective g := fun a b hab => Subtype.ext (hf (congrArg Subtype.val hab))
  have hess := isEssential_range_of_injective hfin hg
  let y' : V := ⟨f (op (π y)), hs⟩
  have hy' : y' ≠ 0 := fun h => hy0 (hf (by simpa only [y', Submodule.coe_zero, map_zero] using congrArg Subtype.val h))
  obtain ⟨a, ha0, ha⟩ := exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hess)
    (Submodule.mem_top : y' ∈ (⊤ : Submodule Eᵐᵒᵖ V)) hy'
  obtain ⟨b, hb⟩ := ha
  have he : f b.val = f (a • op (π y)) := by
    rw [map_smul]
    exact congrArg Subtype.val hb
  have hb' : (b : Eᵐᵒᵖ) = a • op (π y) := hf he
  refine (Submodule.ne_bot_iff _).mpr ⟨b, ⟨b.property, hb'.symm ▸ X.smul_mem a hyX⟩, ?_⟩
  intro hb0
  apply ha0
  rw [← hb, show b = 0 from Subtype.ext hb0, map_zero]

include hL hπ in
/-- Every image of a radical element in a prime factor of the left quotient
already has a representative in the denominator ideal. -/
theorem radical_image_in_prime_factor [Nontrivial E] (hprime : P_9 E) (hLC : P_170.right L)
    {q : Q} (hq : q ∈ Ring.jacobson Q) :
    ∃ p ∈ denominatorIdeal, η p = π q := by
  classical
  by_cases hq0 : π q = 0
  · exact ⟨0, zero_mem _, by simp [hq0]⟩
  have hc := compact_primeImage hL π hπ hLC
  have hfin := NormalGoldman.hasFiniteUniformDimension_of_isLinearlyCompact hc
  have hEss := essential_primeImage hL π hπ hprime hfin hq hq0
  have hdim : HasFiniteUniformDimension Eᵐᵒᵖ Eᵐᵒᵖ :=
    FPFDeltaStar.hasFiniteUniformDimension_of_isEssential hfin (V : Submodule _ _).subtype_injective
      (by simpa only [Submodule.range_subtype] using hEss)
  have hV : V ≠ ⊥ := fun h => hEss ⊤ top_ne_bot (by simp [h])
  have hchain := chain_of_surjective π hπ (chain_quotient hL)
  have : IsLocalRing Eᵐᵒᵖ := P_23.symmetric (T_71.mp hchain).1
  have hdom : P_8 Eᵐᵒᵖ :=
    isDomain_of_prime_chain (UniserialNoeth.rc_op (UniserialNoeth.lc_of_P76 hchain))
      (P_9.symmetric hprime) hdim hV hc
  have : IsDomain E := (SymmetricRingProperty.symmetric_iff' E P_8).mpr hdom
  have : IsDomain Eᵐᵒᵖ := hdom
  let f : Eᵐᵒᵖ →ₗ[Eᵐᵒᵖ] Eᵐᵒᵖ := LinearMap.mulRight _ (op (π q))
  have hq_op : op (π q) ≠ 0 := fun h => hq0 (op_injective h)
  have hf : Function.Injective f := fun _ _ h => mul_right_cancel₀ hq_op h
  have hEss₂ : IsEssential (Submodule.map f (V : Submodule _ _)) := by
    rw [← isEssentialIn_top_iff]
    refine IsEssentialIn.trans ((isEssentialIn_top_iff.mpr hEss).map hf) ?_
    rw [← LinearMap.range_eq_map]
    exact isEssentialIn_top_iff.mpr (isEssential_range_of_injective hdim hf)
  obtain ⟨y, ⟨hyV, hyf⟩, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hEss₂ V hV)
  obtain ⟨x, hxV, rfl⟩ := hyV
  obtain ⟨a, ha, haeq⟩ := (mem_primeImage hL π hπ).mp hxV
  obtain ⟨b, hb, hbeq⟩ := (mem_primeImage hL π hπ).mp hyf
  have ha0 : η a ≠ 0 := fun h => by
    apply hy0
    rw [← haeq, h, op_zero, map_zero]
  have hba : η b = π q * η a := by
    rw [← haeq] at hbeq
    exact op_injective hbeq
  have hqrad : π q ∈ Ring.jacobson E := by
    rw [← Ideal.mem_comap, ← Ideal.jacobson_bot, Ideal.comap_jacobson_of_surjective hπ]
    exact Ideal.jacobson_mono bot_le (by simpa only [Ideal.jacobson_bot] using hq)
  rcases UniserialNoeth.lc_of_P76 hL a b with ⟨l, hl⟩ | ⟨l, hl⟩
  · have he : (1 - η l * π q) * η a = 0 := by
      have hEq : η a = η l * η b := by rw [← map_mul, ← hl]
      rw [sub_mul, one_mul, mul_assoc (η l), ← hba, ← hEq, sub_self]
    have hu := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson
      (Ideal.mul_mem_left _ (η l) hqrad)
    exact (ha0 (hu.mul_right_eq_zero.mp he)).elim
  · have he : η l = π q := by
      apply mul_right_cancel₀ ha0
      rw [← map_mul, ← hl, hba]
    refine ⟨l, mem_denominatorIdeal_iff.mpr fun hreg => ?_, he⟩
    exact RadicalShape.not_isUnit_of_mem_jacobson hqrad
      (he ▸ (isUnit_ι_iff.mpr hreg).map π)

end PrimeImages

end DartLean.CompactChainOre

namespace DartLean.CompactChainOre

universe u

open MulOpposite OreLocalization GoldieQuotientHelpers

section IdealLayer

variable {F : Type u} [Ring F]

private def leftAnnIdeal (U : TwoSidedIdeal F) : TwoSidedIdeal F :=
  .mk' {x | ∀ w ∈ U, x * w = 0}
    (by intro w _; simp)
    (fun ha hb w hw => by rw [add_mul, ha w hw, hb w hw, add_zero])
    (fun ha w hw => by rw [neg_mul, ha w hw, neg_zero])
    (fun {x y} hy w hw => by rw [mul_assoc, hy w hw, mul_zero])
    (fun {x y} hx w hw => by rw [mul_assoc, hx _ (U.mul_mem_left _ _ hw)])

private theorem mem_leftAnnIdeal {U : TwoSidedIdeal F} {x : F} :
    x ∈ leftAnnIdeal U ↔ ∀ w ∈ U, x * w = 0 := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

private theorem leftAnnIdeal_prime {U : TwoSidedIdeal F} {w : F} (hw : w ∈ U) (hw0 : w ≠ 0)
    (hgen : ∀ x ∈ U, x ≠ 0 → TwoSidedIdeal.span ({x} : Set F) = U) :
    IsPrimeIdeal (leftAnnIdeal U) := by
  refine ⟨fun h => hw0 (by
    have hu : (1 : F) ∈ leftAnnIdeal U := h ▸ TwoSidedIdeal.mem_top _
    simpa using mem_leftAnnIdeal.mp hu w hw), ?_⟩
  intro a b hab
  by_cases hb : b ∈ leftAnnIdeal U
  · exact Or.inr hb
  · left
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ U, b * x ≠ 0 := by
      by_contra! h
      exact hb (mem_leftAnnIdeal.mpr h)
    have hspan := hgen (b * x) (U.mul_mem_left _ _ hx) hx0
    apply mem_leftAnnIdeal.mpr
    intro z hz
    rw [← hspan] at hz
    have hz' : ∀ r, a * r * z = 0 := by
      induction hz using TwoSidedIdeal.span_induction with
      | mem y hy =>
        obtain rfl : y = b * x := hy
        exact fun r => by rw [← mul_assoc, mem_leftAnnIdeal.mp (hab r) x hx]
      | zero => simp
      | add y z _ _ hy hz => exact fun r => by rw [mul_add, hy, hz, zero_add]
      | neg y _ hy => exact fun r => by rw [mul_neg, hy, neg_zero]
      | left_absorb c y _ hy => exact fun r => by rw [← mul_assoc, mul_assoc a, hy]
      | right_absorb c y _ hy => exact fun r => by rw [← mul_assoc, hy, zero_mul]
    simpa using hz' 1

/-- An injective endomorphism of a module of finite uniform dimension is onto if every
nonzero scalar action is invertible. Use essentiality of its range on each cyclic submodule. -/
private theorem surjective_of_scalar_division {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    (hdim : HasFiniteUniformDimension A M)
    (h : ∀ r : A, (∃ x : M, r • x ≠ 0) → Function.Bijective (fun x : M => r • x))
    (f : M →ₗ[A] M) (hf : Function.Injective f) : Function.Surjective f := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [map_zero, hy]⟩
  have he := isEssential_range_of_injective hdim hf
  obtain ⟨r, hr0, hr⟩ := exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr he)
    (Submodule.mem_top : y ∈ (⊤ : Submodule A M)) hy
  obtain ⟨w, hw⟩ := hr
  have hrBij := h r ⟨y, hr0⟩
  obtain ⟨v, hv⟩ := hrBij.surjective w
  refine ⟨v, hrBij.injective ?_⟩
  change r • v = w at hv
  rw [← f.map_smul, hv, hw]

/-- Images of two-sided ideals under a surjection, with an elementwise membership rule. -/
private def idealImage {A B : Type u} [Ring A] [Ring B] (f : A →+* B)
    (hf : Function.Surjective f) (J : TwoSidedIdeal A) : TwoSidedIdeal B :=
  .mk' {x | ∃ a ∈ J, f a = x}
    ⟨0, zero_mem _, map_zero _⟩
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, neg_mem ha, map_neg _ _⟩)
    (by
      rintro x _ ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := hf x
      exact ⟨r * a, J.mul_mem_left _ _ ha, map_mul _ _ _⟩)
    (by
      rintro _ x ⟨a, ha, rfl⟩
      obtain ⟨r, rfl⟩ := hf x
      exact ⟨a * r, J.mul_mem_right _ _ ha, map_mul _ _ _⟩)

private theorem mem_idealImage {A B : Type u} [Ring A] [Ring B] {f : A →+* B}
    {hf : Function.Surjective f} {J : TwoSidedIdeal A} {x : B} :
    x ∈ idealImage f hf J ↔ ∃ a ∈ J, f a = x := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

end IdealLayer

end DartLean.CompactChainOre

namespace DartLean.CompactChainOre

universe u

open MulOpposite OreLocalization GoldieQuotientHelpers

section Obstruction

variable {L : Type u} [Ring L] [OreSet (nonZeroDivisors L)]
  [IsLocalRing (OreLocalization (nonZeroDivisors L) L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- Linear compactness passes from an ideal to its subideals, with the two induced
module structures kept explicit. -/
private theorem compact_of_subideal {A : Type u} [Ring A] {V W : Ideal A}
    (h : IsLinearlyCompact A V) (hle : W ≤ V) : IsLinearlyCompact A W := by
  let f : W →ₗ[A] V := Submodule.inclusion hle
  let e := LinearEquiv.ofInjective f (Submodule.inclusion_injective hle)
  exact (h.of_le f.range).of_surjective e.symm.toLinearMap e.symm.surjective

omit [IsLocalRing (OreLocalization (nonZeroDivisors L) L)] in
/-- The nonzero layer of two consecutive ideals is generated as a two-sided
ideal by any one of its nonzero elements. -/
private theorem span_eq_ideal_layer {A B : TwoSidedIdeal Q} (hBA : B ≤ A)
    (hmin : ∀ C : TwoSidedIdeal Q, C < A → C ≤ B)
    {w : B.ringCon.Quotient} (hw : w ∈ idealImage B.ringCon.mk' B.ringCon.mk'_surjective A)
    (hw0 : w ≠ 0) :
    TwoSidedIdeal.span {w} = idealImage B.ringCon.mk' B.ringCon.mk'_surjective A := by
  let π := B.ringCon.mk'
  let U := idealImage π B.ringCon.mk'_surjective A
  let S := TwoSidedIdeal.span ({w} : Set B.ringCon.Quotient)
  have hSU : S ≤ U := TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hw)
  have liftA {x : Q} (hx : π x ∈ U) : x ∈ A := by
    obtain ⟨a, ha, he⟩ := mem_idealImage.mp hx
    have hxa : x - a ∈ B := (MarkovMaxPI.mk'_eq_zero_iff B _).mp (by rw [map_sub, he, sub_self])
    simpa using A.add_mem (hBA hxa) ha
  have hSA : S.comap π ≤ A := fun x hx => liftA (hSU ((TwoSidedIdeal.mem_comap π).mp hx))
  have he : S.comap π = A := by
    by_contra hn
    obtain ⟨x, hx⟩ := B.ringCon.mk'_surjective w
    have hxS : x ∈ S.comap π := (TwoSidedIdeal.mem_comap π).mpr
      (hx ▸ TwoSidedIdeal.subset_span (Set.mem_singleton w))
    exact hw0 (hx.symm ▸ (MarkovMaxPI.mk'_eq_zero_iff B x).mpr (hmin _ (lt_of_le_of_ne hSA hn) hxS))
  refine le_antisymm hSU ?_
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_idealImage.mp hx
  exact (TwoSidedIdeal.mem_comap π).mp (he ▸ ha)

/-- If the radical acts nontrivially on the compact part of a simple ideal layer,
the compact part is the whole layer. -/
private theorem eq_layer_of_nonzero_action {A B : TwoSidedIdeal Q}
    (hL : P_76.left L) (hLC : P_170.right L)
    (hBA : B ≤ A) (hmin : ∀ C : TwoSidedIdeal Q, C < A → C ≤ B)
    (j : Q) (hj : j ∈ Ring.jacobson Q)
    (w : B.ringCon.Quotient)
    (hwU : w ∈ idealImage B.ringCon.mk' B.ringCon.mk'_surjective A)
    (hjw : B.ringCon.mk' j * w ≠ 0) :
    ∀ x ∈ idealImage B.ringCon.mk' B.ringCon.mk'_surjective A,
      op x ∈ primeImage hL B.ringCon.mk' B.ringCon.mk'_surjective := by
  let π := B.ringCon.mk'
  let U := idealImage π B.ringCon.mk'_surjective A
  let Ann := leftAnnIdeal U
  have hgen : ∀ x ∈ U, x ≠ 0 → TwoSidedIdeal.span ({x} : Set B.ringCon.Quotient) = U :=
    fun _ hx hx0 => span_eq_ideal_layer hBA hmin hx hx0
  have hAnn : IsPrimeIdeal Ann := leftAnnIdeal_prime hwU (fun he => hjw (by rw [he, mul_zero])) hgen
  obtain ⟨htriv, hprime⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hAnn
  let ρ := Ann.ringCon.mk'.comp π
  have hρ := Ann.ringCon.mk'_surjective.comp B.ringCon.mk'_surjective
  let V := primeImage hL π B.ringCon.mk'_surjective
  let T := π j * w
  have hT : T ∈ U := U.mul_mem_left _ _ hwU
  have hspan := hgen T hT hjw
  have left_mul_mem (r : B.ringCon.Quotient) : op (r * T) ∈ V := by
    obtain ⟨q, rfl⟩ := B.ringCon.mk'_surjective r
    obtain ⟨p, hp, he⟩ := radical_image_in_prime_factor hL ρ hρ hprime hLC
      (Ideal.mul_mem_left _ q hj)
    have hdiff : π (ι p) - π (q * j) ∈ Ann :=
      (MarkovMaxPI.mk'_eq_zero_iff Ann _).mp (by rw [map_sub]; exact sub_eq_zero.mpr he)
    have hmul := mem_leftAnnIdeal.mp hdiff w hwU
    rw [sub_mul, sub_eq_zero, map_mul, mul_assoc] at hmul
    rw [← show π (ι p) * w = π q * T from hmul, op_mul]
    exact V.mul_mem_left _ (mem_primeImage hL π B.ringCon.mk'_surjective |>.mpr ⟨p, hp, rfl⟩)
  intro x hx
  change x ∈ U at hx
  rw [← hspan] at hx
  have hmul : ∀ r : B.ringCon.Quotient, op (r * x) ∈ V := by
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy => obtain rfl : y = T := hy; exact left_mul_mem
    | zero => intro r; simp
    | add y z _ _ hy hz =>
      intro r
      rw [mul_add, op_add]
      exact V.add_mem (hy r) (hz r)
    | neg y _ hy =>
      intro r
      rw [mul_neg, op_neg]
      exact V.neg_mem (hy r)
    | left_absorb c y _ hy => exact fun r => by rw [← mul_assoc]; exact hy (r * c)
    | right_absorb c y _ hy =>
      intro r
      rw [← mul_assoc, op_mul]
      exact V.mul_mem_left _ (hy r)
  simpa using hmul 1

end Obstruction

end DartLean.CompactChainOre

namespace DartLean.CompactChainOre

universe u

open MulOpposite OreLocalization GoldieQuotientHelpers

section LeftDivision

variable {L : Type u} [Ring L] [OreSet (nonZeroDivisors L)]
  [IsLocalRing (OreLocalization (nonZeroDivisors L) L)]

local notation "Q" => OreLocalization (nonZeroDivisors L) L
local notation "ι" => (GoldieQuotient.ι : L →+* Q)

/-- Left division by a regular element is possible on the denominator ideal.
If the least obstruction were nonzero, its simple layer would allow a further
division step, contradicting minimality. -/
theorem denominatorIdeal_left_division (hL : P_76.left L) (hLC : P_170.right L)
    (s : nonZeroDivisors L) {z : L} (hz : z ∈ denominatorIdeal) :
    ∃ b ∈ denominatorIdeal, (s : L) * b = z := by
  classical
  let V := primeImage hL (RingHom.id Q) Function.surjective_id
  have hVc : IsLinearlyCompact Qᵐᵒᵖ V :=
    compact_primeImage hL (RingHom.id Q) Function.surjective_id hLC
  let J := (Ring.jacobson Q).toTwoSided
  have hJ (x : V) : x.val.unop ∈ J := by
    obtain ⟨p, hp, he⟩ := x.property
    apply Ideal.mem_toTwoSided.mpr
    rw [← he]
    exact hp
  have hch := chain_quotient hL
  have hch₂ (A B : TwoSidedIdeal Q) : A ≤ B ∨ B ≤ A := by
    rcases hch A.asIdeal B.asIdeal with h | h
    · exact Or.inl (fun _ hx => h hx)
    · exact Or.inr (fun _ hx => h hx)
  let d := op (ι (s : L))
  let f : V →ₗ[Qᵐᵒᵖ] V :=
    (((LinearMap.mulRight Qᵐᵒᵖ d).comp (V : Submodule _ _).subtype)).codRestrict V
      (fun x => mul_denom_mem_primeImage hL (RingHom.id Q) Function.surjective_id s x.property)
  let z' : V := ⟨op (ι z), ⟨z, hz, rfl⟩⟩
  have hf (x : V) : (f x).val.unop = (ι (s : L)) * x.val.unop := rfl
  obtain ⟨A, hAJ, ⟨p, hp⟩, hmin⟩ := exists_least_obstruction V hVc J hJ hch₂ f z'
  by_cases hA : A = ⊥
  · have he : (z' - f p : V).val.unop = 0 := (TwoSidedIdeal.mem_bot _).mp (hA ▸ hp)
    obtain ⟨b, hb, hbp⟩ := p.property
    refine ⟨b, hb, GoldieQuotient.ι_injective ?_⟩
    change ι z - (f p).val.unop = 0 at he
    rw [hf, ← hbp] at he
    rw [map_mul]
    exact (sub_eq_zero.mp he).symm
  let B := lowerIdeal A
  have hBA : B ≤ A := lowerIdeal_le A
  let a := (z' - f p : V).val.unop
  have ha : a ∈ A := hp
  have haB : a ∉ B := by
    intro haB
    obtain ⟨C, hC, haC⟩ := (mem_lowerIdeal_iff hch₂ hA).mp haB
    exact hC.not_ge (hmin C (hC.le.trans hAJ) ⟨p, haC⟩)
  let π := B.ringCon.mk'
  let U := idealImage π B.ringCon.mk'_surjective A
  let Vq := primeImage hL π B.ringCon.mk'_surjective
  let W : Ideal (B.ringCon.Quotient)ᵐᵒᵖ := Vq ⊓ U.asIdealOpposite
  have hW (x : B.ringCon.Quotient) : op x ∈ W ↔
      ∃ b ∈ denominatorIdeal, π (ι b) = x ∧ x ∈ U := by
    constructor
    · intro hx
      obtain ⟨b, hb, he⟩ := hx.1
      exact ⟨b, hb, op_injective he, TwoSidedIdeal.mem_asIdealOpposite.mp hx.2⟩
    · rintro ⟨b, hb, he, hx⟩
      exact ⟨⟨b, hb, congrArg op he⟩, TwoSidedIdeal.mem_asIdealOpposite.mpr hx⟩
  have hU {x : Q} (hx : π x ∈ U) : x ∈ Ring.jacobson Q := by
    obtain ⟨b, hb, he⟩ := mem_idealImage.mp hx
    have hxb : x - b ∈ B := (MarkovMaxPI.mk'_eq_zero_iff B _).mp (by rw [map_sub, he, sub_self])
    have hxA : x ∈ A := by simpa using A.add_mem (hBA hxb) hb
    exact Ideal.mem_toTwoSided.mp (hAJ hxA)
  have hsub : ∀ C : TwoSidedIdeal Q, C < A → C ≤ B := fun _ h => le_sSup h
  have hgen : ∀ x ∈ U, x ≠ 0 → TwoSidedIdeal.span ({x} : Set B.ringCon.Quotient) = U :=
    fun _ hx hx0 => span_eq_ideal_layer hBA hsub hx hx0
  have hπa : π a ∈ U := mem_idealImage.mpr ⟨a, ha, rfl⟩
  have hπa0 : π a ≠ 0 := fun h => haB ((MarkovMaxPI.mk'_eq_zero_iff B _).mp h)
  let w : W := ⟨op (π a), (hW (π a)).mpr (by
    obtain ⟨b, hb, he⟩ := (z' - f p : V).property
    refine ⟨b, hb, ?_, hπa⟩
    have he' : ι b = a := by
      change op (ι b) = (z' - f p : V).val at he
      exact congrArg unop he
    rw [he'])⟩
  let d' := op (π (ι (s : L)))
  have hd' : IsUnit d' := IsUnit.op ((GoldieQuotient.isUnit_ι s).map π)
  let fW : W →ₗ[(B.ringCon.Quotient)ᵐᵒᵖ] W :=
    (((LinearMap.mulRight _ d').comp (W : Submodule _ _).subtype)).codRestrict W (fun x =>
      ⟨mul_denom_mem_primeImage hL π B.ringCon.mk'_surjective s x.property.1,
        TwoSidedIdeal.mem_asIdealOpposite.mpr
          (U.mul_mem_left _ _ (TwoSidedIdeal.mem_asIdealOpposite.mp x.property.2))⟩)
  have hfW (x : W) : (fW x).val.unop = π (ι (s : L)) * x.val.unop := rfl
  have hfWi : Function.Injective fW := fun x y he =>
    Subtype.ext (hd'.mul_left_injective (congrArg Subtype.val he))
  have hfWs : Function.Surjective fW := by
    by_cases hnon : ∃ j ∈ Ring.jacobson Q, ∃ y : W, π j * y.val.unop ≠ 0
    · obtain ⟨j, hj, y, hy⟩ := hnon
      have hyU : y.val.unop ∈ U := TwoSidedIdeal.mem_asIdealOpposite.mp y.property.2
      have hAll := eq_layer_of_nonzero_action hL hLC hBA hsub j hj y.val.unop hyU hy
      obtain ⟨dU, hdU⟩ := (GoldieQuotient.isUnit_ι s).map π
      intro x
      have hv : (↑dU⁻¹ : B.ringCon.Quotient) * x.val.unop ∈ U := U.mul_mem_left _ _ (TwoSidedIdeal.mem_asIdealOpposite.mp x.property.2)
      refine ⟨⟨op ((↑dU⁻¹ : B.ringCon.Quotient) * x.val.unop), hAll _ hv,
        TwoSidedIdeal.mem_asIdealOpposite.mpr hv⟩, ?_⟩
      apply Subtype.ext
      apply unop_injective
      rw [hfW]
      change π (ι (s : L)) * ((↑dU⁻¹ : B.ringCon.Quotient) * x.val.unop) = x.val.unop
      rw [← hdU, ← mul_assoc, Units.mul_inv, one_mul]
    · have hJw : ∀ j ∈ Ring.jacobson Q, ∀ y : W, π j * y.val.unop = 0 := by
        simpa only [not_exists, not_and, not_not] using hnon
      have hzero : ∀ j ∈ Ring.jacobson Q, ∀ x ∈ U, π j * x = 0 := by
        intro j hj x hx
        have hspan := hgen (π a) hπa hπa0
        rw [← hspan] at hx
        revert hj
        revert j
        induction hx using TwoSidedIdeal.span_induction with
        | mem y hy => obtain rfl : y = π a := hy; exact fun j hj => hJw j hj w
        | zero => simp
        | add y z _ _ hy hz =>
          intro j hj
          rw [mul_add, hy j hj, hz j hj, zero_add]
        | neg y _ hy =>
          intro j hj
          rw [mul_neg, hy j hj, neg_zero]
        | left_absorb c y _ hy =>
          obtain ⟨q, rfl⟩ := B.ringCon.mk'_surjective c
          intro j hj
          rw [← mul_assoc, ← map_mul, hy _ (Ideal.mul_mem_right _ _ hj)]
        | right_absorb c y _ hy =>
          intro j hj
          rw [← mul_assoc, hy j hj, zero_mul]
      have hWc := compact_of_subideal (compact_primeImage hL π B.ringCon.mk'_surjective hLC)
        (inf_le_left : W ≤ Vq)
      have hdW := NormalGoldman.hasFiniteUniformDimension_of_isLinearlyCompact hWc
      exact surjective_of_scalar_division hdW
        (bijective_smul_of_radical_annihilates hL π B.ringCon.mk'_surjective
          (chain_of_surjective π B.ringCon.mk'_surjective hch) U W hW
          (fun _ hx => hU hx) hzero) fW hfWi
  obtain ⟨v, hv⟩ := hfWs w
  obtain ⟨b, hb, hbv, -⟩ := (hW v.val.unop).mp v.property
  have he : π (ι (s : L)) * π (ι b) = π a := by
    rw [hbv, ← hfW, hv]
    rfl
  let b' : V := ⟨op (ι b), ⟨b, hb, rfl⟩⟩
  have hfinal : (z' - f (p + b') : V).val.unop ∈ B := by
    apply (MarkovMaxPI.mk'_eq_zero_iff B _).mp
    have hex : (z' - f (p + b') : V).val.unop = a - ι (s : L) * ι b := by
      rw [map_add]
      change ι z - ((f p).val.unop + (f b').val.unop) =
        ι z - (f p).val.unop - ι (s : L) * ι b
      rw [hf b']
      change ι z - ((f p).val.unop + ι (s : L) * ι b) = _
      abel
    rw [hex, map_sub, map_mul, he, sub_self]
  exact ((lt_of_le_of_ne hBA (fun h => haB (h ▸ ha))).not_ge
    (hmin B (hBA.trans hAJ) ⟨p + b', hfinal⟩)).elim

end LeftDivision

/-- A nontrivial left chain ring that is right linearly compact is right Ore. -/
theorem rightOre_of_chain (L : Type u) [Ring L] [Nontrivial L]
    (hL : P_76.left L) (hLC : P_170.right L) : P_94.right L := by
  obtain ⟨ore⟩ := T_101287 ⟨T_70 hL, T_520 hLC⟩
  let : OreSet (nonZeroDivisors L) := ore
  let Q := OreLocalization (nonZeroDivisors L) L
  have : Nontrivial Q := GoldieQuotient.ι_injective.nontrivial
  have : IsLocalRing Q := (T_71.mp (chain_quotient hL)).1
  exact rightOre_of_left_division hLC (denominatorIdeal_left_division hL hLC)

end DartLean.CompactChainOre
