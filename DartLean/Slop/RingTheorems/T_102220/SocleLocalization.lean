module

public import DartLean.Slop.RingTheorems.T_102220.Graph
public import DartLean.Slop.FPF.FPFHullUnitAssembly
public import DartLean.Slop.Localization.GoldieQuotient
public import DartLean.Slop.Localization.HereditaryOre
public import DartLean.Slop.RingTheorems.T_100122
public import DartLean.Slop.Localization.SimpleArtinianOrders
public import DartLean.Slop.RingTheorems.T_214
public import DartLean.Slop.Regular.VonNeumannRegular
public import DartLean.Slop.ChainConditions.Semiperfect

@[expose] public section

/-! # Localizing the action on the socle of a principal dual ring -/

namespace DartLean.PrincipalDualCS

open MulOpposite BilateralFPF

universe u

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R
local notation "A" => R ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "S" => Ring.socle R

section SocleAction

variable [IsPrincipalIdealRing R] (hd : IsLeftDualRing R)

/-- Socle right multiplication is an action of the opposite ring by left-linear maps. -/
private def socleRight : Rᵐᵒᵖ →+* Module.End R S where
  toFun r := (LinearMap.mulRight R r.unop).restrict (p := S) (fun x hx => by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd] at hx ⊢
    intro j hj
    change j * (x * r.unop) = 0
    rw [← mul_assoc, hx j hj, zero_mul])
  map_one' := by ext x; exact mul_one _
  map_zero' := by ext x; exact mul_zero _
  map_add' r t := by ext x; exact mul_add _ _ _
  map_mul' r t := by ext x; exact (mul_assoc _ _ _).symm

private theorem socleRight_apply (r : R) (s : S) :
    (socleRight hd (op r) s : R) = (s : R) * r := rfl

private def socleAction : A →+* (Module.End R S)ᵐᵒᵖ :=
  Ideal.Quotient.lift J ((socleRight hd).op.comp (RingEquiv.opOp R).toRingHom) (fun _ ha =>
    unop_injective (LinearMap.ext fun s => Subtype.ext (socle_mul_radical hd s.property ha)))

private theorem socleAction_apply (a : R) :
    (socleAction hd (π a)).unop = socleRight hd (op a) := by
  rw [socleAction, Ideal.Quotient.lift_mk]
  rfl

private theorem socleAction_isUnit [IsDedekindFiniteMonoid A]
    (a : A) (ha : a ∈ nonZeroDivisors A) : IsUnit (socleAction hd a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← isUnit_unop, socleAction_apply, Module.End.isUnit_iff]
  have hi : Function.Injective (socleRight hd (op r)) := fun x y he =>
    Subtype.ext (mul_right_injective ha (congrArg Subtype.val he))
  have : IsArtinian R S := ((IsSemisimpleModule.finite_tfae (R := R) (M := S)).out 1 3).mp (inferInstance : Module.Finite R S)
  exact ⟨hi, IsArtinian.surjective_of_injective_endomorphism _ hi⟩

end SocleAction

private theorem left_ann_projection {B : Type*} [Ring B] [IsNoetherianRing B]
    (h : P_71.left B) (T : Set Bᵐᵒᵖ) :
    ∃ e : Bᵐᵒᵖ, IsIdempotentElem e ∧ ∀ x : Bᵐᵒᵖ, (∀ t ∈ T, t * x = 0) ↔ e * x = x := by
  have hr := isLeftRickartRing_of_projective_span_singleton
    (fun a : B => h _ (Submodule.fg_span_singleton a))
  have hfin := orthogonallyFinite_of_isNoetherianRing (inferInstance : IsNoetherianRing B)
  have hright := (isRightBaerRing_of_isLeftRickartRing hr hfin).isRightRickartRing
  exact isRightBaerRing_of_isLeftRickartRing hright.op hfin.op T

/-- Left fractions suffice to transport a projector of a common left annihilator. -/
private theorem annihilator_in_fractions {B : Type*} [Ring B]
    [OreLocalization.OreSet (nonZeroDivisors B)] (T : Set Bᵐᵒᵖ) {e : Bᵐᵒᵖ}
    (he : ∀ x : Bᵐᵒᵖ, (∀ t ∈ T, t * x = 0) ↔ e * x = x) :
    ∀ q : (OreLocalization (nonZeroDivisors B) B)ᵐᵒᵖ,
      (∀ t ∈ T, GoldieQuotient.ι.op t * q = 0) ↔ GoldieQuotient.ι.op e * q = q := by
  let f := (GoldieQuotient.ι (B := B)).op
  intro q
  obtain ⟨b, s, hs⟩ := GoldieQuotient.exists_mul_eq q.unop
  have hq : q * f (op (s : B)) = f (op b) := unop_injective hs
  have hu : IsUnit (f (op (s : B))) := isUnit_op.mpr (GoldieQuotient.isUnit_ι s)
  have hf : Function.Injective f := fun a b hab =>
    unop_injective (GoldieQuotient.ι_injective (congrArg unop hab))
  have hz (t : Bᵐᵒᵖ) : f t * q = 0 ↔ t * op b = 0 := by
    calc
      f t * q = 0 ↔ (f t * q) * f (op (s : B)) = 0 * f (op (s : B)) := hu.mul_left_inj.symm
      _ ↔ f (t * op b) = f 0 := by rw [mul_assoc, hq, map_mul, zero_mul, map_zero]
      _ ↔ _ := hf.eq_iff
  have hfix : f e * q = q ↔ e * op b = op b := by
    calc
      f e * q = q ↔ (f e * q) * f (op (s : B)) = q * f (op (s : B)) := hu.mul_left_inj.symm
      _ ↔ f (e * op b) = f (op b) := by rw [mul_assoc, hq, map_mul]
      _ ↔ _ := hf.eq_iff
  rw [hfix, ← he]
  exact ⟨fun h t ht => (hz t).mp (h t ht), fun h t ht => (hz t).mpr (h t ht)⟩

/-- An idempotent that projects onto the common right kernel of a left ideal has complementary
idempotent in that ideal, when the ambient ring is semisimple. -/
private theorem complement_mem_span {B : Type*} [Ring B] [IsSemisimpleRing B]
    (T : Set B) {e : B}
    (he : ∀ x : B, (∀ t ∈ T, t * x = 0) ↔ e * x = x) :
    1 - e ∈ Ideal.span T := by
  obtain ⟨I, hI⟩ := exists_isCompl (Ideal.span T)
  obtain ⟨p, hp, hspan⟩ := exists_isIdempotentElem_span_eq_of_isCompl hI
  have ht (t : B) (ht : t ∈ T) : t * (1 - p) = 0 := by
    obtain ⟨b, hb : b * p = t⟩ :=
      Submodule.mem_span_singleton.mp (hspan ▸ Ideal.subset_span ht)
    rw [← hb, mul_assoc, mul_sub, mul_one, hp.eq, sub_self, mul_zero]
  have h := (he (1 - p)).mp ht
  have heq : (1 - e) * p = 1 - e := by
    rw [mul_sub, mul_one] at h
    calc
      (1 - e) * p = p + (e - e * p) - e := by rw [sub_mul, one_mul]; abel
      _ = 1 - e := by rw [h]; abel
  rw [hspan, ← heq]
  exact Submodule.mem_span_singleton.mpr ⟨1 - e, rfl⟩

/-- The simple radical quotient case. The left Baer projection of the annihilator remains
a projection after localization, so it acts on the socle without choosing matrix coordinates. -/
theorem leftCS_of_simple_quotient [IsPrincipalIdealRing R] (hd : IsLeftDualRing R)
    [IsSimpleRing A] : P_110.left R := by
  classical
  let : IsPrincipalIdealRing A :=
    IsPrincipalIdealRing.of_surjective π Ideal.Quotient.mk_surjective
  have hprime := T_214Aux.prime_of_isSimpleRing (R := A)
  have hsemi (a : A) (ha : ∀ b : A, a * b * a = 0) : a = 0 :=
    (hprime a a ha).elim id id
  let := GoldieQuotient.oreSet hsemi
  let Q := OreLocalization (nonZeroDivisors A) A
  let ι : A →+* Q := GoldieQuotient.ι
  let : IsSimpleRing Q := GoldieQuotient.isSimpleRing hprime
  let : IsSemisimpleRing Q := GoldieQuotient.isSemisimpleRing hsemi
  have : IsDedekindFiniteMonoid A :=
    IsDedekindFiniteMonoid.of_injective ι GoldieQuotient.ι_injective
  let G : Q →+* (Module.End R S)ᵐᵒᵖ := GoldieQuotient.lift (socleAction hd) (socleAction_isUnit hd)
  let act : Qᵐᵒᵖ →+* Module.End R S := (RingEquiv.opOp _).symm.toRingHom.comp G.op
  let f : Rᵐᵒᵖ →+* Qᵐᵒᵖ := (ι.comp π).op
  have hf : ClearsRight f := by
    intro q
    obtain ⟨b, d, hb⟩ := GoldieQuotient.exists_mul_eq q.unop
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (d : A)
    refine ⟨op c, op r, isUnit_op.mpr ?_, unop_injective ?_⟩
    · change IsUnit (ι (π c))
      rw [hc]
      exact GoldieQuotient.isUnit_ι d
    · change ι (π c) * q.unop = ι (π r)
      rwa [hc, hr]
  have hg (r : Rᵐᵒᵖ) (x : S) : (act (f r) x : R) = x.val * r.unop := by
    change ((G (ι (π r.unop))).unop x : R) = _
    rw [GoldieQuotient.lift_ι, socleAction_apply]
    rfl
  have h71 := T_100122_left (R := A) ⟨hsemi, (inferInstance : IsBezout A),
    ⟨GoldieQuotient.hasFiniteUniformDimension_of_isNoetherianRing, inferInstance⟩⟩
  apply isCS_of_graph hd
  intro C
  let E : Ideal Rᵐᵒᵖ := leftAnnihilator (op '' (C : Set R))
  have hE (h : R) : op h ∈ E ↔ ∀ x ∈ C, x * h = 0 := by
    change (∀ y ∈ op '' (C : Set R), op h * y = 0) ↔ _
    constructor
    · intro hz x hx
      exact congrArg unop (hz (op x) ⟨x, hx, rfl⟩)
    · rintro hz _ ⟨x, hx, rfl⟩
      exact unop_injective (hz x hx)
  let T : Set Aᵐᵒᵖ := (π).op '' (E : Set Rᵐᵒᵖ)
  obtain ⟨ê, hê, hproj⟩ := left_ann_projection h71 T
  have heA : IsIdempotentElem ê.unop := congrArg unop hê.eq
  have hnil (r : R) (hr : r ∈ RingHom.ker π) : IsNilpotent r := by
    obtain ⟨n, hn⟩ := isNilpotent_jacobson_of_johns hd
    refine ⟨n, (Submodule.mem_bot R).mp ?_⟩
    rw [← Ideal.zero_eq_bot, ← hn]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hr) n
  obtain ⟨e, he, heq⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent π hnil ê.unop
    (Ideal.Quotient.mk_surjective ê.unop) heA
  have hef : f (op e) = ι.op ê := by apply unop_injective; change ι (π e) = ι ê.unop; rw [heq]
  have hker (q : Qᵐᵒᵖ) : (∀ t ∈ E, f t * q = 0) ↔ f (op e) * q = q := by
    rw [hef, ← annihilator_in_fractions T hproj]
    constructor
    · rintro h _ ⟨t, ht, htq⟩
      exact htq ▸ h t ht
    · intro h t ht
      exact h ((π).op t) ⟨t, ht, rfl⟩
  have heh (h : R) (hh : op h ∈ E) : π (e * h) = 0 := by
    have H := (hker (f (op e))).mpr (by rw [← map_mul, (FPFHullInvariant.idemOp he).eq])
      (op h) hh
    rw [← map_mul, ← map_zero f] at H
    exact GoldieQuotient.ι_injective (congrArg unop H)
  have hsep (x : S) : (x : R) ∈ C ↔ (x : R) * e = x := by
    constructor
    · intro hx
      have hk : ∀ t ∈ E, act (f t) x = 0 := by
        intro t ht
        apply Subtype.ext
        exact (hg t x).trans ((hE t.unop).mp (by simpa only [op_unop] using ht) x hx)
      have hmem : 1 - f (op e) ∈ Ideal.span (f '' (E : Set Rᵐᵒᵖ)) :=
        complement_mem_span _ (fun q =>
          (show (∀ t ∈ f '' (E : Set Rᵐᵒᵖ), t * q = 0) ↔ ∀ t ∈ E, f t * q = 0 from
            ⟨fun h t ht => h _ ⟨t, ht, (rfl : f t = f t)⟩, fun h _ ⟨t, ht, heq⟩ => heq ▸ h t ht⟩).trans (hker q))
      have hzero : act (1 - f (op e)) x = 0 := by
        refine Submodule.span_induction (fun q hq => ?_) ?_ ?_ ?_ hmem
        · obtain ⟨t, ht, htq⟩ := hq
          exact htq ▸ hk t ht
        · rw [map_zero, LinearMap.zero_apply]
        · intro a b _ _ ha hb
          rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
        · intro r a _ ha
          rw [smul_eq_mul, map_mul, mul_apply_eq_comp, ha, map_zero]
      rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hzero
      exact (hg (op e) x).symm.trans (congrArg Subtype.val hzero.symm)
    · intro hx
      apply hd.mem_of_forall C
      intro h hh
      have h0 := (hker (f (op e))).mpr (by rw [← map_mul, (FPFHullInvariant.idemOp he).eq])
        (op h) ((hE h).mpr hh)
      have hG := congrArg (fun q => (act q x : R)) h0
      rw [← map_mul, map_zero, LinearMap.zero_apply, hg] at hG
      rwa [unop_mul, unop_op, unop_op, ← mul_assoc, hx] at hG
  let K := (Ideal.span ({op e} : Set Rᵐᵒᵖ)) ⊔ E
  have hK (q : Qᵐᵒᵖ) (hq : ∀ r ∈ K, f r * q = 0) : q = 0 := by
    have h1 := (hker q).mp (fun t ht => hq t ((show E ≤ K from le_sup_right) ht))
    exact h1.symm.trans (hq (op e) ((show Ideal.span {op e} ≤ K from le_sup_left) (Ideal.subset_span rfl)))
  obtain ⟨r, hr, hru⟩ := exists_unit_add f (Or.inr hf) K hK 0
  rw [zero_add] at hru
  obtain ⟨p, hp, h, hh, hph⟩ := Submodule.mem_sup.mp hr
  obtain ⟨b, hb : b * op e = p⟩ := Submodule.mem_span_singleton.mp hp
  have hr' : r.unop = e * b.unop + h.unop := by rw [← hph, ← hb, unop_add, unop_mul, unop_op]
  have hreg : π r.unop ∈ nonZeroDivisors A := by
    have hu : IsUnit (ι (π r.unop)) := isUnit_unop.mpr hru
    refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · apply GoldieQuotient.ι_injective
      exact hu.mul_right_inj.mp (by rw [← map_mul, hx, map_zero, mul_zero])
    · apply GoldieQuotient.ι_injective
      exact hu.mul_left_inj.mp (by rw [← map_mul, hx, map_zero, zero_mul])
  refine ⟨e, h.unop, b.unop, he, fun s hs => hsep ⟨s, hs⟩, (hE _).mp (by simpa using hh),
    hr' ▸ hreg, heh _ (by simpa using hh), fun x hx => ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_jacobson_of_isEssential_leftAnnihilator_of_noetherian
  apply (isEssential_socle_of_johns hd).mono
  intro s hs
  have hsc : s * x ∈ C := C.mul_mem_left s hx
  have hsx : s * x ∈ S := by
    rw [socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd] at hs ⊢
    intro j hj
    rw [← mul_assoc, hs j hj, zero_mul]
  have hz := (hsep ⟨s * x, hsx⟩).mp hsc
  apply mem_leftAnnihilator_singleton.mpr
  rw [← mul_assoc, mul_sub, mul_one, hz, sub_self]

end DartLean.PrincipalDualCS
