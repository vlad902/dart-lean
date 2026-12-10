module

public import DartLean.Slop.FPF.FPFExchangeBoundedIndex
public import DartLean.Slop.FPF.FPFHullFiniteType
public import DartLean.Slop.FPF.FPFHullMatrix
public import DartLean.Slop.Radicals.PrimitiveJacobson
public import DartLean.Slop.RingTheorems.T_101043
public import DartLean.Slop.RingTheorems.T_100105

@[expose] public section

/-! # Stable range for exchange rings via their injective hull quotients -/

namespace DartLean.FPFExchangeHull

open MulOpposite

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Δ" => QCNonIBN.singularIdeal R E
local notation "Q" => (A ⧸ Δ)
local notation "π" => Ideal.Quotient.mk Δ

/-- An ideal of an exchange ring that contains no nonzero idempotent lies in the radical. -/
theorem le_jacobson_of_no_idempotent {I : Ideal R} [I.IsTwoSided] (hex : IsExchange R)
    (hI : ∀ e ∈ I, IsIdempotentElem e → e = 0) : I ≤ Ring.jacobson R := by
  intro a ha
  apply ChenExchange.mem_jacobson_of_forall_right_inv
  intro b
  obtain ⟨r, s, hr, _, hsum⟩ :=
    hex (a * -b) (1 + a * b) (by rw [mul_neg]; abel)
  have he := hI (a * -b * r) (I.mul_mem_right _ (I.mul_mem_right _ ha)) hr
  exact ⟨s, by rwa [he, zero_add] at hsum⟩

/-- The multiplier image, viewed with the same multiplication as the original ring. -/
noncomputable def representation {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) :
    R →+* Qᵐᵒᵖ := RingHom.unop ((RingEquiv.opOp Q).toRingHom.comp
      (FPFHullTrace.multiplierClass hι))

/-- The kernel of the multiplier representation is contained in the radical for exchange rings. -/
theorem ker_representation_le_jacobson {ι : R →ₗ[R] E}
    (hι : IsInjectiveHull ι) (hex : IsExchange R) :
    RingHom.ker (representation hι) ≤ Ring.jacobson R := by
  apply le_jacobson_of_no_idempotent hex
  intro e he hei
  have hem : π (FPFHullTrace.multiplier hι (op e)) = 0 :=
    (op_injective ((RingHom.mem_ker.mp he)))
  have hess := essential_comap ι (QCNonIBN.mem_singularIdeal.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hem))
  by_contra he0
  let L : Ideal R := Ideal.span {e}
  have heL : e ∈ L := Ideal.mem_span_singleton_self _
  apply hess L fun hL => he0 ((Submodule.mem_bot _).mp (hL ▸ heL))
  rw [eq_bot_iff]
  rintro x ⟨hx, hxL⟩
  have hxzero : FPFHullTrace.multiplier hι (op e) (ι x) = 0 := hx
  rw [FPFHullTrace.multiplier_apply, unop_op, (TauCeti.mem_span_singleton_iff_mul_eq_self hei).mp hxL] at hxzero
  exact (Submodule.mem_bot _).mpr (hι.injective_map (hxzero.trans ι.map_zero.symm))

private theorem exists_map_to_quotient {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) {I : Ideal R} [I.IsTwoSided] (hI : RingHom.ker f ≤ I) :
    ∃ g : S →+* R ⧸ I, Function.Surjective g ∧ g.comp f = Ideal.Quotient.mk I := by
  let p := Ideal.Quotient.mk I
  have hle : RingHom.ker f ≤ RingHom.ker p := by simpa [p, Ideal.mk_ker] using hI
  let g := f.liftOfSurjective hf ⟨p, hle⟩
  have hg : g.comp f = p := RingHom.liftOfSurjective_comp f hf ⟨p, hle⟩
  have hsurj : Function.Surjective (g.comp f) := hg.symm ▸
    (show Function.Surjective p from Ideal.Quotient.mk_surjective)
  exact ⟨g, Function.Surjective.of_comp hsurj, hg⟩

/-- The exchange ring inherits stable range one from the bound on its hull quotient. -/
theorem stableRange {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hex : IsExchange R) {n : ℕ} (hbound : ∀ a : Qᵐᵒᵖ, IsNilpotent a → a ^ n = 0) :
    IsStableRange1 R := by
  let f := representation hι
  let g := f.rangeRestrict
  have hg : Function.Surjective g := RingHom.rangeRestrict_surjective _
  have hker : RingHom.ker g ≤ Ring.jacobson R := fun a ha =>
    ker_representation_le_jacobson hι hex (RingHom.mem_ker.mpr
      (congrArg Subtype.val (RingHom.mem_ker.mp ha)))
  have hx : IsExchange f.range := IsExchange.surjective hex _ hg
  have hb (a : f.range) (ha : IsNilpotent a) : a ^ n = 0 :=
    Subtype.ext (hbound a.val (ha.map f.range.subtype))
  obtain ⟨j, hj, -⟩ := exists_map_to_quotient g hg hker
  exact isStableRange1_of_quotient_jacobson
    (T101043.isStableRange1_of_surjective (ExchangeBoundedIndex.stableRange hx hb) j hj)

/-- A bounded-index representation whose kernel is radical makes every left primitive
factor of an exchange ring semisimple. -/
theorem primitive_semisimple_from_range {S : Type u} [Ring S] (f : R →+* S)
    (hex : IsExchange R) (hker : RingHom.ker f ≤ Ring.jacobson R)
    {n : ℕ} (hbound : ∀ a : S, IsNilpotent a → a ^ n = 0)
    (M : Ideal R) (hM : M.IsMaximal) :
    IsSemisimpleRing (R ⧸ Module.annihilator R (R ⧸ M)) := by
  let I := Module.annihilator R (R ⧸ M)
  let B := R ⧸ I
  let : Module B (R ⧸ M) := Module.quotientAnnihilator
  have hsR : IsSimpleModule R (R ⧸ M) := (isSimpleModule_iff_isCoatom).mpr hM.out
  have hs : IsSimpleModule B (R ⧸ M) := by
    have : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective
      (Module.isTorsionBySet_annihilator R (R ⧸ M)).semilinearMap Function.bijective_id).mp hsR
  have hfaith : FaithfulSMul B (R ⧸ M) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m => ?_)
    have hm := hab m
    change a • m = b • m at hm
    rw [sub_smul, hm, sub_self]
  have := hsR.nontrivial
  have hnt : Nontrivial B := Module.nontrivial B (R ⧸ M)
  have h74 : P_74.left B := ⟨R ⧸ M, inferInstance, inferInstance, hs, hfaith⟩
  let g := f.rangeRestrict
  have hg : Function.Surjective g := RingHom.rangeRestrict_surjective _
  have hker' : RingHom.ker g ≤ Ring.jacobson R := fun a ha =>
    hker (RingHom.mem_ker.mpr (congrArg Subtype.val (RingHom.mem_ker.mp ha)))
  obtain ⟨j, hj, -⟩ := exists_map_to_quotient g hg
    (hker'.trans (Ideal.isPrimitive_annihilator (R ⧸ M)).jacobson_le)
  have hx : IsExchange f.range := IsExchange.surjective hex _ hg
  have hI : IsExchange B := IsExchange.surjective hx j hj
  have hb (a : f.range) (ha : IsNilpotent a) : a ^ n = 0 :=
    Subtype.ext (hbound a.val (ha.map f.range.subtype))
  apply JacobsonMU.isSemisimpleRing_of_bound
    (ChenExchange.exists_idem_of_jacobson_eq_bot hI (PrimitiveRing.jacobson_eq_bot_of_left h74))
  · intro e he hec
    have h := P_9_of_P_74_left h74 e (1 - e) fun a => by
      rw [hec, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
    exact h.imp id (fun hz => (sub_eq_zero.mp hz).symm)
  · exact ⟨n, fun _ _ _ σ => ExchangeBoundedIndex.card_le_of_sys hx j hj hb σ⟩

/-- The endomorphism quotient of a left FPF hull has bounded index. -/
theorem exists_nilpotence_bound {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h79 : P_79.left R) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : Qᵐᵒᵖ, IsNilpotent a → a ^ n = 0 := by
  obtain ⟨e, he, hab, hfull⟩ := FPFHullTrace.exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  exact FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hreg he hab hfull

/-- Right primitive factors are semisimple under left FPF and exchange. -/
theorem primitive_semisimple_op {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
    (hex : P_47 R) (h79 : P_79.left R) (M : Ideal Rᵐᵒᵖ) (hM : M.IsMaximal) :
    IsSemisimpleRing (Rᵐᵒᵖ ⧸ Module.annihilator Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ M)) := by
  obtain ⟨n, -, hn⟩ := exists_nilpotence_bound hι h79
  apply primitive_semisimple_from_range (FPFHullTrace.multiplierClass hι)
    (P_47.symmetric hex) (n := n) _ _ M hM
  · intro x hx
    apply TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr
    apply ker_representation_le_jacobson hι hex
    exact RingHom.mem_ker.mpr (congrArg op (RingHom.mem_ker.mp hx))
  · intro a ha
    exact op_injective (by simpa only [op_pow, op_zero] using hn (op a) (isNilpotent_op.mpr ha))

end DartLean.FPFExchangeHull
