module

public import DartLean.Slop.RingTheorems.T_102219.Orders
public import DartLean.Slop.FPF.FPFExchangeOre
public import DartLean.Slop.FPF.FPFHullMatrix

@[expose] public section

/-! # The finite type hull quotients of FPF rings -/

namespace DartLean.BilateralFPF

open MulOpposite FPFHullTrace FPFHullInvariant

universe u

variable {R : Type u} [Ring R]

/-- Every element has a central idempotent support in the ideal that it generates. -/
def HasCentralSupports (B : Type*) [Ring B] : Prop :=
  ∀ x : B, ∃ c : B, IsIdempotentElem c ∧ c ∈ Set.center B ∧
    c * x = x ∧ c ∈ TwoSidedIdeal.span {x}

theorem HasCentralSupports.mulOpposite {B : Type*} [Ring B] (h : HasCentralSupports B) :
    HasCentralSupports Bᵐᵒᵖ := by
  intro x
  obtain ⟨e, he, hec, hex, heI⟩ := h x.unop
  have hec' : op e ∈ Set.center Bᵐᵒᵖ := Semigroup.mem_center_iff.mpr fun y =>
    unop_injective ((Semigroup.mem_center_iff.mp hec y.unop).symm)
  refine ⟨op e, idemOp he, hec', unop_injective ?_, ?_⟩
  · exact (Semigroup.mem_center_iff.mp hec x.unop).trans hex
  · apply TwoSidedIdeal.mem_unop_iff.mp
    apply TwoSidedIdeal.span_le.mpr _ heI
    rw [Set.singleton_subset_iff]
    apply TwoSidedIdeal.mem_unop_iff.mpr
    rw [op_unop]
    exact TwoSidedIdeal.subset_span rfl

/-- A hull together with the properties needed to find Ore denominators. -/
structure OreHull (R : Type u) [Ring R] where
  B : Type u
  [ring : Ring B]
  hom : R →+* B
  supports : HasCentralSupports B
  regular : IsVonNeumannRegular B
  lift_idem : ∀ e : B, IsIdempotentElem e → e ∈ Set.center B → e ∈ hom.range
  clears : ClearsLeft hom ∨ ClearsRight hom
  semisimple : ∀ I : TwoSidedIdeal B, IsCoatom I → IsSemisimpleRing I.ringCon.Quotient

attribute [instance] OreHull.ring

private theorem central_idem_op {B : Type*} [Ring B] {e : Bᵐᵒᵖ}
    (h : e ∈ Set.center Bᵐᵒᵖ) : e.unop ∈ Set.center B := by
  apply Semigroup.mem_center_iff.mpr
  intro x
  exact congrArg unop ((Semigroup.mem_center_iff.mp h (op x)).symm)

private theorem semisimple_quotient_of_bound {B : Type*} [Ring B]
    (hreg : IsVonNeumannRegular B) {n : ℕ} (hbound : ∀ b : B, IsNilpotent b → b ^ n = 0)
    (I : TwoSidedIdeal B) (hI : IsCoatom I) : IsSemisimpleRing I.ringCon.Quotient := by
  let Q := I.ringCon.Quotient
  let π := I.ringCon.mk'
  have : IsSimpleRing Q := isSimpleRing_quotient I hI
  have hQ (x : Q) : ∃ y, x * y * x = x := by
    obtain ⟨b, rfl⟩ := I.ringCon.mk'_surjective x
    obtain ⟨c, hc⟩ := hreg b
    exact ⟨π c, by simpa only [map_mul] using congrArg π hc.symm⟩
  have hs : P_47 B := ExchangeElem.isExchange_of_forall_isSuitableElem fun a =>
    let ⟨b, hb⟩ := hreg (a - a * a)
    ExchangeElem.isSuitableElem_of_regular hb.symm
  apply JacobsonMU.isSemisimpleRing_of_bound
  · intro x hx
    obtain ⟨y, hy⟩ := hQ x
    exact ⟨y, by change x * y * (x * y) = x * y; rw [← mul_assoc, hy],
      fun h => hx (by rw [← hy, h, zero_mul])⟩
  · intro e he hec
    exact eq_zero_or_one_of_central_idem he (Semigroup.mem_center_iff.mpr fun x => (hec x).symm)
  · exact ⟨n, fun _ _ _ σ => ExchangeBoundedIndex.card_le_of_sys hs π I.ringCon.mk'_surjective hbound σ⟩

private theorem clearsLeft_multiplier {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (h79 : P_79.left R) :
    ClearsLeft (multiplierClass hι) := by
  classical
  let Q := Module.End R E ⧸ QCNonIBN.singularIdeal R E
  let π := Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)
  let f := multiplierClass hι
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  let ε : Q := e.unop
  have hε : IsIdempotentElem ε := congrArg unop he.eq
  have hDop : P_12 (idemOp hε).Corner := P_12_corner_of_isAbelianIdem hreg he hab
  have hD : P_12 hε.Corner := (P_12.symmetric_iff _).mpr
    (P_12.well_defined (opCornerEquiv' hε (idemOp hε)).symm hDop)
  obtain ⟨m, a, b, hs⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  have hs' : ∑ i, (b i).unop * ε * (a i).unop = 1 := by
    have H := congrArg ((opAddEquiv : Q ≃+ Qᵐᵒᵖ).symm) hs
    rw [map_sum] at H
    change ∑ i, (b i).unop * (ε * (a i).unop) = 1 at H
    simpa only [mul_assoc] using H
  obtain ⟨k, H, hH⟩ := exists_trace_assembly_of_support
    (exists_central_support hι h79) f.range
    (fun c hc hcc => center_idempotent_mem_range hι h79 hc hcc)
    hε hD (fun i => (b i).unop) (fun i => (a i).unop) hs'
  intro q
  let v : Fin k ⊕ Fin k → Q := Sum.elim H (fun j => H j * q)
  let ek := Fintype.equivFin (Fin k ⊕ Fin k)
  choose L hL using fun i => Ideal.Quotient.mk_surjective (v (ek.symm i))
  obtain ⟨n, g, a, -, hg, hsum⟩ := exists_simultaneous_trace hι h79 L
  have hgen : ∃ w : Fin n → Q, ∑ i, π (g i) * w i = 1 := by
    refine ⟨fun i => ∑ j : Option (Fin (Fintype.card (Fin k ⊕ Fin k))),
      π (j.elim 1 L) * f (a i j), ?_⟩
    simpa only [Finset.mul_sum, map_mul, mul_assoc] using hsum
  obtain ⟨t, i, j, c, hu⟩ := hH (fun i => π (g i)) hgen
  have hmem (i : Fin n) (j : Fin k ⊕ Fin k) : π (g i) * v j ∈ f.range := by
    simpa only [map_mul, hL, Equiv.symm_apply_apply] using hg i (ek j)
  let d := ∑ l, (c l : Q) * π (g (i l)) * H (j l)
  have hd : d ∈ f.range := Subring.sum_mem _ fun l _ =>
    by rw [mul_assoc]; exact Subring.mul_mem _ (c l).property (hmem _ (Sum.inl (j l)))
  have hdq : d * q ∈ f.range := by
    rw [show d = _ from rfl, Finset.sum_mul]
    exact Subring.sum_mem _ fun l _ => by
      rw [mul_assoc, mul_assoc]
      exact Subring.mul_mem _ (c l).property (hmem _ (Sum.inr (j l)))
  obtain ⟨d', hd'⟩ := hd
  obtain ⟨b', hb'⟩ := hdq
  exact ⟨d', b', hd' ▸ hu, by rw [hd', hb']⟩

private theorem isUnit_multiplierClass_iff {E : Type u} [AddCommGroup E] [Module R E]
    {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι) (hdf : IsDedekindFiniteMonoid
      (Module.End R E ⧸ QCNonIBN.singularIdeal R E)) (r : R) :
    IsUnit (multiplierClass hι (op r)) ↔ ∀ x : R, x * r = 0 → x = 0 := by
  let π := Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)
  refine ⟨?_, fun h => (FPFExchangeOre.isUnit_multiplier hι hdf h).map π⟩
  intro h x hx
  have hu : IsUnit (multiplier hι (op r)) :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
        (fun y hy => by
          rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
          exact Ideal.Quotient.eq_zero_iff_mem.mp hy)).mpr h
  apply hι.injective_map
  apply ((Module.End.isUnit_iff _).mp hu).1
  rw [multiplier_apply, unop_op, hx, map_zero ι, map_zero]

/-- The hull of a left FPF ring detects injectivity of right multiplication on the left regular
module. -/
theorem exists_leftHull (h79 : P_79.left R) :
    ∃ H : OreHull R, ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, x * r = 0 → x = 0 := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  let Q := Module.End R E ⧸ QCNonIBN.singularIdeal R E
  let f := multiplierClass hι
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have : IsStablyFiniteRing Qᵐᵒᵖ :=
    FPFHullInvariant.isStablyFiniteRing_of_full_abelian hreg he hab hfull
  have : IsStablyFiniteRing Q := (P_42.symmetric_iff Q).mpr (show IsStablyFiniteRing Qᵐᵒᵖ from inferInstance)
  obtain ⟨n, -, hn⟩ := FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hreg he hab hfull
  let F : R →+* Qᵐᵒᵖ := f.op.comp (RingEquiv.opOp R).toRingHom
  have hclear := clearsLeft_multiplier hι h79
  refine ⟨{ B := Qᵐᵒᵖ, hom := F
            supports := HasCentralSupports.mulOpposite (exists_central_support hι h79)
            regular := hreg, lift_idem := ?_, clears := Or.inr ?_
            semisimple := semisimple_quotient_of_bound hreg hn }, ?_⟩
  · intro e he hc
    obtain ⟨r, hr⟩ := center_idempotent_mem_range hι h79 (congrArg unop he.eq) (central_idem_op hc)
    exact ⟨r.unop, unop_injective hr⟩
  · intro q
    obtain ⟨d, b, hd, hb⟩ := hclear q.unop
    exact ⟨d.unop, b.unop, isUnit_op.mpr hd, unop_injective hb⟩
  · intro r
    exact isUnit_op.trans (isUnit_multiplierClass_iff hι inferInstance r)

/-- The hull of a right FPF ring detects injectivity of left multiplication on the right regular
module. -/
theorem exists_rightHull (h79 : P_79.right R) :
    ∃ H : OreHull R, ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0 := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := Rᵐᵒᵖ) Rᵐᵒᵖ
  let Q := Module.End Rᵐᵒᵖ E ⧸ QCNonIBN.singularIdeal Rᵐᵒᵖ E
  let f := multiplierClass hι
  have hreg := InjectiveEndQuotient.regular hι.injective_module
  have hop : IsVonNeumannRegular Qᵐᵒᵖ := (P_14.symmetric_iff Q).mp hreg
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have : IsStablyFiniteRing Qᵐᵒᵖ :=
    FPFHullInvariant.isStablyFiniteRing_of_full_abelian hop he hab hfull
  have : IsStablyFiniteRing Q := (P_42.symmetric_iff Q).mpr (show IsStablyFiniteRing Qᵐᵒᵖ from inferInstance)
  obtain ⟨n, -, hn⟩ := FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hop he hab hfull
  have hn' (b : Q) (hb : IsNilpotent b) : b ^ n = 0 := by
    simpa using congrArg unop (hn (op b) (by obtain ⟨k, hk⟩ := hb; exact ⟨k, by simpa using congrArg op hk⟩))
  let F := f.comp (RingEquiv.opOp R).toRingHom
  have hclear := clearsLeft_multiplier hι h79
  refine ⟨{ B := Q, hom := F, supports := exists_central_support hι h79
            regular := hreg, lift_idem := ?_, clears := Or.inl ?_
            semisimple := semisimple_quotient_of_bound hreg hn' }, ?_⟩
  · intro e he hc
    obtain ⟨r, hr⟩ := center_idempotent_mem_range hι h79 he hc
    exact ⟨r.unop.unop, hr⟩
  · intro q
    obtain ⟨d, b, hd, hb⟩ := hclear q
    exact ⟨d.unop.unop, b.unop.unop, hd, hb⟩
  · intro r
    refine (isUnit_multiplierClass_iff hι inferInstance (op r)).trans ⟨?_, ?_⟩
    · intro h x hx
      exact op_injective (h (op x) (by simpa using congrArg op hx))
    · intro h x hx
      exact unop_injective (h x.unop (congrArg unop hx))

end DartLean.BilateralFPF
