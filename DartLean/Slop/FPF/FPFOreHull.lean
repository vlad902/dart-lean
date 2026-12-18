module

public import DartLean.Slop.Localization.SimpleArtinianOrders
public import DartLean.Slop.FPF.FPFExchangeOre
public import DartLean.Slop.FPF.FPFHullMatrix
public import DartLean.Slop.FPF.FPFHullUnitAssembly
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # The hull of a one-sided FPF ring and patching over its simple quotients

* `OreHull R`: a regular ring `B` with a map `R →+* B` that clears on one side, lifts central
  idempotents, and has semisimple simple quotients.
* `exists_leftHull`, `exists_rightHull_ker`, `exists_rightHull`: the endomorphism ring of the
  injective hull modulo its radical is such a hull. It detects zero annihilators on one side. For a
  right FPF ring its kernel is the right singular ideal.
* `OreHull.patch`: patching of local witnesses over the central idempotents of the hull;
  `OreHull.patch_bilateral` does it for two hulls at once.
* `CrossedFPFOre.stalkOrder`: a simple quotient of a left-clearing hull is a left order. -/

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

theorem semisimple_quotient_of_bound {B : Type*} [Ring B]
    (hreg : IsVonNeumannRegular B) {n : ℕ} (hbound : ∀ b : B, IsNilpotent b → b ^ n = 0)
    (I : TwoSidedIdeal B) (hI : IsCoatom I) : IsSemisimpleRing I.ringCon.Quotient := by
  let Q := I.ringCon.Quotient
  let π := I.ringCon.mk'
  have : IsSimpleRing Q := TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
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

theorem clearsLeft_multiplier {E : Type u} [AddCommGroup E] [Module R E]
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

theorem isUnit_multiplierClass_iff {E : Type u} [AddCommGroup E] [Module R E]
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

/-- A multiplier has essential kernel iff the multiplying element is singular. -/
private theorem multiplier_mem_singularIdeal_iff {S E : Type u} [Ring S] [AddCommGroup E]
    [Module S E] {ι : S →ₗ[S] E} (hι : IsInjectiveHull ι) (s : S) :
    FPFHullTrace.multiplier hι (op s) ∈ QCNonIBN.singularIdeal S E ↔
      IsEssential (leftAnnihilator ({s} : Set S)) := by
  rw [QCNonIBN.mem_singularIdeal]
  constructor
  · intro h
    have hc := essential_comap ι h
    convert hc using 1
    ext x
    rw [mem_leftAnnihilator_singleton, Submodule.mem_comap, LinearMap.mem_ker,
      FPFHullTrace.multiplier_apply, unop_op, map_eq_zero_iff ι hι.injective_map]
  · intro h
    have hr := TauCeti.isEssential_iff_forall_exists_smul.mp hι.essential_range.to_tc
    have hL := TauCeti.isEssential_iff_forall_exists_smul.mp h.to_tc
    apply isEssential_of_forall_exists_smul
    intro y hy
    obtain ⟨a, ⟨x, hx⟩, ha⟩ := hr y hy
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact ha (by rw [← hx, map_zero])
    obtain ⟨b, hb, hb0⟩ := hL x hx0
    refine ⟨b * a, ?_, ?_⟩
    · rw [mul_smul, ← hx, ← map_smul]
      exact fun h0 => hb0 (hι.injective_map (h0.trans (map_zero ι).symm))
    · rw [LinearMap.mem_ker, mul_smul, ← hx, ← map_smul, FPFHullTrace.multiplier_apply, unop_op,
        mem_leftAnnihilator_singleton.mp hb, map_zero]

/-- **The right hull with its kernel.** The hull of a right FPF ring clears on the left, detects
zero right annihilators, and has kernel the right singular ideal. -/
theorem exists_rightHull_ker (h79 : P_79.right R) :
    ∃ H : OreHull R, ClearsLeft H.hom ∧ (∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0) ∧
      ∀ r : R, H.hom r = 0 ↔ op r ∈ singularIdeal Rᵐᵒᵖ := by
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := Rᵐᵒᵖ) Rᵐᵒᵖ
  let Q := Module.End Rᵐᵒᵖ E ⧸ QCNonIBN.singularIdeal Rᵐᵒᵖ E
  let f := multiplierClass hι
  have hreg := InjectiveEndQuotient.regular hι.injective_module
  have hop : IsVonNeumannRegular Qᵐᵒᵖ := (P_14.symmetric_iff Q).mp hreg
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have : IsStablyFiniteRing Qᵐᵒᵖ :=
    FPFHullInvariant.isStablyFiniteRing_of_full_abelian hop he hab hfull
  have : IsStablyFiniteRing Q :=
    (P_42.symmetric_iff Q).mpr (show IsStablyFiniteRing Qᵐᵒᵖ from inferInstance)
  obtain ⟨n, -, hn⟩ := FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hop he hab hfull
  have hn' (b : Q) (hb : IsNilpotent b) : b ^ n = 0 := by
    simpa using congrArg unop (hn (op b) (by
      obtain ⟨k, hk⟩ := hb
      exact ⟨k, by simpa using congrArg op hk⟩))
  let F := f.comp (RingEquiv.opOp R).toRingHom
  have hclear := clearsLeft_multiplier hι h79
  have hcl : ClearsLeft F := by
    intro q
    obtain ⟨d, b, hd, hb⟩ := hclear q
    exact ⟨d.unop.unop, b.unop.unop, hd, hb⟩
  refine ⟨{ B := Q, hom := F, supports := exists_central_support hι h79
            regular := hreg, lift_idem := ?_, clears := Or.inl hcl
            semisimple := semisimple_quotient_of_bound hreg hn' }, hcl, ?_, ?_⟩
  · intro e he hc
    obtain ⟨r, hr⟩ := center_idempotent_mem_range hι h79 he hc
    exact ⟨r.unop.unop, hr⟩
  · intro r
    refine (isUnit_multiplierClass_iff hι inferInstance (op r)).trans ⟨?_, ?_⟩
    · intro h x hx
      exact op_injective (h (op x) (by simpa using congrArg op hx))
    · intro h x hx
      exact unop_injective (h x.unop (congrArg unop hx))
  · intro r
    change Ideal.Quotient.mk _ (multiplier hι (op (op r))) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, multiplier_mem_singularIdeal_iff, mem_singularIdeal]

/-- The hull of a right FPF ring detects injectivity of left multiplication on the right regular
module. -/
theorem exists_rightHull (h79 : P_79.right R) :
    ∃ H : OreHull R, ∀ r : R, IsUnit (H.hom r) ↔ ∀ x : R, r * x = 0 → x = 0 := by
  obtain ⟨H, -, hH, -⟩ := exists_rightHull_ker h79
  exact ⟨H, hH⟩

namespace OreHull

variable (H : OreHull R)

/-- The map from the original ring to a simple quotient of the hull. -/
def stalk (I : TwoSidedIdeal H.B) : R →+* I.ringCon.Quotient :=
  I.ringCon.mk'.comp H.hom

theorem stalk_clears (I : TwoSidedIdeal H.B) :
    ClearsLeft (H.stalk I) ∨ ClearsRight (H.stalk I) := by
  rcases H.clears with h | h
  · exact Or.inl fun x => by
      obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
      obtain ⟨d, b, hu, hb⟩ := h y
      exact ⟨d, b, hu.map I.ringCon.mk', by
        simp only [stalk, RingHom.comp_apply, ← map_mul, hb]⟩
  · exact Or.inr fun x => by
      obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
      obtain ⟨d, b, hu, hb⟩ := h y
      exact ⟨d, b, hu.map I.ringCon.mk', by
        simp only [stalk, RingHom.comp_apply, ← map_mul, hb]⟩

theorem eq_zero_or_one_of_coatom {I : TwoSidedIdeal H.B} (hI : IsCoatom I)
    {e : H.B} (he : IsIdempotentElem e) (hec : e ∈ Set.center H.B) :
    I.ringCon.mk' e = 0 ∨ I.ringCon.mk' e = 1 := by
  let : IsSimpleRing I.ringCon.Quotient :=
    TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
  apply eq_zero_or_one_of_central_idem (he.map I.ringCon.mk')
  apply Semigroup.mem_center_iff.mpr
  intro x
  obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective x
  simpa only [map_mul] using congrArg I.ringCon.mk' (Semigroup.mem_center_iff.mp hec x)

private theorem eq_zero_iff {B : Type*} [Ring B] (I : TwoSidedIdeal B) (x : B) :
    I.ringCon.mk' x = 0 ↔ x ∈ I := by
  rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']

theorem unit_cut {I : TwoSidedIdeal H.B} (hI : IsCoatom I) {a : H.B}
    (h : IsUnit (I.ringCon.mk' a)) :
    ∃ e : H.B, IsIdempotentElem e ∧ e ∈ Set.center H.B ∧ e ∉ I ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → IsUnit (J.ringCon.mk' a) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := I.ringCon.mk'_surjective (↑u⁻¹)
  have hab : a * b - 1 ∈ I := (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.mul_inv, sub_self])
  have hba : b * a - 1 ∈ I := (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, hb, ← hu, Units.inv_mul, sub_self])
  obtain ⟨c, hc, hcc, hc0, hcI⟩ := exists_central_cut_of_mem_twoSidedIdeal H.supports hab
  obtain ⟨d, hd, hdc, hd0, hdI⟩ := exists_central_cut_of_mem_twoSidedIdeal H.supports hba
  have hcd : Commute c d := (Semigroup.mem_center_iff.mp hdc c)
  have h1cd : 1 - c * d ∈ I := by
    rw [show 1 - c * d = (1 - c) + c * (1 - d) by noncomm_ring]
    exact I.add_mem hcI (I.mul_mem_left _ _ hdI)
  refine ⟨c * d, IsIdempotentElem.mul_of_commute hcd hc hd, (Subring.center _).mul_mem hcc hdc, ?_, ?_⟩
  · intro heI
    exact hI.1 (I.eq_top (by simpa using I.add_mem h1cd heI))
  · intro J hJ heJ
    have h1 := (H.eq_zero_or_one_of_coatom hJ (IsIdempotentElem.mul_of_commute hcd hc hd)
      ((Subring.center _).mul_mem hcc hdc)).resolve_left (fun hzero => heJ ((eq_zero_iff J _).mp hzero))
    have hL : c * d * (a * b - 1) = 0 := by
      rw [hcd.eq, mul_assoc, hc0, mul_zero]
    have hR : c * d * (b * a - 1) = 0 := by rw [mul_assoc, hd0, mul_zero]
    have hL' := congrArg J.ringCon.mk' hL
    have hR' := congrArg J.ringCon.mk' hR
    rw [map_mul, h1, one_mul, map_sub, map_mul, map_one, map_zero, sub_eq_zero] at hL' hR'
    exact isUnit_iff_exists.mpr ⟨J.ringCon.mk' b, hL', hR'⟩

/-- Patch local witnesses using lifts of central selectors. The auxiliary condition is
preserved by switching between witnesses on a lifted selector. -/
theorem patch (P : R → Prop) (hP : ∃ r, P r)
    (hswitch : ∀ (t a b : R), IsIdempotentElem (H.hom t) → H.hom t ∈ Set.center H.B →
      P a → P b → P (t * a + (1 - t) * b))
    (Q : ∀ I : TwoSidedIdeal H.B, I.ringCon.Quotient → Prop)
    (hloc : ∀ I : TwoSidedIdeal H.B, IsCoatom I → ∃ e r, IsIdempotentElem e ∧
      e ∈ Set.center H.B ∧ e ∉ I ∧ P r ∧
      ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → Q J (H.stalk J r)) :
    ∃ r, P r ∧ ∀ I : TwoSidedIdeal H.B, IsCoatom I → Q I (H.stalk I r) := by
  let Good (e : H.B) := IsIdempotentElem e ∧ e ∈ Set.center H.B ∧
    ∃ r, P r ∧ ∀ I : TwoSidedIdeal H.B, IsCoatom I → e ∉ I → Q I (H.stalk I r)
  have hzero : Good 0 := by
    obtain ⟨r, hr⟩ := hP
    exact ⟨IsIdempotentElem.zero, (Subring.center H.B).zero_mem, r, hr,
      fun I _ hx => (hx I.zero_mem).elim⟩
  have hjoin {e d : H.B} (he : Good e) (hd : Good d) :
      ∃ c : H.B, Good c ∧ c * e = e ∧ c * d = d := by
    obtain ⟨hei, hec, a, ha, hQa⟩ := he
    obtain ⟨hdi, hdc, b, hb, hQb⟩ := hd
    let c := e + (1 - e) * d
    have hde : d * e = e * d := Semigroup.mem_center_iff.mp hec d
    have hce : c * e = e := by
      dsimp [c]
      rw [add_mul, hei.eq, mul_assoc, hde, ← mul_assoc, sub_mul, one_mul, hei.eq, sub_self,
        zero_mul, add_zero]
    have hcd : c * d = d := by
      dsimp [c]
      rw [add_mul, mul_assoc, hdi.eq, sub_mul, one_mul]
      abel
    have hci : IsIdempotentElem c := by
      change c * (e + (1 - e) * d) = c
      rw [mul_add, hce, ← mul_assoc, mul_sub, mul_one, hce, sub_mul, hcd]
      dsimp [c]
      rw [sub_mul, one_mul]
    have hcc : c ∈ Set.center H.B := (Subring.center _).add_mem hec
      ((Subring.center _).mul_mem (one_sub_mem_center hec) hdc)
    obtain ⟨t, ht⟩ := H.lift_idem e hei hec
    refine ⟨c, ⟨hci, hcc, t * a + (1 - t) * b, hswitch _ _ _ (ht.symm ▸ hei)
      (ht.symm ▸ hec) ha hb, ?_⟩, hce, hcd⟩
    intro I hI hnot
    have hf : H.stalk I t = I.ringCon.mk' e := congrArg I.ringCon.mk' ht
    rcases H.eq_zero_or_one_of_coatom hI hei hec with h | h
    · have hnot' : d ∉ I := fun hdI => hnot (I.add_mem ((eq_zero_iff I _).mp h)
        (I.mul_mem_left _ _ hdI))
      simpa only [map_add, map_sub, map_one, map_mul, hf, h, zero_mul, sub_zero, one_mul,
        zero_add] using hQb I hI hnot'
    · let : IsSimpleRing I.ringCon.Quotient :=
        TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
      have hnot' : e ∉ I := fun heI => one_ne_zero (h.symm.trans ((eq_zero_iff I _).mpr heI))
      simpa only [map_add, map_sub, map_one, map_mul, hf, h, one_mul, sub_self, zero_mul,
        add_zero] using hQa I hI hnot'
  let J := TwoSidedIdeal.mk' {x : H.B | ∃ e, Good e ∧ e * x = x}
    ⟨0, hzero, zero_mul _⟩
    (by
      rintro x y ⟨e, he, hex⟩ ⟨d, hd, hdy⟩
      obtain ⟨c, hc, hce, hcd⟩ := hjoin he hd
      exact ⟨c, hc, by
        rw [mul_add, ← hex, ← hdy]
        simp only [← mul_assoc, hce, hcd]⟩)
    (by rintro x ⟨e, he, hex⟩; exact ⟨e, he, by rw [mul_neg, hex]⟩)
    (by
      rintro x y ⟨e, he, hey⟩
      exact ⟨e, he, by rw [← mul_assoc, ← Semigroup.mem_center_iff.mp he.2.1 x, mul_assoc, hey]⟩)
    (by rintro x y ⟨e, he, hex⟩; exact ⟨e, he, by rw [← mul_assoc, hex]⟩)
  have htop : J = ⊤ := by
    by_contra hn
    obtain ⟨I, hI, hle⟩ := TwoSidedIdeal.exists_le_coatom hn
    obtain ⟨e, r, hei, hec, hnot, hr, hQ⟩ := hloc I hI
    apply hnot
    apply hle
    dsimp only [J]
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨e, ⟨hei, hec, r, hr, hQ⟩, hei.eq⟩
  have h1 : (1 : H.B) ∈ J := htop ▸ TwoSidedIdeal.mem_top _
  dsimp only [J] at h1
  rw [TwoSidedIdeal.mem_mk'] at h1
  obtain ⟨e, he, h⟩ := h1
  obtain ⟨r, hr, hQr⟩ := he.2.2
  rw [mul_one] at h
  exact ⟨r, hr, fun I hI => hQr I hI (h ▸ fun h1 => hI.1 (I.eq_top h1))⟩

theorem eq_zero_of_mem_coatoms (a : H.B)
    (ha : ∀ I : TwoSidedIdeal H.B, IsCoatom I → a ∈ I) : a = 0 := by
  obtain ⟨e, he, hec, hea, heI⟩ := H.supports a
  by_contra hne
  let J := TwoSidedIdeal.span ({1 - e} : Set H.B)
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : H.B) ∈ J := htop ▸ TwoSidedIdeal.mem_top _
    obtain ⟨n, l, r, hs⟩ := TwoSidedSpan.exists_sum_of_mem_span h1
    have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have he0 : e = 0 := by
      conv_lhs => rw [← mul_one e, hs, Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [← mul_assoc, ← mul_assoc, ← Semigroup.mem_center_iff.mp hec (l i),
        mul_assoc (l i), hz, mul_zero, zero_mul]
    exact hne (by simpa [he0] using hea.symm)
  obtain ⟨I, hI, hle⟩ := TwoSidedIdeal.exists_le_coatom hJ
  have hem : e ∈ I := (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (ha I hI))) heI
  have hcom : 1 - e ∈ I := hle (TwoSidedIdeal.subset_span rfl)
  exact hI.1 (I.eq_top (by simpa using I.add_mem hcom hem))

/-- A unit in every simple quotient of a regular hull is a unit. -/
theorem isUnit_of_stalk_units (b : H.B)
    (h : ∀ I : TwoSidedIdeal H.B, IsCoatom I → IsUnit (I.ringCon.mk' b)) : IsUnit b := by
  obtain ⟨c, hc⟩ := H.regular b
  have hi {I : TwoSidedIdeal H.B} (hI : IsCoatom I) :
      I.ringCon.mk' b * I.ringCon.mk' c * I.ringCon.mk' b = I.ringCon.mk' b := by
    simpa only [map_mul] using congrArg I.ringCon.mk' hc.symm
  have hl := H.eq_zero_of_mem_coatoms (b * c - 1) (fun I hI => (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact (h I hI).mul_left_inj.mp ((hi (I := I) hI).trans (one_mul _).symm)))
  have hr := H.eq_zero_of_mem_coatoms (c * b - 1) (fun I hI => (eq_zero_iff I _).mp (by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact (h I hI).mul_right_inj.mp (by simpa only [mul_assoc, mul_one] using hi (I := I) hI)))
  exact isUnit_iff_exists.mpr ⟨c, sub_eq_zero.mp hl, sub_eq_zero.mp hr⟩

/-- A lifted central selector maps to zero or one in an order whenever the order kills the
kernel of the hull map. -/
theorem selector_of_ker_le {A : Type*} [Ring A] [IsSimpleRing A] (f : R →+* A)
    (hf : ClearsLeft f ∨ ClearsRight f) (hker : TwoSidedIdeal.ker H.hom ≤ TwoSidedIdeal.ker f)
    {t : R} (ht : IsIdempotentElem (H.hom t)) (htc : H.hom t ∈ Set.center H.B) :
    f t = 0 ∨ f t = 1 := by
  have heq {a b : R} (h : H.hom a = H.hom b) : f a = f b :=
    sub_eq_zero.mp (by
      rw [← map_sub, ← TwoSidedIdeal.mem_ker]
      exact hker ((TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, h, sub_self])))
  refine eq_zero_or_one_of_central_idem (show f t * f t = f t from
    (map_mul f t t).symm.trans (heq (by rw [map_mul, ht.eq]))) ?_
  apply mem_center_of_commutes f hf
  intro r
  exact (map_mul f t r).symm.trans ((heq (by
    simp only [map_mul, Semigroup.mem_center_iff.mp htc (H.hom r)])).trans (map_mul f r t))

/-- If an order kills the kernel of the hull, some simple quotient of the hull has kernel
contained in the kernel of the order. The proof patches the complementary selectors that
would exist if every simple quotient had an element surviving in the order. -/
private theorem exists_coatom_ker_le {A : Type*} [Ring A] [IsSimpleRing A] (f : R →+* A)
    (hf : ClearsLeft f ∨ ClearsRight f) (hker : TwoSidedIdeal.ker H.hom ≤ TwoSidedIdeal.ker f) :
    ∃ I : TwoSidedIdeal H.B, IsCoatom I ∧ TwoSidedIdeal.ker (H.stalk I) ≤ TwoSidedIdeal.ker f := by
  by_contra! h
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
      ∃ e r, IsIdempotentElem e ∧ e ∈ Set.center H.B ∧ e ∉ I ∧ f r = 0 ∧
        ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J → H.stalk J r = 1 := by
    obtain ⟨b, hb, hb'⟩ := not_le_iff_exists_mem_notMem.mp (h I hI)
    have hbI := (eq_zero_iff I _).mp ((TwoSidedIdeal.mem_ker (H.stalk I)).mp hb)
    obtain ⟨e, he, hec, heb, heI⟩ := H.supports (H.hom b)
    have heI' : e ∈ I := (TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hbI)) heI
    obtain ⟨t, ht⟩ := H.lift_idem e he hec
    have ht1 : f t = 1 := (H.selector_of_ker_le f hf hker
      (ht.symm ▸ he) (ht.symm ▸ hec)).resolve_left (fun ht0 => hb' (by
        have hzero : (t * b - b) ∈ TwoSidedIdeal.ker H.hom :=
          (TwoSidedIdeal.mem_ker _).mpr (by rw [map_sub, map_mul, ht, heb, sub_self])
        have heq := (TwoSidedIdeal.mem_ker _).mp (hker hzero)
        rw [map_sub, map_mul, ht0, zero_mul, zero_sub, neg_eq_zero] at heq
        exact (TwoSidedIdeal.mem_ker _).mpr heq))
    refine ⟨1 - e, 1 - t, he.one_sub, one_sub_mem_center hec, ?_, by simp [ht1], ?_⟩
    · intro he'
      exact hI.1 (I.eq_top (by simpa using I.add_mem he' heI'))
    · intro J hJ hnot
      have h := H.eq_zero_or_one_of_coatom hJ he.one_sub (one_sub_mem_center hec)
      change J.ringCon.mk' (H.hom (1 - t)) = 1
      rw [map_sub, map_one, ht]
      simpa only [map_sub, map_one] using h.resolve_left (fun hz => hnot ((eq_zero_iff J _).mp hz))
  obtain ⟨r, hr, h1⟩ := H.patch (fun r => f r = 0) ⟨0, map_zero _⟩
    (fun t a b _ _ ha hb => by simp [ha, hb]) (fun _ x => x = 1) hloc
  have heq : H.hom r = 1 := sub_eq_zero.mp (H.eq_zero_of_mem_coatoms _ (fun I hI =>
    (eq_zero_iff I _).mp (by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (h1 I hI))))
  have hz : r - 1 ∈ TwoSidedIdeal.ker H.hom := (TwoSidedIdeal.mem_ker _).mpr (by simp [heq])
  have := (TwoSidedIdeal.mem_ker _).mp (hker hz)
  simp [hr] at this

private theorem patch_units (C : Ideal R) (hc : ∀ I : TwoSidedIdeal H.B, IsCoatom I →
    ∃ c ∈ C, IsUnit (H.stalk I c)) : ∃ c ∈ C, IsUnit (H.hom c) := by
  obtain ⟨r, hr, hu⟩ := H.patch (fun r => r ∈ C) ⟨0, C.zero_mem⟩
    (fun t a b _ _ ha hb => C.add_mem (C.mul_mem_left t ha) (C.mul_mem_left (1 - t) hb))
    (fun _ x => IsUnit x) (by
      intro I hI
      obtain ⟨c, hc', hu⟩ := hc I hI
      obtain ⟨e, he, hec, heI, hU⟩ := H.unit_cut hI hu
      exact ⟨e, c, he, hec, heI, hc', hU⟩)
  exact ⟨r, hr, H.isUnit_of_stalk_units _ hu⟩

/-- Patch units in two hulls simultaneously. Corrections in the kernel of the opposite hull
preserve the units already obtained there. -/
theorem patch_bilateral (L : OreHull R) (C : Ideal R)
    (hH : ∀ I : TwoSidedIdeal H.B, IsCoatom I → ∃ c ∈ C, IsUnit (H.stalk I c))
    (hL : ∀ I : TwoSidedIdeal L.B, IsCoatom I → ∃ c ∈ C, IsUnit (L.stalk I c)) :
    ∃ c ∈ C, IsUnit (H.hom c) ∧ IsUnit (L.hom c) := by
  obtain ⟨b, hb, hbL⟩ := L.patch_units C hL
  let KH := TwoSidedIdeal.ker H.hom
  let KL := TwoSidedIdeal.ker L.hom
  have choose_at (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
      ∃ r ∈ C, IsUnit (L.hom r) ∧ IsUnit (H.stalk I r) := by
    let f := H.stalk I
    let : IsSimpleRing I.ringCon.Quotient :=
      TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
    let : IsSemisimpleRing I.ringCon.Quotient := H.semisimple I hI
    have hf := H.stalk_clears I
    by_cases h : KL ≤ TwoSidedIdeal.ker f
    · obtain ⟨J, hJ, hJle⟩ := L.exists_coatom_ker_le f hf h
      let g := L.stalk J
      let : IsSimpleRing J.ringCon.Quotient :=
        TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hJ
      let : IsSemisimpleRing J.ringCon.Quotient := L.semisimple J hJ
      have hg := L.stalk_clears J
      by_cases he : TwoSidedIdeal.ker f ≤ TwoSidedIdeal.ker g
      · have hk := le_antisymm he hJle
        have hz (x : R) : f x = 0 ↔ g x = 0 := by rw [← TwoSidedIdeal.mem_ker, hk, TwoSidedIdeal.mem_ker]
        have hgb : IsUnit (g b) := hbL.map J.ringCon.mk'
        refine ⟨b, hb, hbL, ?_⟩
        rw [isUnit_iff_regular_image f hf]
        simpa only [hz] using (isUnit_iff_regular_image g hg b).mp hgb
      · obtain ⟨a, ha, hau⟩ := hH I hI
        obtain ⟨z, hz, hzK, hzu⟩ := correct_at g hg C (hL J hJ) (TwoSidedIdeal.ker f) he a
        obtain ⟨e, hei, hec, heJ, hcut⟩ := L.unit_cut hJ hzu
        obtain ⟨t, ht⟩ := L.lift_idem e hei hec
        have hgt : g t = 1 := by
          simpa [g, stalk, ht] using (L.eq_zero_or_one_of_coatom hJ hei hec).resolve_left
            (fun h0 => heJ ((eq_zero_iff J _).mp h0))
        have hft : f t = 1 := by
          have hg0 : 1 - t ∈ TwoSidedIdeal.ker g := (TwoSidedIdeal.mem_ker g).mpr (by simp [hgt])
          have hf0 := (TwoSidedIdeal.mem_ker f).mp (hJle hg0)
          rw [map_sub, map_one, sub_eq_zero] at hf0
          exact hf0.symm
        let r := t * (a + z) + (1 - t) * b
        refine ⟨r, C.add_mem (C.mul_mem_left _ (C.add_mem ha hz)) (C.mul_mem_left _ hb),
          L.isUnit_of_stalk_units _ ?_, ?_⟩
        · intro K hK
          change IsUnit (L.stalk K r)
          have hKt : L.stalk K t = K.ringCon.mk' e := congrArg K.ringCon.mk' ht
          rcases L.eq_zero_or_one_of_coatom hK hei hec with h0 | h1
          · have hbb : IsUnit (L.stalk K b) := hbL.map K.ringCon.mk'
            simpa only [r, map_add, map_sub, map_mul, map_one, hKt, h0, zero_mul, sub_zero,
              one_mul, zero_add] using hbb
          · let : IsSimpleRing K.ringCon.Quotient :=
              TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hK
            have heK : e ∉ K := fun he' => one_ne_zero (h1.symm.trans ((eq_zero_iff K _).mpr he'))
            have hu' : IsUnit (L.stalk K (a + z)) := hcut K hK heK
            simpa only [r, map_add, map_sub, map_mul, map_one, hKt, h1, one_mul, sub_self, zero_mul,
              add_zero] using hu'
        · change IsUnit (f r)
          have hz0 := (TwoSidedIdeal.mem_ker _).mp hzK
          simpa only [r, map_add, map_sub, map_mul, map_one, hft, hz0, add_zero, one_mul,
            sub_self, zero_mul] using (show IsUnit (f a) from hau)
    · obtain ⟨z, hz, hzK, hzU⟩ := correct_at f hf C (hH I hI) KL h b
      exact ⟨b + z, C.add_mem hb hz, by simpa [map_add, (TwoSidedIdeal.mem_ker _).mp hzK] using hbL, hzU⟩
  let P (r : R) := r ∈ C ∧ ∀ I : TwoSidedIdeal L.B, IsCoatom I →
    KH ≤ TwoSidedIdeal.ker (L.stalk I) → IsUnit (L.stalk I r)
  have hs (t a b : R) (ht : IsIdempotentElem (H.hom t)) (htc : H.hom t ∈ Set.center H.B)
      (ha : P a) (hb : P b) : P (t * a + (1 - t) * b) := by
    refine ⟨C.add_mem (C.mul_mem_left _ ha.1) (C.mul_mem_left _ hb.1), ?_⟩
    intro I hI hker
    let : IsSimpleRing I.ringCon.Quotient :=
      TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
    rcases H.selector_of_ker_le (L.stalk I) (L.stalk_clears I) hker ht htc with h0 | h1
    · simpa only [map_add, map_mul, map_sub, map_one, h0, zero_mul, sub_zero, one_mul,
        zero_add] using hb.2 I hI hker
    · simpa only [map_add, map_mul, map_sub, map_one, h1, one_mul, sub_self, zero_mul,
        add_zero] using ha.2 I hI hker
  obtain ⟨c, hc, hcH⟩ := H.patch P ⟨b, hb, fun I _ _ => hbL.map I.ringCon.mk'⟩ hs
    (fun _ x => IsUnit x) (by
      intro I hI
      obtain ⟨a, ha, haL, haH⟩ := choose_at I hI
      obtain ⟨e, he, hec, heI, hcut⟩ := H.unit_cut hI haH
      exact ⟨e, a, he, hec, heI, ⟨ha, fun J _ _ => haL.map J.ringCon.mk'⟩, hcut⟩)
  let D := C ⊓ KH.asIdeal
  obtain ⟨z, hz, hzL⟩ := L.patch (fun z => z ∈ D) ⟨0, D.zero_mem⟩
    (fun t a b _ _ ha hb => D.add_mem (D.mul_mem_left _ ha) (D.mul_mem_left _ hb))
    (fun I x => IsUnit (L.stalk I c + x)) (by
      intro I hI
      let : IsSimpleRing I.ringCon.Quotient :=
        TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
      let : IsSemisimpleRing I.ringCon.Quotient := L.semisimple I hI
      have hloc : ∃ z ∈ D, IsUnit (L.stalk I (c + z)) := by
        by_cases h : KH ≤ TwoSidedIdeal.ker (L.stalk I)
        · exact ⟨0, D.zero_mem, by simpa using hc.2 I hI h⟩
        · obtain ⟨z, hz, hzK, hzu⟩ := correct_at (L.stalk I) (L.stalk_clears I) C (hL I hI) KH h c
          exact ⟨z, ⟨hz, hzK⟩, hzu⟩
      obtain ⟨z, hz, hzu⟩ := hloc
      obtain ⟨e, he, hec, heI, hcut⟩ := L.unit_cut hI hzu
      exact ⟨e, z, he, hec, heI, hz, fun J hJ heJ => by rw [← map_add]; exact hcut J hJ heJ⟩)
  refine ⟨c + z, C.add_mem hc.1 hz.1, ?_, L.isUnit_of_stalk_units _ ?_⟩
  · have hzH : H.hom z = 0 := (TwoSidedIdeal.mem_ker _).mp hz.2
    simpa [map_add, hzH] using H.isUnit_of_stalk_units _ hcH
  · intro I hI
    exact (map_add (L.stalk I) c z).symm ▸ hzL I hI

end OreHull

end DartLean.BilateralFPF

namespace DartLean.CrossedFPFOre

open BilateralFPF

variable {R : Type u} [Ring R]

variable (H : OreHull R)

/-- The left order at a simple quotient of a left-clearing hull. -/
noncomputable def stalkOrder (hcl : ClearsLeft H.hom) (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
    LeftOrder R :=
  letI : IsSimpleRing I.ringCon.Quotient :=
    TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
  letI : IsSemisimpleRing I.ringCon.Quotient := H.semisimple I hI
  { A := I.ringCon.Quotient
    f := H.stalk I
    clears := fun x => by
      obtain ⟨y, rfl⟩ := I.ringCon.mk'_surjective x
      obtain ⟨d, b, hu, hb⟩ := hcl y
      exact ⟨d, b, hu.map I.ringCon.mk', by
        simp only [OreHull.stalk, RingHom.comp_apply, ← map_mul, hb]⟩ }

theorem stalkOrder_f (hcl : ClearsLeft H.hom) (I : TwoSidedIdeal H.B) (hI : IsCoatom I) :
    (stalkOrder H hcl I hI).f = H.stalk I :=
  rfl

end DartLean.CrossedFPFOre
