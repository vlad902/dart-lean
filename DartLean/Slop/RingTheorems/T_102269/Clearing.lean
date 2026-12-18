module

public import DartLean.Slop.FPF.FPFOreHull
public import DartLean.Slop.FPF.FPFHullDimension

@[expose] public section

/-! # Clearing points of the hull of a left FPF ring by automorphisms

Let `E` be the injective hull of the left regular module of a left FPF ring `R`, let
`Q = End E / Δ` (with `Δ` the maps with essential kernel) and let `f : Rᵐᵒᵖ → Q` be the class
of right multiplication. This file provides three hull facts used for `T_102269`:

* `exists_unit_clearing`: any finite list of points of `E`, together with `1`, is sent into `R`
  by one automorphism of `E`. The finite trace on the span of the list and the trace assembly
  of `FPFHullUnitAssembly` give a unit class of the required shape.
* `exists_isUnit_add`: every `a ∈ Q` has `s ∈ R` with `a + f s` a unit. The coset is corrected
  at each simple quotient with `exists_unit_add` and patched over central selectors.
* `exists_unit_nonradical`: for an idempotent `P` of `End E` with nonzero central class `p`,
  some automorphism `F` sends `P 1` to an element `b` of `R` that is not in the Jacobson radical
  modulo the ideal `{a | f a * p = 0}`. The trace on `R + R · P 1` gives such a value for a
  non-invertible map, and a perturbation by a clearing automorphism makes it invertible.

All of this is in the left-module convention.
-/

namespace DartLean.FPFACCP

open MulOpposite FPFHullTrace FPFHullInvariant BilateralFPF

universe u

variable {R E : Type u} [Ring R] [AddCommGroup E] [Module R E]

local notation "A" => Module.End R E
local notation "Q" => (A ⧸ QCNonIBN.singularIdeal R E)
local notation "π" => Ideal.Quotient.mk (QCNonIBN.singularIdeal R E)

variable {ι : R →ₗ[R] E} (hι : IsInjectiveHull ι)
include hι

/-- An endomorphism of the hull whose class is a unit is a unit. -/
theorem isUnit_of_isUnit_class {G : A} (h : IsUnit (π G)) : IsUnit G :=
  (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
    (fun y hy => by
      rw [← InjectiveEndQuotient.singular_eq_jacobson hι.injective_module]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hy)).mpr h

/-- Right multipliers preserve the copy of the ring. -/
theorem multiplier_mem_range (y : Rᵐᵒᵖ) {x : E} (hx : x ∈ LinearMap.range ι) :
    multiplier hι y x ∈ LinearMap.range ι := by
  obtain ⟨r, rfl⟩ := hx
  exact ⟨_, (multiplier_apply hι y r).symm⟩

/-- A simultaneous trace with exact values: the trace maps send the values at `1` of the
listed endomorphisms into the ring, and `1` is a combination of the classes with
multiplier coefficients. -/
theorem exists_exact_trace (h79 : P_79.left R) {J : Type*} [Fintype J] (L : J → A) :
    ∃ (n : ℕ) (g : Fin n → A) (c : Fin n → Option J → R),
      (∀ i j, g i (L j (ι 1)) ∈ LinearMap.range ι) ∧ (∀ i, g i (ι 1) ∈ LinearMap.range ι) ∧
      (∑ i, ∑ j, π (g i * j.elim 1 L) * multiplierClass hι (op (c i j))) = 1 := by
  classical
  let L' (j : Option J) : A := j.elim 1 L
  let z (j : Option J) : E := L' j (ι 1)
  let N := Submodule.span R (Set.range z)
  have hz (j : Option J) : z j ∈ N := Submodule.subset_span ⟨j, rfl⟩
  have hN : LinearMap.range ι ≤ N := by
    rintro _ ⟨r, rfl⟩
    simpa [z, L', ← map_smul, smul_eq_mul] using N.smul_mem r (hz none)
  let : Module.Finite R N := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range z))
  obtain ⟨n, g, v, hg, hv⟩ := exists_trace hι h79 N hN
  have hcoeff (i : Fin n) : ∃ c : Option J → R, ∑ j, c j • z j = v i := by
    have hi : (v i : E) ∈ (Fintype.linearCombination R z).range := by
      rw [Fintype.range_linearCombination]
      exact (v i).property
    obtain ⟨c, hc⟩ := hi
    exact ⟨c, hc⟩
  choose c hc using hcoeff
  refine ⟨n, g, c, fun i j => hg i _ (hz (some j)), fun i => hg i _ (hz none), ?_⟩
  change (∑ i, ∑ j, π (g i * L' j) * π (multiplier hι (op (c i j)))) = 1
  simp_rw [← map_mul, ← map_sum]
  rw [← map_one π]
  apply eq_class_of_agree hι
  intro x
  change (∑ i, ∑ j, g i * L' j * multiplier hι (op (c i j))) (ι x) = ι x
  have h_at_one : (∑ i, ∑ j, g i * L' j * multiplier hι (op (c i j))) (ι 1) = ι 1 := by
    calc
      _ = ∑ i, g i (∑ j, c i j • z j) := by
        simp only [LinearMap.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change g i (L' j (multiplier hι (op (c i j)) (ι 1))) = g i (c i j • z j)
        rw [multiplier_apply, unop_op, one_mul]
        change g i (L' j (ι (c i j))) = g i (c i j • L' j (ι 1))
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
      _ = _ := by simp_rw [hc]; exact hv
  have hx : ι x = x • ι 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hx, map_smul, h_at_one]

/-- **Simultaneous clearing.** One automorphism of the hull sends `1` and any finite list of
points of the hull into the ring. -/
theorem exists_unit_clearing (h79 : P_79.left R) {m : ℕ} (v : Fin m → E) :
    ∃ G : A, IsUnit G ∧ G (ι 1) ∈ LinearMap.range ι ∧ ∀ k, G (v k) ∈ LinearMap.range ι := by
  classical
  let f := multiplierClass hι
  obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
  have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
    (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  let ε : Q := e.unop
  have hε : IsIdempotentElem ε := congrArg unop he.eq
  have hDop : P_12 (idemOp hε).Corner := P_12_corner_of_isAbelianIdem hreg he hab
  have hD : P_12 hε.Corner := (P_12.symmetric_iff _).mpr
    (P_12.well_defined (opCornerEquiv' hε (idemOp hε)).symm hDop)
  obtain ⟨m', a, b, hs⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  have hs' : ∑ i, (b i).unop * ε * (a i).unop = 1 := by
    have H := congrArg ((opAddEquiv : Q ≃+ Qᵐᵒᵖ).symm) hs
    rw [map_sum] at H
    change ∑ i, (b i).unop * (ε * (a i).unop) = 1 at H
    simpa only [mul_assoc] using H
  obtain ⟨k, H, hH⟩ := exists_trace_assembly_of_support
    (exists_central_support hι h79) f.range
    (fun c hc hcc => center_idempotent_mem_range hι h79 hc hcc)
    hε hD (fun i => (b i).unop) (fun i => (a i).unop) hs'
  choose Ht hHt using fun j => Ideal.Quotient.mk_surjective (H j)
  choose F hF using fun l => hι.injective_module.out ι hι.injective_map
    (LinearMap.toSpanSingleton R E (v l))
  have hF1 (l : Fin m) : F l (ι 1) = v l := by simpa using hF l 1
  let L : Fin k × Option (Fin m) → A := fun jl => jl.2.elim (Ht jl.1) (fun l => Ht jl.1 * F l)
  obtain ⟨n, g, c, hgL, -, hsum⟩ := exists_exact_trace hι h79 L
  have hgen : ∃ w : Fin n → Q, ∑ i, π (g i) * w i = 1 := by
    refine ⟨fun i => ∑ j : Option (Fin k × Option (Fin m)),
      π (j.elim 1 L) * f (op (c i j)), ?_⟩
    simpa only [Finset.mul_sum, map_mul, mul_assoc] using hsum
  obtain ⟨t, i, j, c, hu⟩ := hH (fun i => π (g i)) hgen
  choose c' hc' using fun l => (c l).property
  let G : A := ∑ l, multiplier hι (c' l) * g (i l) * Ht (j l)
  have hG : π G = ∑ l, (c l : Q) * π (g (i l)) * H (j l) := by
    simp only [G, map_sum, map_mul, hHt]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc' l]
    rfl
  refine ⟨G, isUnit_of_isUnit_class hι (hG ▸ hu), ?_, fun l0 => ?_⟩
  · simp only [G, LinearMap.sum_apply, mul_apply_eq_comp]
    exact Submodule.sum_mem _ fun l _ => multiplier_mem_range hι _ (hgL (i l) (j l, none))
  · simp only [G, LinearMap.sum_apply, mul_apply_eq_comp]
    refine Submodule.sum_mem _ fun l _ => multiplier_mem_range hι _ ?_
    have := hgL (i l) (j l, some l0)
    simpa [L, hF1] using this

/-- The hull of the left FPF ring with quotient `Qᵐᵒᵖ`, as an `OreHull`. -/
noncomputable def hullOre (h79 : P_79.left R) : OreHull R where
  B := Qᵐᵒᵖ
  hom := (multiplierClass hι).op.comp (RingEquiv.opOp R).toRingHom
  supports := HasCentralSupports.mulOpposite (exists_central_support hι h79)
  regular := (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
  lift_idem := by
    intro e he hc
    obtain ⟨r, hr⟩ := center_idempotent_mem_range hι h79 (congrArg unop he.eq)
      (MulOpposite.unop_mem_center_iff.mpr hc)
    exact ⟨r.unop, unop_injective hr⟩
  clears := Or.inr fun q => by
    obtain ⟨d, b, hd, hb⟩ := clearsLeft_multiplier hι h79 q.unop
    exact ⟨d.unop, b.unop, isUnit_op.mpr hd, unop_injective hb⟩
  semisimple := by
    have hreg : IsVonNeumannRegular Qᵐᵒᵖ :=
      (P_14.symmetric_iff Q).mp (InjectiveEndQuotient.regular hι.injective_module)
    obtain ⟨e, he, hab, hfull⟩ := exists_full_abelianIdem hι h79
    obtain ⟨n, -, hn⟩ := FPFHullInvariant.exists_pow_eq_zero_of_full_abelian hreg he hab hfull
    exact semisimple_quotient_of_bound hreg hn

theorem hullOre_hom (h79 : P_79.left R) (r : R) :
    (hullOre hι h79).hom r = op (multiplierClass hι (op r)) := rfl

/-- The hull map clears on the right. -/
theorem clearsRight_hullOre (h79 : P_79.left R) : ClearsRight (hullOre hι h79).hom := by
  intro q
  obtain ⟨d, b, hd, hb⟩ := clearsLeft_multiplier hι h79 (unop q)
  exact ⟨d.unop, b.unop, isUnit_op.mpr hd, unop_injective hb⟩

/-- **Perturbation by the ring.** Every class in the hull quotient becomes a unit after adding
the class of a suitable right multiplier. -/
theorem exists_isUnit_add (h79 : P_79.left R) (a : Q) :
    ∃ s : R, IsUnit (a + multiplierClass hι (op s)) := by
  let H := hullOre hι h79
  let a' : H.B := (op a : Qᵐᵒᵖ)
  have hloc (I : TwoSidedIdeal H.B) (hI : IsCoatom I) : ∃ e r, IsIdempotentElem e ∧
      e ∈ Set.center H.B ∧ e ∉ I ∧ True ∧ ∀ J : TwoSidedIdeal H.B, IsCoatom J → e ∉ J →
        IsUnit (J.ringCon.mk' a' + H.stalk J r) := by
    let : IsSimpleRing I.ringCon.Quotient :=
      TwoSidedIdeal.isSimpleRing_ringCon_quotient_of_isCoatom hI
    let : IsSemisimpleRing I.ringCon.Quotient := H.semisimple I hI
    let g := H.stalk I
    obtain ⟨d, b, hd, hb⟩ := clearsRight_hullOre hι h79 a'
    have hgd : IsUnit (g d) := hd.map I.ringCon.mk'
    have hgb : I.ringCon.mk' a' * g d = g b := by
      change I.ringCon.mk' a' * I.ringCon.mk' (H.hom d) = I.ringCon.mk' (H.hom b)
      rw [← map_mul, hb]
    obtain ⟨c, hc, hcu⟩ := exists_unit_add g (H.stalk_clears I) (Submodule.span R {d})
      (fun x hx => hgd.mul_right_inj.mp (by
        rw [mul_zero]; exact hx d (Submodule.mem_span_singleton_self d))) b
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have hs : IsUnit (I.ringCon.mk' a' + g s) := by
      refine (IsUnit.mul_right_iff hgd).mp ?_
      rw [add_mul, hgb, ← map_mul, ← map_add]
      exact hcu
    have hs' : IsUnit (I.ringCon.mk' (a' + H.hom s)) := by
      rw [map_add]; exact hs
    obtain ⟨e, he, hec, heI, hcut⟩ := H.unit_cut hI hs'
    exact ⟨e, s, he, hec, heI, trivial, fun J hJ heJ => by
      have := hcut J hJ heJ
      rw [map_add] at this
      exact this⟩
  obtain ⟨r, -, hr⟩ := H.patch (fun _ => True) ⟨0, trivial⟩ (fun _ _ _ _ _ _ _ => trivial)
    (fun I x => IsUnit (I.ringCon.mk' a' + x)) hloc
  have hu : IsUnit (a' + H.hom r) :=
    H.isUnit_of_stalk_units _ fun I hI => by
      rw [map_add]; exact hr I hI
  exact ⟨r, isUnit_op.mp hu⟩

/-- The ideal of elements whose multiplier class vanishes on a central class `p`. -/
def annIdeal (p : Q) (hc : p ∈ Set.center Q) : Ideal R where
  carrier := {a | multiplierClass hι (op a) * p = 0}
  add_mem' {a b} ha hb := by
    change multiplierClass hι (op (a + b)) * p = 0
    rw [op_add, map_add, add_mul, ha, hb, add_zero]
  zero_mem' := by
    change multiplierClass hι (op 0) * p = 0
    rw [op_zero, map_zero, zero_mul]
  smul_mem' r a ha := by
    change multiplierClass hι (op (r * a)) * p = 0
    rw [op_mul, map_mul, mul_assoc, Semigroup.mem_center_iff.mp hc, ← mul_assoc,
      show multiplierClass hι (op a) * p = 0 from ha, zero_mul]

theorem mem_annIdeal {p : Q} (hc : p ∈ Set.center Q) {a : R} :
    a ∈ annIdeal hι p hc ↔ multiplierClass hι (op a) * p = 0 := Iff.rfl

instance (p : Q) (hc : p ∈ Set.center Q) : (annIdeal hι p hc).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    rw [mem_annIdeal] at ha ⊢
    rw [op_mul, map_mul, mul_assoc, ha, mul_zero]

/-- An element outside the Jacobson radical modulo `annIdeal` gives a coset of `1` with no
left inverse at `p`. -/
theorem exists_noninvertible {p : Q} (hc : p ∈ Set.center Q) {b : R}
    (hb : b ∉ (annIdeal hι p hc).jacobson) :
    ∃ y : R, ∀ z : R, multiplierClass hι (op (z * (1 + y * b))) * p ≠ p := by
  rw [Ideal.mem_jacobson_iff] at hb
  push Not at hb
  obtain ⟨y, hy⟩ := hb
  refine ⟨y, fun z hz => hy z ?_⟩
  rw [mem_annIdeal, show z * y * b + z - 1 = z * (1 + y * b) - 1 by noncomm_ring, op_sub,
    map_sub, sub_mul, hz, op_one, map_one, one_mul, sub_self]

/-- **Clearing a projection value outside the radical.** For an idempotent of the hull
endomorphism ring with nonzero central class `p`, some automorphism sends its value at `1` to
an element `b` of the ring such that `1 + y b` has no left inverse at `p` for a suitable `y`. -/
theorem exists_unit_nonradical (h79 : P_79.left R) {P : A} (hP : IsIdempotentElem P)
    (hc : π P ∈ Set.center Q) (h0 : π P ≠ 0) :
    ∃ (F : A) (b y : R), IsUnit F ∧ F (P (ι 1)) = ι b ∧
      ∀ z : R, multiplierClass hι (op (z * (1 + y * b))) * π P ≠ π P := by
  classical
  have hpp : π P * π P = π P := by rw [← map_mul, hP.eq]
  have hcomm (q : Q) : q * π P = π P * q := Semigroup.mem_center_iff.mp hc q
  have hJ : (annIdeal hι (π P) hc).jacobson ≠ ⊤ := by
    intro h
    apply h0
    have h1 : (1 : R) ∈ annIdeal hι (π P) hc := (Ideal.jacobson_eq_top_iff.mp h) ▸ Submodule.mem_top
    simpa [mem_annIdeal] using h1
  suffices hb : ∃ (F : A) (b : R), IsUnit F ∧ F (P (ι 1)) = ι b ∧
      b ∉ (annIdeal hι (π P) hc).jacobson by
    obtain ⟨F, b, hF, hFb, hb⟩ := hb
    obtain ⟨y, hy⟩ := exists_noninvertible hι hc hb
    exact ⟨F, b, y, hF, hFb, hy⟩
  obtain ⟨n, g, c, hgL, -, hsum⟩ := exists_exact_trace hι h79 (fun _ : Unit => P)
  choose bk hbk using fun i => hgL i ()
  have hcls (i : Fin n) : π (g i) * π P = multiplierClass hι (op (bk i)) := by
    rw [← map_mul]
    exact eq_multiplierClass_of_apply hι (by rw [mul_apply_eq_comp]; exact (hbk i).symm)
  have hterm (i : Fin n) (j : Option Unit) :
      π (g i * j.elim 1 (fun _ => P)) * multiplierClass hι (op (c i j)) * π P =
        multiplierClass hι (op (c i j * bk i)) := by
    rw [op_mul, map_mul]
    cases j with
    | none =>
      change π (g i * 1) * _ * π P = _
      rw [mul_one, mul_assoc, hcomm (multiplierClass hι (op (c i none))), ← mul_assoc, hcls,
        map_mul]
    | some _ =>
      change π (g i * P) * _ * π P = _
      rw [map_mul, mul_assoc (π (g i) * π P), hcomm (multiplierClass hι (op (c i _))), ← mul_assoc,
        mul_assoc (π (g i)), hpp, hcls, map_mul]
  let cc := ∑ i, ∑ j, c i j * bk i
  have hcc : multiplierClass hι (op cc) = π P := by
    have h := congrArg (· * π P) hsum
    simp only [one_mul, Finset.sum_mul] at h
    rw [← h, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j]
    simp only [cc, ← opAddEquiv_apply, map_sum]
  have hcc1 : cc - 1 ∈ annIdeal hι (π P) hc := by
    rw [mem_annIdeal, op_sub, map_sub, sub_mul, hcc, hpp, op_one, map_one, one_mul, sub_self]
  obtain ⟨i0, hi0⟩ : ∃ i, bk i ∉ (annIdeal hι (π P) hc).jacobson := by
    by_contra! hall
    apply hJ
    refine (Ideal.eq_top_iff_one _).mpr ?_
    have hccJ : cc ∈ (annIdeal hι (π P) hc).jacobson :=
      Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hall i)
    simpa using Submodule.sub_mem _ hccJ (Ideal.le_jacobson hcc1)
  obtain ⟨U, hU, -, hUv⟩ := exists_unit_clearing hι h79 ![P (ι 1)]
  obtain ⟨u, hu⟩ := hUv 0
  change ι u = U (P (ι 1)) at hu
  by_cases hrad : u ∈ (annIdeal hι (π P) hc).jacobson
  · have hUc : IsUnit (π U) := hU.map π
    obtain ⟨V, hV⟩ := hUc
    obtain ⟨s, hs⟩ := exists_isUnit_add hι h79 (π (g i0) * ↑V⁻¹)
    let F := g i0 + multiplier hι (op s) * U
    have hFc : π F = (π (g i0) * ↑V⁻¹ + multiplierClass hι (op s)) * ↑V := by
      rw [add_mul, mul_assoc, Units.inv_mul, mul_one, hV]
      simp only [F, map_add, map_mul]
      rfl
    refine ⟨F, bk i0 + u * s, isUnit_of_isUnit_class hι (hFc ▸ hs.mul V.isUnit), ?_, ?_⟩
    · simp only [F, LinearMap.add_apply, mul_apply_eq_comp, ← hbk, ← hu, multiplier_apply,
        unop_op, map_add]
    · intro hb
      apply hi0
      have hus : u * s ∈ (annIdeal hι (π P) hc).jacobson := Ideal.mul_mem_right _ _ hrad
      simpa using Submodule.sub_mem _ hb hus
  · exact ⟨U, u, hU, hu.symm, hrad⟩

end DartLean.FPFACCP
