module

public import DartLean.Slop.FPF.FPFDeltaStar
public import DartLean.Slop.FPF.FPFNoetherianSemiprime
public import DartLean.Slop.RingProperties.P_104.Meta
public import DartLean.Slop.Divisibility.PIRNIDecomposition
public import DartLean.Slop.RingProperties.P_31.Meta
public import DartLean.Slop.RingProperties.P_39.Meta
public import DartLean.Slop.RingProperties.P_67.Meta
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_100232
public import DartLean.Slop.RingTheorems.T_100282
public import DartLean.Slop.RingTheorems.T_100908
public import DartLean.Slop.RingTheorems.T_101304
public import DartLean.Slop.RingTheorems.T_157
public import DartLean.Slop.RingTheorems.T_458
public import DartLean.Slop.RingTheorems.T_101377
public import DartLean.Slop.RingTheorems.T_100559
public import DartLean.Slop.CSContinuous.CSOrthogonallyFinite
public import DartLean.Slop.RingTheorems.T_593
public import DartLean.Slop.RingTheorems.T_100382
public import DartLean.Slop.QuasiFrobenius.PFRing
public import DartLean.Slop.Duo.DuoINAnn

@[expose] public section

/-! # Faithful colons in semilocal distributive FPF rings

In a right distributive and right uniform ring, element right annihilators compare.
In the left FPF setting of finite left uniform dimension, the ordered colon of
two principal left ideals has zero right annihilator by Faticoni's embedding
theorem. A right-regular coefficient in that colon makes the sum principal, by
right Bézout and stable range one.
-/

namespace DartLean.DistributiveFPFColon

open MulOpposite DistributiveHelpers

universe u

variable {R : Type u} [Ring R]

/-- View the right annihilator of an element as a left ideal of the opposite ring. -/
def rightAnn (a : R) : Ideal Rᵐᵒᵖ := leftAnnihilator {op a}

theorem mem_rightAnn {a x : R} : op x ∈ rightAnn a ↔ a * x = 0 := by
  rw [rightAnn, mem_leftAnnihilator_singleton]
  exact ⟨fun h => congrArg unop h, fun h => unop_injective h⟩

/-- Uniformity and the distributive selector give comparable right annihilators. -/
theorem rightAnn_total (hd : P_104.right R) (hu : P_105.right R) (a b : R) :
    rightAnn a ≤ rightAnn b ∨ rightAnn b ≤ rightAnn a := by
  by_contra! h
  obtain ⟨x, hxa, hxb⟩ := IsConcreteLE.not_le_iff_exists.mp h.1
  obtain ⟨y, hyb, hya⟩ := IsConcreteLE.not_le_iff_exists.mp h.2
  obtain ⟨r, s, hrs, hr0⟩ := exists_mul_eq_mul_ne_zero_of_P_105_right hu
    (x := b * x.unop) (y := a * y.unop)
    (fun h => hxb (mem_rightAnn.mpr h)) (fun h => hya (mem_rightAnn.mpr h))
  have hr0' : b * (x.unop * r) ≠ 0 := by simpa only [mul_assoc] using hr0
  have hrs' : b * (x.unop * r) = a * (y.unop * s) := by simpa only [mul_assoc] using hrs
  obtain ⟨t, c, d, hc, hdt⟩ := exists_stephenson (R := Rᵐᵒᵖ) hd
    (op (x.unop * r)) (op (y.unop * s))
  have hc' : (x.unop * r) * t.unop = (y.unop * s) * c.unop := congrArg unop hc
  have hd' : (y.unop * s) * (1 - t.unop) = (x.unop * r) * d.unop := congrArg unop hdt
  have hxa' : a * x.unop = 0 := mem_rightAnn.mp hxa
  have hax : a * (x.unop * r) = 0 := by rw [← mul_assoc, hxa', zero_mul]
  have hyb' : b * y.unop = 0 := mem_rightAnn.mp hyb
  have hby : b * (y.unop * s) = 0 := by rw [← mul_assoc, hyb', zero_mul]
  have ht : (b * (x.unop * r)) * t.unop = 0 := by
    rw [mul_assoc, hc', ← mul_assoc, hby, zero_mul]
  have ht' : (b * (x.unop * r)) * (1 - t.unop) = 0 := by
    rw [hrs', mul_assoc, hd', ← mul_assoc, hax, zero_mul]
  rw [mul_sub, mul_one, ht, sub_zero] at ht'
  exact hr0' ht'

/-- The left ideal of coefficients `b` with `b * v ∈ R u`. -/
def colon (u v : R) : Ideal R :=
  Submodule.comap (LinearMap.mulRight R v) (Ideal.span {u})

theorem mem_colon {u v b : R} : b ∈ colon u v ↔ ∃ c : R, b * v = c * u := by
  change b * v ∈ Ideal.span {u} ↔ _
  exact Ideal.mem_span_singleton'.trans ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩,
    fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

private theorem embed_pair (hfpf : P_79.left R) (h85 : P_85.left R)
    {E : Type u} [AddCommGroup E] [Module R E] {ι : R →ₗ[R] E}
    (hhull : IsInjectiveHull ι) (d : E) :
    ∃ G : Submodule.span R ({ι 1, d} : Set E) →ₗ[R] R, Function.Injective G := by
  let M := Submodule.span R ({ι 1, d} : Set E)
  have hιM : ∀ a, ι a ∈ M := fun a =>
    Submodule.mem_span_pair.mpr ⟨a, 0, by rw [← map_smul, smul_eq_mul, mul_one, zero_smul, add_zero]⟩
  let j := ι.codRestrict M hιM
  have hj : Function.Injective j := fun _ _ h => hhull.injective_map (congrArg Subtype.val h)
  have hjess : IsEssential (LinearMap.range j) := by
    apply isEssential_of_forall_exists_smul
    intro x hx
    have hx0 : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨r, hrne, t, ht⟩ := exists_smul_mem_of_isEssentialIn
      (isEssentialIn_top_iff.mpr hhull.essential_range) (show x.val ∈ (⊤ : Submodule R E) by trivial) hx0
    exact ⟨r, fun h => hrne (congrArg Subtype.val h), t, Subtype.ext ht⟩
  have : Module.Finite R M := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.toFinite _))
  exact FPFDeltaStar.faticoni hfpf h85 hj hjess

/-- In a finite-dimensional left FPF ring the ordered colon has no nonzero common right
annihilator. -/
theorem colon_detects (hfpf : P_79.left R) (h85 : P_85.left R)
    {u v : R} (huv : rightAnn u ≤ rightAnn v) {w : R} (hw : w ≠ 0) :
    ∃ b ∈ colon u v, b * w ≠ 0 := by
  by_contra! hz
  let f : R × R →ₗ[R] R := (LinearMap.mulRight R u).coprod (LinearMap.mulRight R v)
  let g : R × R →ₗ[R] R := (LinearMap.mulRight R w).comp (LinearMap.snd R R R)
  have hf : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker g := by
    rintro ⟨a, b⟩ hab
    have hrel : a * u + b * v = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hab)
    have hmem : b ∈ colon u v := mem_colon.mpr ⟨-a, by
      simpa only [neg_mul] using eq_neg_of_add_eq_zero_right hrel⟩
    exact LinearMap.mem_ker.mpr (hz b hmem)
  let G := f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨g, hf⟩
  have hG (x : R × R) : G (f.rangeRestrict x) = g x :=
    LinearMap.equivOfSurjective_apply _ hf
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) R
  obtain ⟨F, hF⟩ := hhull.injective_module.out (LinearMap.range f).subtype Subtype.val_injective
    (ι ∘ₗ G)
  let d := F 1
  have hud : u • d = 0 := by
    have h := (hF (f.rangeRestrict (1, 0))).trans (congrArg ι (hG (1, 0)))
    simpa [f, g, d, ← map_smul, smul_eq_mul] using h
  have hvd : v • d = ι w := by
    have h := (hF (f.rangeRestrict (0, 1))).trans (congrArg ι (hG (0, 1)))
    simpa [f, g, d, ← map_smul, smul_eq_mul] using h
  obtain ⟨θ, hθ⟩ := embed_pair hfpf h85 hhull d
  let z : Submodule.span R ({ι 1, d} : Set E) := ⟨d, Submodule.subset_span (by simp)⟩
  have huz : u • z = 0 := Subtype.ext hud
  have hθu : u * θ z = 0 := by rw [← smul_eq_mul, ← map_smul, huz, map_zero]
  have hθv : v * θ z = 0 := mem_rightAnn.mp (huv (mem_rightAnn.mpr hθu))
  have hvz : v • z = 0 := hθ (by rw [map_smul, smul_eq_mul, hθv, map_zero])
  apply hw (hhull.injective_map _)
  rw [← hvd, map_zero]
  exact congrArg Subtype.val hvz

/-- A right-regular relation coefficient yields a cyclic pair of left ideals. -/
theorem principal_of_regular_colon (h27 : P_27 R) (hb : P_67.right R)
    (hu : P_105.right R) {u v b : R} (hcol : b ∈ colon u v)
    (hreg : ∀ x : R, b * x = 0 → x = 0) :
    ∃ z : R, Ideal.span {u} ⊔ Ideal.span {v} = Ideal.span {z} := by
  obtain ⟨c, hbc⟩ := mem_colon.mp hcol
  let : IsBezout Rᵐᵒᵖ := hb
  have hp : (Ideal.span ({op b, op c} : Set Rᵐᵒᵖ)).IsPrincipal :=
    IsBezout.isPrincipal_of_FG _ (Submodule.fg_span (Set.toFinite _))
  obtain ⟨⟨j, hj⟩⟩ := hp
  have hpq : Ideal.span {op b} ⊔ Ideal.span {op c} = Ideal.span {j} := by
    simpa only [← Submodule.span_union, Set.singleton_union] using hj
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp
    (hpq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self (op b)))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp
    (hpq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self (op c)))
  have hp' : j.unop * p.unop = b := congrArg unop hp
  have hq' : j.unop * q.unop = c := congrArg unop hq
  have hnotzero : p.unop ≠ 0 := by
    let := nontrivial_of_P_105_right hu
    intro hp0
    have hb0 : b = 0 := hp'.symm.trans (by rw [hp0, mul_zero])
    exact one_ne_zero (hreg 1 (by rw [hb0, zero_mul]))
  have hjreg (x : R) (hx : j.unop * x = 0) : x = 0 := by
    by_contra hx0
    obtain ⟨s, t, hst, hs0⟩ := exists_mul_eq_mul_ne_zero_of_P_105_right hu hnotzero hx0
    have : b * s = 0 := by rw [← hp', mul_assoc, hst, ← mul_assoc, hx, zero_mul]
    exact hs0 (by rw [hreg s this, mul_zero])
  have hcancel {x y : R} (h : j.unop * x = j.unop * y) : x = y :=
    sub_eq_zero.mp (hjreg (x - y) (by rw [mul_sub, h, sub_self]))
  have hrel : p.unop * v = q.unop * u := hcancel (by rwa [← mul_assoc, ← mul_assoc, hp', hq'])
  have hjmem : j ∈ (Ideal.span {op b} ⊔ Ideal.span {op c} : Ideal Rᵐᵒᵖ) :=
    hpq.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp (by
    simpa only [← Submodule.span_union, Set.singleton_union] using hjmem)
  have hone : p.unop * s.unop + q.unop * t.unop = 1 := by
    apply hcancel
    have hh : j.unop = b * s.unop + c * t.unop := congrArg unop hst.symm
    rw [mul_add, ← mul_assoc, ← mul_assoc, hp', hq', mul_one, hh]
  have hr := P_27.symmetric h27
  obtain ⟨k, hk⟩ := hr p (t * q) s (unop_injective hone)
  have hk' : IsUnit (p.unop + q.unop * (t.unop * k.unop)) := by
    simpa only [unop_add, unop_mul, ← mul_assoc] using (isUnit_unop.mpr hk)
  let l := t.unop * k.unop
  let z := u + l * v
  have hv : v ∈ (Ideal.span {z} : Ideal R) := by
    have hEq : (p.unop + q.unop * l) * v = q.unop * z := by
      dsimp only [z]
      rw [add_mul, hrel, mul_add, mul_assoc]
    obtain ⟨k, hk⟩ := hk'
    have hmem : (k : R) * v ∈ (Ideal.span {z} : Ideal R) := by
      rw [hk, hEq]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    simpa using Ideal.mul_mem_left (Ideal.span {z}) (↑k⁻¹ : R) hmem
  have hu' : u ∈ (Ideal.span {z} : Ideal R) := by
    simpa [z] using (Ideal.span ({z} : Set R)).sub_mem (Ideal.mem_span_singleton_self z)
      (Ideal.mul_mem_left _ l hv)
  refine ⟨z, le_antisymm (sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hu')
    (Ideal.span_singleton_le_iff_mem _ |>.mpr hv)) (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)⟩
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self u))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ l (Ideal.mem_span_singleton_self v)))

/-- A regular element in each ordered colon suffices for the opposite Bézout property. -/
theorem bezout_of_regular_top_colons (htop : P_31 R) (hd : P_104.right R) (hu : P_105.right R)
    (hcolon : ∀ u v : R, rightAnn u ≤ rightAnn v →
      ∃ b ∈ colon u v, ∀ x : R, b * x = 0 → x = 0) : P_67.left R := by
  refine isBezout_of_span_pair fun u v => ?_
  have hb := T_100559 ⟨hd, htop⟩
  have h27 := T_100382 ⟨Or.inr (T_100232 hd), htop⟩
  rcases rightAnn_total hd hu u v with h | h
  · obtain ⟨b, hbmem, hbreg⟩ := hcolon u v h
    exact principal_of_regular_colon h27 hb hu hbmem hbreg
  · obtain ⟨b, hbmem, hbreg⟩ := hcolon v u h
    obtain ⟨z, hz⟩ := principal_of_regular_colon h27 hb hu hbmem hbreg
    exact ⟨z, by rwa [sup_comm]⟩

/-- The semilocal form of the ordered-colon criterion. -/
theorem bezout_of_regular_colons (h24 : P_24 R) (hd : P_104.right R) (hu : P_105.right R)
    (hcolon : ∀ u v : R, rightAnn u ≤ rightAnn v →
      ∃ b ∈ colon u v, ∀ x : R, b * x = 0 → x = 0) : P_67.left R :=
  bezout_of_regular_top_colons (T_100 h24) hd hu hcolon

/-- Apply an opposite Bézout criterion on the finite central block decomposition of an
orthogonally finite ring. -/
theorem bezout_of_finite_blocks [Nontrivial R] (h39 : P_39 R) (hd : P_104.right R)
    (hfpf : P_79.left R)
    (criterion : ∀ {n : ℕ} {e : Fin n → R}
      (he : CompleteOrthogonalIdempotents e) (_ : ∀ i, IsMulCentral (e i)) (i : Fin n),
      let A := (he.idem i).Corner
      P_104.right A → P_79.left A → P_105.right A → P_85.left A →
        P_67.left A) : P_67.left R := by
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent h39
  have hab : P_40 R := (SymmetricRingProperty.symmetric_iff R P_40).mpr (P_40_of_distrib hd)
  have hc : ∀ i, IsMulCentral (e i) := fun i =>
    Semigroup.mem_center_iff.mpr fun x => (hab (e i) (he.idem i) x).symm
  have : Nonempty (Fin n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have hs := he.complete
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact zero_ne_one hs
  let S (i : Fin n) := (he.idem i).Corner
  let φ : R ≃+* ∀ i, S i := he.ringEquivOfIsMulCentral hc
  refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_67 S φ fun i => ?_
  let hci := he.idem i
  have hSd : P_104.right (S i) :=
    P_104.well_defined (RingRelationMeta.cornerOp hci).symm
      (MP_7_P_104 (RingRelationMeta.idemOp hci) hd)
  have hSfpf := FPFNoetherianSemiprime.P_79_left_corner hci (hc i) hfpf
  have hS37 : P_37 (S i) := DuoIN.corner_indecomposable (hprim i)
  have : Nontrivial (S i) := nontrivial_iff.mpr ⟨0, 1, fun h =>
    (hprim i).ne_zero (congrArg Subtype.val h).symm⟩
  have hSCS := T_157 (T_101304 ⟨hSfpf, T_100232 hSd⟩)
  have hSCS' := T_100908_mirror ⟨hSd, hSCS⟩
  have hS85 := CSOrthFinite.P_85_left_of_P_110_left (MP_7_P_39 hci h39) hSCS
  exact criterion he hc i hSd hSfpf (T_458.mp ⟨hSCS', hS37⟩) hS85

/-- In a semilocal ring the uniform factors in the block criterion are also semilocal. -/
theorem bezout_of_blocks [Nontrivial R] (h24 : P_24 R) (hd : P_104.right R) (hfpf : P_79.left R)
    (criterion : ∀ {n : ℕ} {e : Fin n → R}
      (he : CompleteOrthogonalIdempotents e) (_ : ∀ i, IsMulCentral (e i)) (i : Fin n),
      let A := (he.idem i).Corner
      P_24 A → P_104.right A → P_79.left A → P_105.right A → P_85.left A →
        P_67.left A) : P_67.left R :=
  bezout_of_finite_blocks (T_593 h24) hd hfpf fun he hcent i =>
    criterion he hcent i (MP_7_P_24 (he.idem i) h24)

/-- Opposite Bézout implies opposite distributivity when the original side distributes. -/
theorem distrib_of_bezout (hd : P_104.right R) (hb : P_67.left R) : P_104.left R :=
  (RingProperty.left_iff_right_op R).mpr
    (T_100282 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp hb, T_100232 hd⟩).1

end DartLean.DistributiveFPFColon
