module

public import DartLean.Slop.RingProperties.P_29.Def
public import DartLean.Slop.RingTheorems.T_100278
public import DartLean.Slop.Injectivity.Essential
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingTheorems.T_460

@[expose] public section

/-! # Internal cancellation and the right unique generator property for left CS rings

If the top is simple, the left singular ideal lies in the Jacobson radical: its image is a proper
two-sided ideal, since it cannot contain the image of a unit lifting 1. For two generators of a
principal right ideal, a multiplier restricted to the essential closure of one generator becomes
regular after correcting its right inverse by a radical unit. Internal cancellation makes the
regular multiplier unit-regular and supplies a unit relating the original generators.

The forward implication uses only principal left ideals and containment of the left singular ideal
in the Jacobson radical. No published source for it is
known. The converse is Khurana–Lam,
*Rings with internal cancellation*, Theorem 6.2.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace CSUniqueGenerator

/-- If `R c ≤ₑ R e`, `c w = 0` and `w ∈ e R`, then `l(w)` is essential. -/
private theorem essential_of_mul_eq_zero {e c w : R}
    (hc : IsEssentialIn (Ideal.span {c} : Ideal R) (Ideal.span {e})) (hew : e * w = w)
    (hcw : c * w = 0) : ∀ x : R, x ≠ 0 → ∃ r : R, r * x ≠ 0 ∧ r * x * w = 0 := by
  intro x hx
  by_cases hxe : x * e = 0
  · exact ⟨1, by rwa [one_mul], by rw [one_mul, ← hew, ← mul_assoc, hxe, zero_mul]⟩
  · obtain ⟨r, hr0, hrc⟩ := exists_smul_mem_of_isEssentialIn hc
      (Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩) hxe
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hrc
    simp only [smul_eq_mul] at hr0 hd
    refine ⟨r, fun h => hr0 (by rw [← mul_assoc, h, zero_mul]), ?_⟩
    calc r * x * w = r * (x * e) * w := by nth_rw 1 [← hew]; noncomm_ring
      _ = d * (c * w) := by rw [← hd, mul_assoc]
      _ = 0 := by rw [hcw, mul_zero]

/-- A simple top puts the left singular ideal in the Jacobson radical. -/
theorem singularIdeal_le_jacobson_of_simple_top (h : P_29 R) :
    (singularIdeal R).asIdeal ≤ Ring.jacobson R := by
  let J := Ring.jacobson R
  let q := Ideal.Quotient.mk J
  let Z := (singularIdeal R).asIdeal
  let : IsSimpleRing (R ⧸ J) := h
  let : RingHomSurjective q := ⟨Ideal.Quotient.mk_surjective⟩
  have hproper : Z.map q ≠ ⊤ := by
    intro htop
    have h1 : (1 : R ⧸ J) ∈ Z.map q := htop.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, hzq⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
    have hzJ : z - 1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hzq, map_one, sub_self])
    have hzu : IsUnit z := by
      rw [show z = 1 - (1 - z) by abel]
      exact TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (by simpa [neg_sub] using J.neg_mem hzJ)
    let : Nontrivial R := (show Function.Surjective q from Ideal.Quotient.mk_surjective).nontrivial
    have hess := mem_singularIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp hz)
    have hz0 : z ≠ 0 := hzu.ne_zero
    obtain ⟨r, hr, hr0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hess.to_tc z hz0
    have hzero : (r * z) * z = 0 := mem_leftAnnihilator_singleton.mp hr
    exact hr0 (hzu.mul_left_eq_zero.mp hzero)
  have hbot : (Z.map q).toTwoSided = ⊥ :=
    (IsSimpleOrder.eq_bot_or_eq_top (Z.map q).toTwoSided).resolve_right fun ht =>
      hproper (by simpa using congrArg TwoSidedIdeal.asIdeal ht)
  intro x hx
  have hmem : q x ∈ (Z.map q).toTwoSided :=
    Ideal.mem_toTwoSided.mpr (Ideal.mem_map_of_mem q hx)
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

/-- If a regular multiplier generates the same right ideal as an idempotent, internal cancellation
makes the idempotent a right unit multiple of the multiplier. -/
private theorem exists_unit_of_mul_eq_idempotent (hic : P_158 R) {e x y : R}
    (hex : e * x = x) (hxy : x * y = e) : ∃ u : R, IsUnit u ∧ x * u = e := by
  obtain ⟨v, hv⟩ := regUReg_of_P_158 hic x ⟨y, by rw [hxy, hex]⟩
  let p : R := x * v
  have hp : p * p = p := by
    change x * (v : R) * (x * (v : R)) = x * (v : R)
    rw [← mul_assoc, hv]
  have hep : e * p = p := by simp [p, ← mul_assoc, hex]
  have hpe : p * e = e := by rw [← hxy, ← mul_assoc]; exact congrArg (· * y) hv
  have hd : IsNilpotent (p - e) := by
    refine ⟨2, ?_⟩
    have he : e * e = e := by calc
      e * e = e * (x * y) := by rw [hxy]
      _ = e := by rw [← mul_assoc, hex, hxy]
    rw [pow_two]
    noncomm_ring [hp, hep, hpe, he]
  have hu : IsUnit (1 - (p - e)) := hd.isUnit_one_sub
  refine ⟨(v : R) * (1 - (p - e)), v.isUnit.mul hu, ?_⟩
  rw [← mul_assoc]
  change p * (1 - (p - e)) = e
  rw [mul_sub, mul_sub, mul_one, hp, hpe]
  abel

/-- If every principal left ideal is essential in a summand and the left singular ideal lies
in the Jacobson radical, internal cancellation implies right unique generation. -/
theorem right_ugp_of_principal_cs_of_singular_le_jacobson
    (hcs : ∀ a : R, ∃ e : R, IsIdempotentElem e ∧
      IsEssentialIn (Ideal.span {a}) (Ideal.span {e}))
    (hZ : (singularIdeal R).asIdeal ≤ Ring.jacobson R) (hic : P_158 R) : P_157.right R := by
  intro a b hab
  have ha : a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a} := ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b} := ⟨1, (one_mul b).symm⟩
  rw [hab] at ha
  rw [← hab] at hb
  obtain ⟨s, hs₀⟩ := ha
  obtain ⟨t, ht₀⟩ := hb
  have hs : a.unop = b.unop * s.unop := congrArg MulOpposite.unop hs₀
  have ht : b.unop = a.unop * t.unop := congrArg MulOpposite.unop ht₀
  obtain ⟨e, he, hae⟩ := hcs a.unop
  have ha' : a.unop * e = a.unop :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hae.le (Ideal.mem_span_singleton_self _))
  let x := e * t.unop
  let β := s.unop * e
  let w := x * β - e
  have hex : e * x = x := by rw [show x = e * t.unop from rfl, ← mul_assoc, he.eq]
  have hax : a.unop * x = b.unop := by rw [show x = e * t.unop from rfl, ← mul_assoc, ha', ht]
  have hew : e * w = w := by dsimp only [w]; rw [mul_sub, ← mul_assoc, hex, he.eq]
  have haw : a.unop * w = 0 := by
    dsimp only [w, β]
    rw [mul_sub, ← mul_assoc, hax, ← mul_assoc, ← hs, sub_self]
  have hess : IsEssential (leftAnnihilator {w}) :=
    TauCeti.isEssential_iff_forall_exists_smul.mpr
      (fun z hz => by
        obtain ⟨r, hr, hzero⟩ := essential_of_mul_eq_zero hae hew haw z hz
        exact ⟨r, mem_leftAnnihilator_singleton.mpr hzero, hr⟩) |>.to_dartLean
  have hwJ : w ∈ Ring.jacobson R := hZ (TwoSidedIdeal.mem_asIdeal.mpr (mem_singularIdeal.mpr hess))
  have hunit : IsUnit (1 + w) := by
    simpa only [sub_neg_eq_add] using TauCeti.Ring.isUnit_one_sub_of_mem_jacobson (neg_mem hwJ)
  obtain ⟨v, hv⟩ := hunit
  have hxβ : x * β = e * (v : R) := by rw [hv, mul_add, mul_one, hew]; dsimp [w]; abel
  have hxy : x * (β * ((v⁻¹ : Rˣ) : R)) = e := by rw [← mul_assoc, hxβ, Units.mul_inv_cancel_right]
  obtain ⟨u, hu, hxu⟩ := exists_unit_of_mul_eq_idempotent hic hex hxy
  have habu : a.unop = b.unop * u := by rw [← hax, mul_assoc, hxu, ha']
  exact ⟨MulOpposite.op u, hu.op, MulOpposite.unop_injective habu⟩

end CSUniqueGenerator

/-- In a left CS ring with simple top, internal cancellation is equivalent to right UGP. -/
@[dart_ring_theorem]
theorem T_101482 : P_110.left R ∧ P_29 R ∧ P_158 R ↔ P_110.left R ∧ P_29 R ∧ P_157.right R := by
  refine and_congr_right_iff.mpr fun hcs => and_congr_right_iff.mpr fun htop => ⟨?_, ?_⟩
  · intro hic
    refine CSUniqueGenerator.right_ugp_of_principal_cs_of_singular_le_jacobson ?_
      (CSUniqueGenerator.singularIdeal_le_jacobson_of_simple_top htop) hic
    intro a
    obtain ⟨D, ⟨D', hD⟩, ha⟩ := isCSRing_of_P_110 hcs (Ideal.span {a})
    obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_span_eq_of_isCompl hD
    exact ⟨e, he, ha⟩
  · exact fun hugp => (P_158.symmetric_iff R).mpr (T_471 (R := Rᵐᵒᵖ) hugp)

/-- In a right CS ring with simple top, internal cancellation is equivalent to left UGP. -/
theorem T_101482_mirror :
    P_110.right R ∧ P_29 R ∧ P_158 R ↔ P_110.right R ∧ P_29 R ∧ P_157.left R := by
  rw [P_29.symmetric_iff' R, P_158.symmetric_iff' R, RingProperty.left_iff_right_op R (P := P_157)]
  exact T_101482 (R := Rᵐᵒᵖ)

end DartLean
