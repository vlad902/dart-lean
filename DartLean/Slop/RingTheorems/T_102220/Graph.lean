module

public import DartLean.Slop.QuasiFrobenius.JohnsRing
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.RingProperties.P_110.Def
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

@[expose] public section

/-! # Extending a socle summand to a principal dual ring -/

namespace DartLean.PrincipalDualCS

variable {R : Type*} [Ring R]

local notation "J" => Ring.jacobson R
local notation "A" => R ⧸ J
local notation "π" => Ideal.Quotient.mk J
local notation "S" => Ring.socle R

/-- In a left principal ideal ring, a lift of a regular element of the radical quotient
acts bijectively on the radical by right multiplication. -/
theorem radical_mul_bijective [IsPrincipalIdealRing R] [IsDedekindFiniteMonoid A]
    {c : R} (hc : π c ∈ nonZeroDivisors A) :
    Function.Bijective (fun x : J => (⟨x.val * c, (Ring.jacobson R).mul_mem_right c x.property⟩ : J)) := by
  let L : Ideal R := (Ideal.span {π c}).comap π
  obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal L
  have hcL : c ∈ L := Ideal.subset_span rfl
  rw [hg] at hcL
  obtain ⟨u, hu : u * g = c⟩ := Submodule.mem_span_singleton.mp hcL
  have hgL : g ∈ L := hg.symm ▸ Ideal.subset_span rfl
  have hgc : π g ∈ (Ideal.span {π c} : Ideal A) := hgL
  obtain ⟨v, hv : v * π c = π g⟩ := Submodule.mem_span_singleton.mp hgc
  have h1 : π u * v = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hc).2
    rw [sub_mul, one_mul, mul_assoc, hv, ← map_mul, hu, sub_self]
  have hunit : IsUnit u :=
    (isUnit_iff_isUnit_map_of_ker_le_jacobson π Ideal.Quotient.mk_surjective
      (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mp hx)).mpr
      (isUnit_iff_exists.mpr ⟨v, h1, IsDedekindFiniteMonoid.mul_eq_one_symm h1⟩)
  let m := (LinearMap.mulRight R c).restrict (p := J) (fun x hx => (Ring.jacobson R).mul_mem_right c hx)
  have hsurj : Function.Surjective m := by
    intro x
    have hxL : (x : R) ∈ L := by
      change π (x : R) ∈ (Ideal.span {π c} : Ideal A)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr x.property]
      exact Ideal.zero_mem _
    obtain ⟨w, hw : w * g = x.val⟩ := Submodule.mem_span_singleton.mp (hg ▸ hxL)
    obtain ⟨u', hu'⟩ := hunit
    let y := w * (↑u'⁻¹ : R)
    have hy : y * c = x.val := by rw [← hu, ← hu', mul_assoc w, ← mul_assoc _ _ g,
      Units.inv_mul, one_mul, hw]
    have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
      ((mem_nonZeroDivisors_iff.mp hc).2 _ (by rw [← map_mul, hy,
        Ideal.Quotient.eq_zero_iff_mem.mpr x.property]))
    exact ⟨⟨y, hyJ⟩, Subtype.ext hy⟩
  exact ⟨IsNoetherian.injective_of_surjective_endomorphism m hsurj, hsurj⟩

/-- Right multiplication by an element regular modulo the radical is injective on the
regular module. -/
theorem mul_right_injective [IsPrincipalIdealRing R] [IsDedekindFiniteMonoid A]
    {c : R} (hc : π c ∈ nonZeroDivisors A) :
    Function.Injective (LinearMap.mulRight R c) := by
  apply LinearMap.ker_eq_bot.mp
  refine LinearMap.ker_eq_bot'.mpr fun x hx => ?_
  change x * c = 0 at hx
  have hxJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp
    ((mem_nonZeroDivisors_iff.mp hc).2 _ (by rw [← map_mul, hx, map_zero]))
  exact congrArg Subtype.val ((radical_mul_bijective hc).1 (a₁ := ⟨x, hxJ⟩) (a₂ := 0)
    (Subtype.ext (by simpa using hx)))

/-- The socle of a left Johns ring annihilates the radical on the right. -/
theorem socle_mul_radical [IsNoetherianRing R] (hd : IsLeftDualRing R)
    {s j : R} (hs : s ∈ S) (hj : j ∈ J) : s * j = 0 := by
  exact (jacobson_le_rightAnnihilatorIdeal_sq hd hj) s
    ((socle_eq_rightAnnihilatorIdeal_jacobson_of_johns hd).le hs)

/-- A complement to the radical-valued part of an ideal is obtained by a graph
of a map defined on the idempotent summand. -/
theorem isCS_of_graph [IsPrincipalIdealRing R] [IsDedekindFiniteMonoid A]
    (hd : IsLeftDualRing R)
    (h : ∀ C : Ideal R, ∃ e h b : R, IsIdempotentElem e ∧
      (∀ s ∈ S, s ∈ C ↔ s * e = s) ∧ (∀ x ∈ C, x * h = 0) ∧
      π (e * b + h) ∈ nonZeroDivisors A ∧ π (e * h) = 0 ∧
      (∀ x ∈ C, π (x * (1 - e)) = 0)) :
    P_110.left R := by
  intro C _
  obtain ⟨e, h, b, he, hS, hCh, hc, heh, hy⟩ := h C
  let c := e * b + h
  have hehJ : e * h ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp heh
  have hjc := radical_mul_bijective (show π c ∈ nonZeroDivisors A from hc)
  obtain ⟨t, ht⟩ := hjc.2 ⟨-(e * h), (Ring.jacobson R).neg_mem hehJ⟩
  have htc : (t : R) * c = -(e * h) := congrArg Subtype.val ht
  let a := e * (t : R) * (1 - e)
  have haJ : a ∈ J := (Ring.jacobson R).mul_mem_right _ ((Ring.jacobson R).mul_mem_left e t.property)
  have hae : a * e = 0 := by rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have hea : e * a = a := by
    dsimp [a]
    rw [← mul_assoc, ← mul_assoc, he.eq]
  have ha : a * a = 0 := by
    conv_lhs => rhs; rw [← hea]
    rw [← mul_assoc, hae, zero_mul]
  let u : Rˣ := ⟨1 + a, 1 - a, by noncomm_ring [ha], by noncomm_ring [ha]⟩
  let F : R ≃ₗ[R] R := u.mulRightLinearEquiv R
  let D := Submodule.map F.toLinearMap (Ideal.span ({e} : Set R))
  have hD (x : R) : x ∈ D ↔ ∃ z : R, z * e = z ∧ z * (1 + a) = x := by
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨r, hr : r * e = z⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨z, by rw [← hr, mul_assoc, he.eq], hzx⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, Submodule.mem_span_singleton.mpr ⟨z, hz⟩, hzx⟩
  have hCD : C ≤ D := by
    intro x hx
    let p := x * e
    let y := x * (1 - e)
    have hxy : p + y = x := by dsimp [p, y]; noncomm_ring
    have hye : y * e = 0 := by dsimp [y]; rw [mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
    have hyJ : y ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (hy x hx)
    have hpe : p * e = p := by dsimp [p]; rw [mul_assoc, he.eq]
    have hpy : y = p * t.val := by
      have hyc : y * c = p * t.val * c := calc
        y * c = y * h := by dsimp [c]; rw [mul_add, ← mul_assoc, hye, zero_mul, zero_add]
        _ = -(p * h) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← add_mul, add_comm y p, hxy, hCh x hx]
        _ = p * t.val * c := by
          rw [mul_assoc p t.val c, htc, mul_neg, ← mul_assoc p e h, hpe]
      exact congrArg Subtype.val (hjc.1 (a₁ := ⟨y, hyJ⟩)
        (a₂ := ⟨p * t.val, (Ring.jacobson R).mul_mem_left p t.property⟩) (Subtype.ext hyc))
    refine (hD x).mpr ⟨p, hpe, ?_⟩
    rw [mul_add, mul_one, show p * a = y by
      dsimp [a]
      rw [← mul_assoc, ← mul_assoc, hpe, ← hpy, mul_sub, mul_one, hye, sub_zero], hxy]
  have hDS : D ⊓ S ≤ C := by
    rintro x ⟨hxD, hxS⟩
    obtain ⟨z, hze, hzx⟩ := (hD x).mp hxD
    have hxa := socle_mul_radical hd hxS haJ
    have hzx' : z = x := by
      calc
        z = (z * (1 + a)) * (1 - a) := by
          rw [mul_assoc, show (1 + a) * (1 - a) = 1 from u.mul_inv, mul_one]
        _ = x := by rw [hzx, mul_sub, mul_one, hxa, sub_zero]
    exact (hS x hxS).mpr (hzx' ▸ hze)
  have hcompD : IsCompl D _ := (Submodule.orderIsoMapComap F).isCompl he.isCompl_span_singleton_one_sub
  refine ⟨D, ⟨_, hcompD⟩, hCD, ?_⟩
  intro L hLD hL hLC
  have h := isEssential_socle_of_johns hd L hL
  apply h
  have hle : S ⊓ L ≤ C ⊓ L := fun x hx => ⟨hDS ⟨hLD hx.2, hx.1⟩, hx.2⟩
  exact le_bot_iff.mp (hle.trans hLC.le)

end DartLean.PrincipalDualCS
