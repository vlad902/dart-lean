module

public import DartLean.Slop.CSContinuous.QuasiContinuousTypes
public import DartLean.Slop.CSContinuous.Continuous
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import Mathlib.Algebra.Group.Units.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Orthogonal summands of quasi-continuous rings

The two graphs coming from mixed-corner maps are disjoint summands with essential sum.
Condition C3 makes the sum a summand, hence the whole ring. The resulting unit criterion
shows that mixed corners are contained in the Jacobson radical.
-/

open QuasiContIC QCTypes

variable {R : Type u} [Ring R]

private theorem orth_symm {A B : Ideal R} (h : Orth A B) : Orth B A := by
  rintro U V hU hV ⟨e⟩
  exact eq_bot_of_equiv_bot e (h V U hV hU ⟨e.symm⟩)

private theorem essentialIn_ker_mul_of_orth {A B : Ideal R} (h : Orth A B)
    (m : R) (hm : ∀ x ∈ A, x * m ∈ B) :
    IsEssentialIn (A ⊓ LinearMap.ker (LinearMap.mulRight R m)) A := by
  refine ⟨inf_le_left, fun K hK hK0 hdis => ?_⟩
  let f := LinearMap.mulRight R m
  have hKf : Disjoint K (LinearMap.ker f) := by
    rw [disjoint_iff_inf_le]
    intro x hx
    apply hdis.le
    exact ⟨⟨hK hx.1, hx.2⟩, hx.1⟩
  have hinj : Function.Injective (f.domRestrict K) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp
      (hKf.le_bot ⟨x.property, hx⟩)))
  exact hK0 (h K (K.map f) hK (by rintro _ ⟨x, hx, rfl⟩; exact hm x (hK hx))
    ⟨(LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))⟩)

private theorem isUnit_one_sub_sub_of_orth (hQC : IsQC R R) {e m n : R}
    (he : IsIdempotentElem e) (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e}))
    (hem : e * m = m) (hmf : m * (1 - e) = m)
    (hfn : (1 - e) * n = n) (hne : n * e = n) :
    IsUnit (1 - m - n) := by
  let f := 1 - e
  have hf : IsIdempotentElem f := he.one_sub
  let A : Ideal R := Ideal.span {e}
  let B : Ideal R := Ideal.span {f}
  have hc : IsCompl A B := IsIdempotentElem.isCompl_span_singleton_one_sub he
  have hme : m * e = 0 := by rw [mul_sub, mul_one, sub_eq_self] at hmf; exact hmf
  have hen : e * n = 0 := by rw [sub_mul, one_mul, sub_eq_self] at hfn; exact hfn
  have hmm : m * m = 0 := by nth_rewrite 2 [← hem]; rw [← mul_assoc, hme, zero_mul]
  have hnn : n * n = 0 := by nth_rewrite 1 [← hne]; rw [mul_assoc, hen, mul_zero]
  let t := LinearMap.mulRight R (1 - m - n)
  have hAm : ∀ x ∈ A, x * m ∈ B := fun x _ =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mpr (by rw [mul_assoc, hmf])
  have hBn : ∀ x ∈ B, x * n ∈ A := fun x _ =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self he).mpr (by rw [mul_assoc, hne])
  have hA := essentialIn_ker_mul_of_orth horth m hAm
  have hB := essentialIn_ker_mul_of_orth (orth_symm horth) n hBn
  have htxA : ∀ x ∈ A, t x = x * (1 - m) := by
    intro x hx
    have hxe := (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx
    have hxn : x * n = 0 := by rw [← hxe, mul_assoc, hen, mul_zero]
    change x * (1 - m - n) = _
    rw [mul_sub, hxn, sub_zero]
  have htxB : ∀ x ∈ B, t x = x * (1 - n) := by
    intro x hx
    have hxf := (TauCeti.mem_span_singleton_iff_mul_eq_self hf).mp hx
    have hfm : f * m = 0 := by dsimp [f]; rw [sub_mul, one_mul, hem, sub_self]
    have hxm : x * m = 0 := by rw [← hxf, mul_assoc, hfm, mul_zero]
    change x * (1 - m - n) = _
    rw [mul_sub, mul_sub, hxm, sub_zero, mul_sub]
  have hfix : ∀ x ∈ (A ⊓ LinearMap.ker (LinearMap.mulRight R m)) ⊔
      (B ⊓ LinearMap.ker (LinearMap.mulRight R n)), t x = x := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, htxA y hy.1, htxB z hz.1, mul_sub, mul_sub, mul_one, mul_one,
      show y * m = 0 from hy.2, show z * n = 0 from hz.2, sub_zero, sub_zero]
  have hess := hA.sup_disjoint hB hc.disjoint
  rw [hc.sup_eq_top, isEssentialIn_top_iff] at hess
  have htinj : Function.Injective t := by
    rw [← LinearMap.ker_eq_bot]
    by_contra ht0
    apply hess _ ht0
    rw [eq_bot_iff]
    intro x hx
    exact (Submodule.mem_bot R).mpr ((hfix x hx.1).symm.trans hx.2)
  have hAe : Submodule.map t A = Submodule.map (LinearMap.mulRight R (1 - m)) A := by
    ext x; simp only [Submodule.mem_map]; exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, (htxA y hy).symm.trans h⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, (htxA y hy).trans h⟩⟩
  have hBe : Submodule.map t B = Submodule.map (LinearMap.mulRight R (1 - n)) B := by
    ext x; simp only [Submodule.mem_map]; exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, (htxB y hy).symm.trans h⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, (htxB y hy).trans h⟩⟩
  have summand_map_unit (C : Ideal R) (hC : IsSummand C) {a : R} (ha : IsUnit a) :
      IsSummand (Submodule.map (LinearMap.mulRight R a) C) := by
    let eqv := LinearEquiv.ofBijective (LinearMap.mulRight R a)
      (IsUnit.isUnit_iff_mulRight_bijective.mp ha)
    obtain ⟨D, hCD⟩ := hC
    exact ⟨Submodule.map eqv.toLinearMap D, (Submodule.orderIsoMapComap eqv).isCompl_iff.mp hCD⟩
  obtain ⟨D, hD⟩ := hQC.c3 _ _
    (show IsSummand (Submodule.map t A) by
      rw [hAe]
      exact summand_map_unit A ⟨B, hc⟩ (IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hmm]⟩))
    (show IsSummand (Submodule.map t B) by
      rw [hBe]
      exact summand_map_unit B ⟨A, hc.symm⟩ (IsNilpotent.isUnit_one_sub ⟨2, by rw [pow_two, hnn]⟩))
    (Submodule.disjoint_map htinj hc.disjoint)
  rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top] at hD
  have htSurj : Function.Surjective t := LinearMap.range_eq_top.mp
    (eq_top_of_isCompl_of_isEssential hD (hess.mono fun x hx => ⟨x, hfix x hx⟩))
  exact IsUnit.isUnit_iff_mulRight_bijective.mpr ⟨htinj, htSurj⟩

private theorem mixed_mem_jacobson (hQC : IsQC R R) {e m : R} (he : IsIdempotentElem e)
    (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e}))
    (hem : e * m = m) (hmf : m * (1 - e) = m) :
    m ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  let f := 1 - e
  let n := f * (-y) * e
  let k := m * (-y) * f
  have hme : m * e = 0 := by rw [mul_sub, mul_one, sub_eq_self] at hmf; exact hmf
  have hfm : f * m = 0 := by dsimp [f]; rw [sub_mul, one_mul, hem, sub_self]
  have hmm : m * m = 0 := by nth_rewrite 2 [← hem]; rw [← mul_assoc, hme, zero_mul]
  have hn : IsUnit (1 - m - n) :=
    isUnit_one_sub_sub_of_orth hQC he horth hem hmf
      (by change f * (f * (-y) * e) = _; rw [← mul_assoc, ← mul_assoc, he.one_sub.eq])
      (by dsimp [n]; rw [mul_assoc, he.eq])
  have hu : IsUnit (1 - m * n) := by
    have hn0 : n * n = 0 := by
      have hef : e * f = 0 := by dsimp [f]; rw [mul_sub, mul_one, he.eq, sub_self]
      dsimp [n]
      calc f * -y * e * (f * -y * e) = (f * -y) * (e * f) * -y * e := by noncomm_ring
        _ = 0 := by simp [hef]
    have hprod : (1 + m) * (1 - m - n) * (1 + n) = 1 - m * n := by
      calc (1 + m) * (1 - m - n) * (1 + n) =
          1 - m * n - (m*m)*(1+n) - (1+m)*(n*n) := by noncomm_ring
        _ = _ := by simp [hmm, hn0]
    exact hprod ▸ ((IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hmm]⟩).mul hn).mul
      (IsNilpotent.isUnit_one_add ⟨2, by rw [pow_two, hn0]⟩)
  have hk : IsNilpotent k := ⟨2, by
    rw [pow_two]
    change m * (-y) * f * (m * (-y) * f) = _
    calc _ = m * (-y) * (f * m) * (-y) * f := by noncomm_ring
      _ = 0 := by simp [hfm]⟩
  have hkn : k * (m * n) = 0 := by
    dsimp [k]
    calc _ = m * (-y) * (f * m) * n := by noncomm_ring
      _ = 0 := by simp [hfm]
  have heq : (1 - k) * (1 - m * n) = 1 + m * y := by
    rw [show (1 - k) * (1 - m * n) = 1 - (k + m * n) + k * (m * n) by noncomm_ring,
      hkn, add_zero]
    have hsum : k + m * n = m * (-y) := by
      change m * (-y) * f + m * (f * (-y) * e) = _
      calc m * (-y) * f + m * (f * (-y) * e) =
          m * (-y) * f + (m * f) * (-y) * e := by noncomm_ring
        _ = m * (-y) := by rw [hmf, ← mul_add]; simp [f]
    rw [hsum]
    noncomm_ring
  exact heq ▸ (hk.isUnit_one_sub.mul hu)

/-- The lower mixed corner of an orthogonal decomposition lies in the Jacobson radical. -/
theorem QuasiContIC.peirce_mem_jacobson_of_orth (hQC : IsQC R R) {e : R}
    (he : IsIdempotentElem e) (horth : Orth (Ideal.span {e}) (Ideal.span {1 - e})) (x : R) :
    (1 - e) * x * e ∈ Ring.jacobson R :=
  mixed_mem_jacobson hQC he.one_sub
    (by simpa using orth_symm horth) (m := (1 - e) * x * e)
    (by rw [← mul_assoc, ← mul_assoc, he.one_sub.eq])
    (by rw [sub_sub_cancel, mul_assoc, he.eq])

/-- The complementary columns of an idempotent inside a square-free regular module
are orthogonal. -/
theorem QCTypes.orth_span_of_squareFree_top (h : SqFree (⊤ : Ideal R))
    {e : R} (he : IsIdempotentElem e) : Orth (Ideal.span {e}) (Ideal.span {1 - e}) := by
  intro U V hU hV hEq
  exact h U V le_top le_top ((IsIdempotentElem.isCompl_span_singleton_one_sub he).disjoint.mono hU hV) hEq

end DartLean
