module

public import DartLean.Slop.QuasiFrobenius.DualRing
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.RingProperties.P_72.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101207` — an IC, left Rickart ring is right UGP

Together with `T_100328` (IC ∧ left Rickart ⟹ left UGP) and its mirror: an IC ring that is
Rickart on either side is UGP on both sides.

**Citation:** none found.  Nicholson,
*Annihilator-stability and unique generation*, J. Pure Appl. Algebra 221 (2017) 2557–2572;
Horoub–Nicholson, *L-stable rings*, Int. Electron. J. Algebra 29 (2021) 63–94, both only state
the same-side transfer.  The proof below is this project's own.

**Proof** (elementwise).  Let `aR = bR`, say `a = b s`, `b = a t`.  Then `b (1 - s t) = 0`.
Left Rickart at `1 - s t` gives `l(1 - s t) = R e` with `e` idempotent, so `b e = b` and
`e (1 - s t) = 0`, i.e. `e s t = e`.  Then `x := e s` is regular (`x (t e) x = x`), hence
unit-regular by IC (Khurana–Lam): `x v x = x` with `v` a unit.  With `g := x v` (idempotent)
we get `g e = e` and `e g = g`, so `n := g - e` squares to zero and `w := 1 + n` is a unit with
`e w = g`.  Hence `a = b s = b e s = b x = b g v⁻¹ = b e w v⁻¹ = b (w v⁻¹)`. -/

variable {R : Type u} [Ring R]

open P158 in
/-- Core computation: if every regular element is unit-regular, `a = b s`, and `e` is an
idempotent with `e (1 - s t) = 0` and `b e = b` (as happens when `l(1 - s t) = R e` and
`b (1 - s t) = 0`), then `a = b u` for a unit `u`. -/
theorem exists_mul_unit_eq_of_regUReg (hreg : RegUReg R) {a b s t e : R}
    (has : a = b * s) (he : IsIdempotentElem e) (hest : e * (1 - s * t) = 0)
    (hbe : b * e = b) : ∃ u : R, IsUnit u ∧ a = b * u := by
  have hxt : e * s * t = e := by
    rw [mul_sub, mul_one, sub_eq_zero] at hest
    rw [mul_assoc]; exact hest.symm
  have hxreg : e * s * (t * e) * (e * s) = e * s := by
    calc e * s * (t * e) * (e * s) = (e * s * t) * (e * e) * s := by noncomm_ring
      _ = e * s := by rw [hxt, he.eq, he.eq]
  obtain ⟨v, hv⟩ := hreg (e * s) ⟨t * e, hxreg⟩
  have hge : e * s * (v : R) * e = e := by
    calc e * s * (v : R) * e = e * s * (v : R) * (e * s) * t * e := by
            rw [mul_assoc (e * s * (v : R)) (e * s) t, hxt, mul_assoc _ e e, he.eq]
      _ = e := by rw [hv, hxt, he.eq]
  have heg : e * (e * s * (v : R)) = e * s * (v : R) := by
    rw [← mul_assoc, ← mul_assoc, he.eq]
  have hgg : e * s * (v : R) * (e * s * (v : R)) = e * s * (v : R) := by
    rw [← mul_assoc, hv]
  have hn : (e * s * (v : R) - e) * (e * s * (v : R) - e) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, hgg, hge, heg, he.eq]; abel
  have hw : IsUnit (1 + (e * s * (v : R) - e)) := by
    refine ⟨⟨1 + (e * s * (v : R) - e), 1 - (e * s * (v : R) - e), ?_, ?_⟩, rfl⟩
    · rw [add_mul, one_mul, mul_sub, mul_one, hn]; abel
    · rw [sub_mul, one_mul, mul_add, mul_one, hn]; abel
  have hew : e * (1 + (e * s * (v : R) - e)) = e * s * (v : R) := by
    rw [mul_add, mul_one, mul_sub, heg, he.eq]; abel
  refine ⟨(1 + (e * s * (v : R) - e)) * ((v⁻¹ : Rˣ) : R), hw.mul (Units.isUnit _), ?_⟩
  calc a = b * e * s := by rw [has, hbe]
    _ = b * (e * s * (v : R)) * ((v⁻¹ : Rˣ) : R) := by
          rw [mul_assoc b (e * s * (v : R)), Units.mul_inv_cancel_right, mul_assoc]
    _ = b * ((1 + (e * s * (v : R) - e)) * ((v⁻¹ : Rˣ) : R)) := by
          calc b * (e * s * (v : R)) * ((v⁻¹ : Rˣ) : R)
              = b * e * (1 + (e * s * (v : R) - e)) * ((v⁻¹ : Rˣ) : R) := by
                rw [mul_assoc b e, hew]
            _ = _ := by rw [hbe, mul_assoc]

open P158 in
/-- **T_101207, as stated in DaRT** (left Rickart, right UGP): an IC ring that is left Rickart is
right UGP. -/
@[dart_ring_theorem]
theorem T_101207 :
    P_158 R ∧ P_72.left R → P_157.right R := by
  rintro ⟨hic, hpp⟩
  have hreg : RegUReg R := by
    have h0 : ICMod R R := hic
    have h2 : RegUReg Rᵐᵒᵖ :=
      RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h0.regUReg_end
    exact RegUReg.of_mulEquiv (MulEquiv.opOp R).symm h2.op
  intro a b hab
  have hb : b ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * a} := by rw [hab]; exact ⟨1, (one_mul b).symm⟩
  have ha : a ∈ {x : Rᵐᵒᵖ | ∃ r : Rᵐᵒᵖ, x = r * b} := by rw [← hab]; exact ⟨1, (one_mul a).symm⟩
  obtain ⟨t, hbt⟩ := hb
  obtain ⟨s, has⟩ := ha
  have has' : a.unop = b.unop * s.unop := by rw [has]; rfl
  have hbt' : b.unop = a.unop * t.unop := by rw [hbt]; rfl
  obtain ⟨P, hP⟩ := hpp (1 - s.unop * t.unop)
  obtain ⟨e, he, hker, -⟩ := exists_isIdempotentElem_of_isCompl hP
  have hest : e * (1 - s.unop * t.unop) = 0 := by
    have : e ∈ LinearMap.ker (LinearMap.mulRight R (1 - s.unop * t.unop)) :=
      hker ▸ Ideal.subset_span rfl
    simpa using this
  have hbe : b.unop * e = b.unop := by
    have h0 : b.unop ∈ LinearMap.ker (LinearMap.mulRight R (1 - s.unop * t.unop)) := by
      rw [LinearMap.mem_ker, LinearMap.mulRight_apply, mul_sub, mul_one, ← mul_assoc, ← has',
        ← hbt', sub_self]
    rw [hker] at h0
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h0
    rw [← hr, mul_assoc, he.eq]
  obtain ⟨u, hu, hau⟩ := exists_mul_unit_eq_of_regUReg hreg has' he hest hbe
  refine ⟨MulOpposite.op u, hu.op, ?_⟩
  apply MulOpposite.unop_injective
  rw [hau, MulOpposite.unop_mul, MulOpposite.unop_op]

/-- **T_101207, mirror**: an IC ring that is right Rickart is left UGP. -/
theorem T_101207_mirror (hic : P_158 R) (hpp : P_72.right R) : P_157.left R :=
  (RingProperty.left_iff_right_op R).mpr (T_101207 (R := Rᵐᵒᵖ) ⟨P_158.symmetric hic, hpp⟩)

end DartLean
