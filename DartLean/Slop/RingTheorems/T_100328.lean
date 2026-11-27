module

public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.QuasiFrobenius.DualRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100328` — an IC ring that is Rickart on either side is left UGP

DaRT readable: "ring is Rickart on the left or right AND ring is IC ring ===> ring is UGP ring on
the left".

**Citation** (`T_100328/CITE.yaml`, left Rickart half): A. M. A. Horoub and W. K. Nicholson,
*L-stable rings*, Int. Electron. J. Algebra 29 (2021) 63–94, the note after Question 6 (p. 84),
resting on Example 3.1 (Canfell), Lemma 3.2 and Example 3.4 (H. Chen): an IC ring is left
E-stable, and a left E-stable left PP ring is left UG.  The right Rickart half has no citation
found (Nicholson, *Annihilator-stability and unique generation*, J. Pure Appl. Algebra 221 (2017)
2557–2572, and Horoub–Nicholson only state the same-side transfer); its proof is this project's
own.

**Proof, left Rickart** (elementwise).  Let `Ra = Rb`, say `a = p b`, `b = q a`.  Left PP gives
`l(b) = R (1 - g)` with `g` idempotent, so `g b = b` and `(1 - q p) g = 0`, i.e. `q p g = g`.
Then `x := p g` is regular (`x (g q) x = x`), hence unit-regular by IC (Khurana–Lam):
`x w x = x` for a unit `w`.  With `e := w x` (idempotent), `z := (1 - e) g` squares to zero
because `g = (g q) x` and `x (1 - e) = 0`; so `U := w⁻¹ (1 - z)` is a unit, and
`U b = w⁻¹ b - w⁻¹ (1 - e) b = w⁻¹ e b = x b = p g b = p b = a`.  This is Horoub–Nicholson's
Lemma 3.2 (`v = 1 - (1 - e) r e`) specialised to the left ideal `l(b)`.

**Proof, right Rickart.**  Pass to `Rᵐᵒᵖ` (IC is two-sided): it suffices that an IC, left
Rickart ring is right UGP.  Let `aR = bR`, say `a = b s`, `b = a t`.  Then `b (1 - s t) = 0`.
Left Rickart at `1 - s t` gives `l(1 - s t) = R e` with `e` idempotent, so `b e = b` and
`e (1 - s t) = 0`, i.e. `e s t = e`.  Then `x := e s` is regular (`x (t e) x = x`), hence
unit-regular by IC: `x v x = x` with `v` a unit.  With `g := x v` (idempotent) we get `g e = e`
and `e g = g`, so `n := g - e` squares to zero and `w := 1 + n` is a unit with `e w = g`.
Hence `a = b s = b e s = b x = b g v⁻¹ = b e w v⁻¹ = b (w v⁻¹)`. -/

variable {R : Type u} [Ring R]

open P158 in
/-- In an IC ring every regular element is unit-regular (Khurana–Lam). -/
theorem regUReg_of_P_158 (hic : P_158 R) : RegUReg R := by
  have h0 : ICMod R R := hic
  have h2 : RegUReg Rᵐᵒᵖ :=
    RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h0.regUReg_end
  exact RegUReg.of_mulEquiv (MulEquiv.opOp R).symm h2.op

open P158 in
/-- Core computation: in a ring where every regular element is unit-regular, if `Ra = Rb` and
the left annihilator of `b` is `R (1 - g)` for an idempotent `g`, then `a = U b` for a unit `U`.
-/
theorem exists_unit_mul_eq_of_regUReg (hreg : RegUReg R) {a b p q g : R}
    (hap : a = p * b) (hbq : b = q * a) (hg : IsIdempotentElem g) (hgb : g * b = b)
    (hann : ∀ t : R, t * b = 0 → t * g = 0) : ∃ u : R, IsUnit u ∧ a = u * b := by
  -- `q p g = g`
  have hqpg : q * p * g = g := by
    have h0 : (1 - q * p) * b = 0 := by
      rw [sub_mul, one_mul, mul_assoc, ← hap, ← hbq, sub_self]
    have := hann _ h0
    rw [sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  set x := p * g with hx
  have hxreg : x * (g * q) * x = x := by
    calc x * (g * q) * x = p * (g * g) * (q * p * g) := by simp only [hx]; noncomm_ring
      _ = x := by rw [hg.eq, hqpg, mul_assoc, hg.eq]
  obtain ⟨w, hw⟩ := hreg x ⟨g * q, hxreg⟩
  set e := (w : R) * x with he
  -- `g = (g q) x`
  have hgx : g = g * q * x := by
    calc g = g * g := hg.eq.symm
      _ = g * (q * p * g) := by rw [hqpg]
      _ = g * q * x := by simp only [hx]; noncomm_ring
  have hxe : x * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he, ← mul_assoc, hw, sub_self]
  have hge : g * (1 - e) = 0 := by
    rw [hgx, mul_assoc, hxe, mul_zero]
  have hz : (1 - e) * g * ((1 - e) * g) = 0 := by
    calc (1 - e) * g * ((1 - e) * g) = (1 - e) * (g * (1 - e)) * g := by noncomm_ring
      _ = 0 := by rw [hge, mul_zero, zero_mul]
  have hunit : IsUnit (1 - (1 - e) * g) := by
    refine ⟨⟨1 - (1 - e) * g, 1 + (1 - e) * g, ?_, ?_⟩, rfl⟩
    · calc (1 - (1 - e) * g) * (1 + (1 - e) * g) = 1 - (1 - e) * g * ((1 - e) * g) := by
            noncomm_ring
        _ = 1 := by rw [hz, sub_zero]
    · calc (1 + (1 - e) * g) * (1 - (1 - e) * g) = 1 - (1 - e) * g * ((1 - e) * g) := by
            noncomm_ring
        _ = 1 := by rw [hz, sub_zero]
  refine ⟨((w⁻¹ : Rˣ) : R) * (1 - (1 - e) * g), (Units.isUnit _).mul hunit, ?_⟩
  have hwe : ((w⁻¹ : Rˣ) : R) * e = x := by rw [he, Units.inv_mul_cancel_left]
  calc a = p * (g * b) := by rw [hgb, hap]
    _ = ((w⁻¹ : Rˣ) : R) * e * b := by rw [hwe, hx, mul_assoc]
    _ = ((w⁻¹ : Rˣ) : R) * (b - (1 - e) * (g * b)) := by rw [hgb]; noncomm_ring
    _ = ((w⁻¹ : Rˣ) : R) * (1 - (1 - e) * g) * b := by noncomm_ring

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
/-- Left Rickart half of `T_100328` (Horoub–Nicholson, *L-stable rings*, IEJA 29 (2021), note
after Question 6): an IC ring that is left Rickart (left p.p.) is left UGP. -/
theorem P_157_left_of_P_158_of_P_72_left (hic : P_158 R) (hpp : P_72.left R) :
    P_157.left R := by
  have hreg : RegUReg R := regUReg_of_P_158 hic
  intro a b hab
  have hb : b ∈ {x : R | ∃ r : R, x = r * a} := by rw [hab]; exact ⟨1, (one_mul b).symm⟩
  have ha : a ∈ {x : R | ∃ r : R, x = r * b} := by rw [← hab]; exact ⟨1, (one_mul a).symm⟩
  obtain ⟨q, hbq⟩ := hb
  obtain ⟨p, hap⟩ := ha
  obtain ⟨P, hP⟩ := hpp b
  obtain ⟨f, hf, hker, -⟩ := exists_isIdempotentElem_of_isCompl hP
  have hfb : f * b = 0 := by
    have : f ∈ LinearMap.ker (LinearMap.mulRight R b) := hker ▸ Ideal.subset_span rfl
    simpa using this
  refine exists_unit_mul_eq_of_regUReg hreg hap hbq hf.one_sub ?_ ?_
  · rw [sub_mul, one_mul, hfb, sub_zero]
  · intro t ht
    have : t ∈ Ideal.span {f} := by
      rw [← hker]; simpa using ht
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp this
    rw [mul_assoc, mul_sub, mul_one, hf.eq, sub_self, mul_zero]

open P158 in
/-- Opposite-side transfer: an IC ring that is left Rickart is right UGP. -/
theorem P_157_right_of_P_158_of_P_72_left (hic : P_158 R) (hpp : P_72.left R) :
    P_157.right R := by
  have hreg : RegUReg R := regUReg_of_P_158 hic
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

/-- **T_100328**: an IC ring that is Rickart on the left or right is left UGP. -/
@[dart_ring_theorem]
theorem T_100328 :
    (P_72.left R ∨ P_72.right R) ∧ P_158 R → P_157.left R
  | ⟨.inl hpp, hic⟩ => P_157_left_of_P_158_of_P_72_left hic hpp
  | ⟨.inr hpp, hic⟩ =>
    (RingProperty.left_iff_right_op R).mpr
      (P_157_right_of_P_158_of_P_72_left (R := Rᵐᵒᵖ) (P_158.symmetric hic) hpp)

end DartLean
