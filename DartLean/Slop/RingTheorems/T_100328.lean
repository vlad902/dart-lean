module

public import DartLean.Slop.RingProperties.P_72.Def
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingProperties.P_158.Def
public import DartLean.Slop.QuasiFrobenius.DualRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_100328` — an IC, left Rickart ring is left UGP

**Citation** (`T_100328/CITE.yaml`): A. M. A. Horoub and W. K. Nicholson, *L-stable rings*,
Int. Electron. J. Algebra 29 (2021) 63–94, the note after Question 6 (p. 84), resting on
Example 3.1 (Canfell), Lemma 3.2 and Example 3.4 (H. Chen): an IC ring is left E-stable, and a
left E-stable left PP ring is left UG.

The statement is exactly the entry (no generalization).

**Proof** (elementwise).  Let `Ra = Rb`, say `a = p b`, `b = q a`.  Left PP gives
`l(b) = R (1 - g)` with `g` idempotent, so `g b = b` and `(1 - q p) g = 0`, i.e. `q p g = g`.
Then `x := p g` is regular (`x (g q) x = x`), hence unit-regular by IC (Khurana–Lam):
`x w x = x` for a unit `w`.  With `e := w x` (idempotent), `z := (1 - e) g` squares to zero
because `g = (g q) x` and `x (1 - e) = 0`; so `U := w⁻¹ (1 - z)` is a unit, and
`U b = w⁻¹ b - w⁻¹ (1 - e) b = w⁻¹ e b = x b = p g b = p b = a`.  This is Horoub–Nicholson's
Lemma 3.2 (`v = 1 - (1 - e) r e`) specialised to the left ideal `l(b)`. -/

variable {R : Type u} [Ring R]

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
/-- **T_100328, left-handed** (Horoub–Nicholson, *L-stable rings*, IEJA 29 (2021), note after
Question 6): an IC ring that is left Rickart (left p.p.) is left UGP. -/
@[dart_ring_theorem]
theorem T_100328 :
    P_158 R ∧ P_72.left R → P_157.left R :=
  fun ⟨hic, hpp⟩ => by
  have hreg : RegUReg R := by
    have h0 : ICMod R R := hic
    have h2 : RegUReg Rᵐᵒᵖ :=
      RegUReg.of_mulEquiv (RingEquiv.moduleEndSelf R).symm.toMulEquiv h0.regUReg_end
    exact RegUReg.of_mulEquiv (MulEquiv.opOp R).symm h2.op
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

/-- **T_100328, right-handed** (the DaRT mirror): an IC, right Rickart ring is right UGP. -/
theorem T_100328_mirror (hic : P_158 R) (hpp : P_72.right R) : P_157.right R :=
  T_100328 ⟨(P_158.symmetric hic), hpp⟩

end DartLean
