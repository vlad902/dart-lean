module

public import DartLean.Slop.Injectivity.FIInjectiveSemilocal
public import DartLean.Slop.RingProperties.P_26.Def
public import DartLean.Slop.RingProperties.P_146.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100653` — right FI-injective ∧ lift/rad ⟹ potent

**Proof** (left-handed, `T_100653_left`; elementary; no literature
source known).  Potent = `I₀` (`P_48`) ∧ lift/rad, so
only `I₀` needs proof.  Let `I` be a left ideal with `a ∈ I ∖ J`.
1. *Shift* (`FISemilocal.exists_shift_of_not_mem`): left FI gives `c ∈ a R` with
   `c² - c ∈ J` and `c ∉ J` (`R b ∩ l(a) = 0`, `K ⊇ l(a)` maximal with `K ∩ R b = 0`, FI on the
   projection `K ⊕ R b → R b`; `c² - c` kills the essential `K ⊕ R b`, and `Z_l ⊆ J`).
2. *Lift*: `f = f²` with `f - c ∈ J`, so `f ≠ 0`.  `u = 1 + f (c - f) f` is a unit commuting with
   `f`, and `f c f = f u`.  With `v = u⁻¹`, `g = c f v ∈ c R ⊆ a R` satisfies `f v c f = f`, hence
   `g² = g`, and `f g = f ≠ 0`.
3. Writing `g = a t`, the element `t g a ∈ R a ⊆ I` is idempotent and nonzero
   (`a (t g a) t = g`).
-/

namespace FIPotent

variable {R : Type u} [Ring R]

/-- **Steps 1–2.**  In a left FI-injective ring in which idempotents lift modulo `J`, every
`a ∉ J` has a nonzero idempotent in `a R`. -/
theorem exists_idempotent_mul (hL : P_108.left R) (h26 : P_26 R) {a : R}
    (ha : a ∉ Ring.jacobson R) : ∃ t : R, IsIdempotentElem (a * t) ∧ a * t ≠ 0 := by
  obtain ⟨c, ⟨s, rfl⟩, hcc, hcJ, -, -⟩ := FISemilocal.exists_shift_of_not_mem hL ha
  set c := a * s with hc
  -- lift `c̄`
  have hidem : IsIdempotentElem (Ideal.Quotient.mk (Ring.jacobson R) c) := by
    change _ * _ = _
    rw [← map_mul, Ideal.Quotient.eq]
    exact hcc
  obtain ⟨f, hf, hfc⟩ := h26 _ hidem
  have hfcJ : f - c ∈ Ring.jacobson R := Ideal.Quotient.eq.mp hfc
  have hf0 : f ≠ 0 := fun h0 => hcJ (by
    have := (Ring.jacobson R).neg_mem hfcJ
    rwa [h0, zero_sub, neg_neg] at this)
  set j := c - f with hj
  have hjJ : j ∈ Ring.jacobson R := by
    have := (Ring.jacobson R).neg_mem hfcJ
    rwa [neg_sub] at this
  have hfjf : f * j * f ∈ Ring.jacobson R :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hjJ)
  have hU : IsUnit (1 + f * j * f) := by
    have := TauCeti.Ring.isUnit_one_sub_of_mem_jacobson ((Ring.jacobson R).neg_mem hfjf)
    rwa [sub_neg_eq_add] at this
  set U := hU.unit with hUdef
  set v : R := ((U⁻¹ : Rˣ) : R) with hv
  have hUval : (U : R) = 1 + f * j * f := rfl
  have hfU : f * (U : R) = (U : R) * f := by
    rw [hUval, mul_add, add_mul, mul_one, one_mul, ← mul_assoc, ← mul_assoc, hf.eq,
      mul_assoc (f * j) f f, hf.eq]
  have hvU : v * (U : R) = 1 := Units.inv_mul U
  have hUv : (U : R) * v = 1 := Units.mul_inv U
  have hfv : f * v = v * f := by
    calc f * v = v * (U : R) * (f * v) := by rw [hvU, one_mul]
      _ = v * (f * (U : R)) * v := by rw [hfU]; simp only [mul_assoc]
      _ = v * f := by rw [mul_assoc, mul_assoc, hUv, mul_one]
  have hfcf : f * c * f = f * (U : R) := by
    have hc' : c = f + j := by rw [hj]; abel
    rw [hc', hUval, mul_add, add_mul, hf.eq, hf.eq, mul_add, mul_one, ← mul_assoc,
      ← mul_assoc f f j, hf.eq]
  -- `f v c f = f`
  have key : f * v * c * f = f := by
    calc f * v * c * f = v * (f * c * f) := by rw [hfv]; simp only [mul_assoc]
      _ = v * (f * (U : R)) := by rw [hfcf]
      _ = f := by rw [hfU, ← mul_assoc, hvU, one_mul]
  refine ⟨s * f * v, ?_, ?_⟩
  · change a * (s * f * v) * (a * (s * f * v)) = a * (s * f * v)
    calc a * (s * f * v) * (a * (s * f * v)) = c * (f * v * c * f) * v := by
          rw [hc]; simp only [mul_assoc]
      _ = a * (s * f * v) := by rw [key, hc]; simp only [mul_assoc]
  · intro h0
    apply hf0
    calc f = f * (U : R) * v := by rw [mul_assoc, hUv, mul_one]
      _ = f * c * f * v := by rw [hfcf]
      _ = f * (a * (s * f * v)) := by rw [hc]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero]

/-- **T_100653, `I₀` part (left-handed).** -/
theorem P_48_of_P_108_left (hL : P_108.left R) (h26 : P_26 R) : P_48 R := by
  intro I hI
  obtain ⟨a, haI, haJ⟩ := Set.not_subset.mp hI
  obtain ⟨t, hg, hg0⟩ := exists_idempotent_mul hL h26 haJ
  set g := a * t with hgdef
  refine ⟨t * g * a, I.mul_mem_left _ haI, ?_, fun h0 => hg0 ?_⟩
  · change t * g * a * (t * g * a) = t * g * a
    calc t * g * a * (t * g * a) = t * (g * (a * t) * g) * a := by simp only [mul_assoc]
      _ = t * g * a := by rw [← hgdef, hg.eq, hg.eq]
  · calc g = g * g * g := by rw [hg.eq, hg.eq]
      _ = a * (t * g * a) * t := by rw [hgdef]; simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]

end FIPotent

variable {R : Type u} [Ring R]

/-- **T_100653, left-handed version** (`2:108 ∧ 0:26 ⟹ 0:146`). -/
theorem T_100653_left : P_108.left R ∧ P_26 R → P_146 R := by
  rintro ⟨hL, h26⟩
  refine ⟨FIPotent.P_48_of_P_108_left hL h26, fun x hx => ?_⟩
  obtain ⟨e, he, hex⟩ := h26 _ hx
  exact ⟨e, he, hex⟩

/-- **T_100653** (matching `T_100653/LOG.yaml`, side codes `3:108 ∧ 0:26 ⟹ 0:146`):
*right FI-injective ∧ lift/rad ⟹ potent.* -/
@[dart_ring_theorem]
theorem T_100653 : P_108.right R ∧ P_26 R → P_146 R := by
  rintro ⟨hR, h26⟩
  exact (SymmetricRingProperty.symmetric_iff R P_146).mpr
    (T_100653_left (R := Rᵐᵒᵖ) ⟨hR, (SymmetricRingProperty.symmetric_iff R P_26).mp h26⟩)

end DartLean
