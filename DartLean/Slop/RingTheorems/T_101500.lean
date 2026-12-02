module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Injectivity.PInjective
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101500` — right Bézout, left P-injective, left McCoy ⟹ right quasi-duo

**Statement.** *"ring is Bezout on the right AND ring is principally injective on the left AND
ring is McCoy on the left ===> ring is quasi-duo on the right"* (`T_101500/LOG.yaml`).

Write `l(X)` for left annihilators. Put `b = 1 + p c`.

1. *Left McCoy gives `l(p²) ∩ l(b) = 0`.* If `v ≠ 0` has `v p² = 0` and `v b = 0`, then
   `f = -vp + vX` and `g = p + bX` are nonzero with `f g = 0`: the coefficients of `f g` are
   `-vp²`, `vp - vpb = -vp²c` and `vb`. A constant `t` with `t g = 0` has `t p = t b = 0`, so
   `t = t b - t p c = 0`. This contradicts left McCoy.
2. *The right ideal `p² R + b R` is `R`.* Right Bézout makes it `aR`. Then `l(a) ⊆ l(p²) ∩ l(b)`
   is zero, and left principal injectivity (`r(l(a)) = aR`, `P_95_iff`) gives `1 ∈ aR`.
3. *Right quasi-duo.* Let `M` be a maximal right ideal and `m ∈ M`, `r ∈ R` with `r m ∉ M`.
   Maximality gives `r m t + i = 1` with `i ∈ M`. Put `a = m t ∈ M`, so `r a = 1 - i`.
   With `p = -r + a r r` and `c = a` one checks `r p = -(i r r) ∈ M`, hence
   `p² = -(r p) + a (r r p) ∈ M` and `1 + p c = i + a (r r a) ∈ M`. Step 2 puts `1` in `M`.

Step 3 is a direct elementwise form of the density argument: it is the easy implication
"`p² R + (1 + p c) R = R` for all `p, c` ⟹ right quasi-duo". The elements are built by hand,
so no density theorem is needed.

No published source for the implication is known.
-/

open MulOpposite Polynomial

namespace T_101500_aux

/-- If `A p² + A (1 + c p) = A` for all `p, c`, then every maximal left ideal of `A` is
two-sided. This is the left-handed form of step 3. -/
theorem P_96_left_of_unimodular {A : Type u} [Ring A]
    (h : ∀ p c : A, ∃ x y : A, x * (p * p) + y * (1 + c * p) = 1) : P_96.left A := by
  intro I hI m hm r
  by_contra hmr
  obtain ⟨t, i, hi, hti⟩ := hI.exists_inv hmr
  set a := t * m with ha_def
  have ha : a ∈ I := I.mul_mem_left t hm
  have har : a * r = 1 - i := by rw [← hti, ha_def]; noncomm_ring
  set p := -r + r * r * a with hp_def
  have hpr : p * r = -(r * r * i) := by
    rw [show p * r = -(r * r) + r * r * (a * r) by rw [hp_def]; noncomm_ring, har]
    noncomm_ring
  have hprI : p * r ∈ I := by rw [hpr]; exact I.neg_mem (I.mul_mem_left _ hi)
  have hpp : p * p ∈ I := by
    have : p * p = -(p * r) + (p * r * r) * a := by
      rw [show p * p = p * (-r + r * r * a) from congrArg (p * ·) hp_def]
      noncomm_ring
    rw [this]
    exact I.add_mem (I.neg_mem hprI) (I.mul_mem_left _ ha)
  have hcp : 1 + a * p ∈ I := by
    have : 1 + a * p = i + (a * r * r) * a := by
      rw [show 1 + a * p = 1 - a * r + a * r * r * a by rw [hp_def]; noncomm_ring, har]
      noncomm_ring
    rw [this]
    exact I.add_mem hi (I.mul_mem_left _ ha)
  obtain ⟨x, y, hxy⟩ := h p a
  exact hI.ne_top ((I.eq_top_iff_one).mpr
    (hxy ▸ I.add_mem (I.mul_mem_left _ hpp) (I.mul_mem_left _ hcp)))

variable {R : Type u} [Ring R]

/-- Step 1: in a left McCoy ring, `l(p²) ∩ l(1 + p c) = 0`. -/
theorem eq_zero_of_mul_sq_eq_zero (h156 : P_156.left R) {p c v : R} (h1 : v * (p * p) = 0)
    (h2 : v * (1 + p * c) = 0) : v = 0 := by
  by_contra hv
  set b := 1 + p * c with hb
  have e3 : v * p * b = v * p := by
    rw [hb, mul_add, mul_one, ← mul_assoc, mul_assoc v p p, h1, zero_mul, add_zero]
  set f : R[X] := -C (v * p) + C v * X with hf
  set g : R[X] := C p + C b * X with hg
  have hf0 : f ≠ 0 := by
    intro h
    exact hv (by simpa [hf, coeff_C] using congrArg (fun q => q.coeff 1) h)
  have hg0 : g ≠ 0 := by
    intro h
    have h0 : p = 0 := by simpa [hg, coeff_C] using congrArg (fun q => q.coeff 0) h
    have h1' : b = 0 := by simpa [hg, coeff_C] using congrArg (fun q => q.coeff 1) h
    have h10 : (1 : R) = 0 := by
      rw [hb, h0] at h1'
      simpa using h1'
    apply hv
    rw [← mul_one v, h10, mul_zero]
  have hfg : f * g = 0 := by
    have hX : ∀ s : R, (X : R[X]) * C s = C s * X := fun s => X_mul_C s
    have : f * g = -C (v * p * p) + C (v * p - v * p * b) * X + C (v * b) * X * X := by
      rw [hf, hg]
      simp only [map_sub, map_mul]
      rw [add_mul, mul_add, mul_add, mul_assoc (C v) X, hX, mul_assoc (C v) X, ← mul_assoc X,
        hX]
      noncomm_ring
    rw [this, mul_assoc v p p, h1, e3, sub_self, h2]
    simp
  obtain ⟨t, ht, htg⟩ := h156 f g hf0 hg0 hfg
  have h0 : t * p = 0 := by simpa [hg, coeff_C] using congrArg (fun q => q.coeff 0) htg
  have h1' : t * b = 0 := by simpa [hg, coeff_C] using congrArg (fun q => q.coeff 1) htg
  apply ht
  have : t = t * b - t * p * c := by rw [hb]; noncomm_ring
  rw [this, h1', h0, zero_mul, sub_zero]

/-- Steps 1–2: right Bézout, left P-injective and left McCoy make `p² R + (1 + p c) R = R`. -/
theorem unimodular (h67 : P_67.right R) (h95 : P_95.left R) (h156 : P_156.left R) (p c : R) :
    ∃ x y : R, p * p * x + (1 + p * c) * y = 1 := by
  have : IsBezout Rᵐᵒᵖ := h67
  set J : Ideal Rᵐᵒᵖ := Ideal.span {op (p * p), op (1 + p * c)} with hJ
  have hfg : J.FG := Submodule.fg_span (Set.toFinite _)
  obtain ⟨a', ha'⟩ := (IsBezout.isPrincipal_of_FG J hfg).principal
  have hmem1 : op (p * p) ∈ J := Ideal.subset_span (by simp)
  have hmem2 : op (1 + p * c) ∈ J := Ideal.subset_span (by simp)
  rw [ha', Ideal.mem_span_singleton'] at hmem1 hmem2
  obtain ⟨z, hz⟩ := hmem1
  obtain ⟨w, hw⟩ := hmem2
  have ha'J : a' ∈ J := by rw [ha']; exact Ideal.mem_span_singleton_self a'
  obtain ⟨u, u', huu⟩ := Ideal.mem_span_pair.mp ha'J
  -- `a = unop a'` has zero left annihilator.
  have hann : ∀ v : R, v * unop a' = 0 → v = 0 := by
    intro v hv
    apply eq_zero_of_mul_sq_eq_zero h156
    · have := congrArg unop hz
      simp only [unop_mul, unop_op] at this
      rw [← this, ← mul_assoc, hv, zero_mul]
    · have := congrArg unop hw
      simp only [unop_mul, unop_op] at this
      rw [← this, ← mul_assoc, hv, zero_mul]
  obtain ⟨e, he⟩ := (P_95_iff R).mp h95 (unop a') 1 (fun v hv => by rw [hann v hv, zero_mul])
  refine ⟨unop u * e, unop u' * e, ?_⟩
  have := congrArg unop huu
  simp only [unop_add, unop_mul, unop_op] at this
  calc p * p * (unop u * e) + (1 + p * c) * (unop u' * e)
      = (p * p * unop u + (1 + p * c) * unop u') * e := by noncomm_ring
    _ = 1 := by rw [this, he]

end T_101500_aux

open T_101500_aux

variable {R : Type u} [Ring R]

/-- **T_101500** (matching `T_101500/LOG.yaml`, side codes `3:67 ∧ 2:95 ∧ 2:156 ⟹ 3:96`):
*right Bézout ∧ left principally injective ∧ left McCoy ⟹ right quasi-duo.* -/
@[dart_ring_theorem]
theorem T_101500 : P_67.right R ∧ P_95.left R ∧ P_156.left R → P_96.right R := by
  rintro ⟨h67, h95, h156⟩
  apply P_96_left_of_unimodular (A := Rᵐᵒᵖ)
  intro p c
  obtain ⟨x, y, h⟩ := unimodular h67 h95 h156 (unop p) (unop c)
  refine ⟨op x, op y, ?_⟩
  apply unop_injective
  simp only [unop_add, unop_mul, unop_op, unop_one]
  refine Eq.trans ?_ h
  noncomm_ring

/-- Mirror of `T_101500`: *left Bézout ∧ right principally injective ∧ right McCoy ⟹ left
quasi-duo.* -/
theorem T_101500_mirror : P_67.left R ∧ P_95.right R ∧ P_156.right R → P_96.left R := by
  rintro ⟨h67, h95, h156⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_101500 (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h67, h95, h156⟩)

end DartLean
