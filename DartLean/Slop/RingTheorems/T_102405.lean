module

public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Injectivity.PInjective
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.RingTheorems.T_100855
public import DartLean.Slop.RingTheorems.T_101139
public import DartLean.Slop.RingTheorems.T_146
public import DartLean.Slop.RingTheorems.T_160

@[expose] public section

/-! # Abelian left FI-injective `I₀` rings have the left unique generator property

All idempotents are central.  Write `J` for the Jacobson radical.

1. For every `w` some `d` has `w d = w`, and `h d = 0` for every idempotent `h` with `h w = 0`
   (`exists_shift`): FI-injectivity extends the projection onto `R w` along the left ideal of
   elements fixed by such an `h`.
2. If for every `x ∉ J` some nonzero idempotent of `R x R` kills `w`, then `w = 0`
   (`eq_zero_of_dense`).  If the `d` of step 1 is not in `J`, such an `h ∈ R d R` satisfies
   `h d = 0`, so `h = h² = 0`.  If `d ∈ J`, use `w (1 - d) = 0`.
3. For every `b` there is an idempotent `e` with `b e = b` such that every idempotent killing `b`
   kills `e` (`exists_cover`).  Let `c` be the `d` of step 1 for `w = b`.  For `x ∉ J` there is a
   nonzero idempotent `h ∈ R x R` with `h c = 0` or `h (1 - c) ∈ J`.  By step 2, `x c² = 0`
   implies `x c = 0`, so `c = c² z` by P-injectivity.  Take `e = c z`; step 2 gives `e = e²`.
4. If `a = v b` and `b = w a`, then `(1 - w v) e ∈ J` by the `I₀` condition.  So
   `u = v e + (1 - e)` is left invertible, hence a unit, and `u b = a`.

No published source is known; this is this project's own proof.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace AbelianFIUGP

/-- The left ideal of elements fixed by some idempotent that kills `w`. -/
def fixedByKiller (hab : P_40 R) (w : R) : Ideal R where
  carrier := {x | ∃ h : R, IsIdempotentElem h ∧ h * w = 0 ∧ h * x = x}
  zero_mem' := ⟨0, .zero, zero_mul _, mul_zero _⟩
  add_mem' := by
    rintro x y ⟨h, hh, hw, hx⟩ ⟨k, hk, kw, hy⟩
    have hc : h * k = k * h := hab h hh k
    refine ⟨1 - (1 - h) * (1 - k), ?_, ?_, ?_⟩
    · exact (hh.one_sub.mul_of_commute (hab _ hh.one_sub _) hk.one_sub).one_sub
    · calc _ = h * w + k * w - h * (k * w) := by noncomm_ring
        _ = 0 := by rw [hw, kw]; simp
    · calc _ = h * x + k * x - h * k * x + (h * y + k * y - h * (k * y)) := by noncomm_ring
        _ = x + y := by rw [hc, mul_assoc, hx, hy]; abel
  smul_mem' r x := by
    rintro ⟨h, hh, hw, hx⟩
    exact ⟨h, hh, hw, by rw [smul_eq_mul, ← mul_assoc, hab h hh r, mul_assoc, hx]⟩

theorem exists_shift (hab : P_40 R) (hFI : P_108.left R) (w : R) :
    ∃ d : R, w * d = w ∧ ∀ h : R, IsIdempotentElem h → h * w = 0 → h * d = 0 := by
  have hdisj : Disjoint (fixedByKiller hab w) (Ideal.span {w}) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨h, hh, hw, hx⟩ hxw
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hxw
    rw [← hx, ← mul_assoc, hab h hh s, mul_assoc, hw, mul_zero]
  obtain ⟨d, h1, h2⟩ := FIInjective.exists_mul_of_disjoint hFI hdisj
    (Submodule.fg_span_singleton w)
  exact ⟨d, h2 w (Ideal.mem_span_singleton_self w), fun h hh hw => h1 h ⟨h, hh, hw, hh.eq⟩⟩

theorem eq_zero_of_dense (hab : P_40 R) (hFI : P_108.left R) {w : R}
    (H : ∀ x : R, x ∉ Ring.jacobson R → ∃ r s : R, IsIdempotentElem (r * x * s) ∧
      r * x * s ≠ 0 ∧ r * x * s * w = 0) : w = 0 := by
  obtain ⟨d, hwd, hd⟩ := exists_shift hab hFI w
  by_cases hdJ : d ∈ Ring.jacobson R
  · refine (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hdJ).mul_left_eq_zero.mp ?_
    rw [mul_sub, mul_one, hwd, sub_self]
  · obtain ⟨r, s, hh, h0, hw⟩ := H d hdJ
    refine absurd ?_ h0
    have hz := hd _ hh hw
    generalize hhdef : r * d * s = h at *
    calc h = h * (r * d * s) := by rw [hhdef, hh.eq]
      _ = h * r * d * s := by noncomm_ring
      _ = r * (h * d) * s := by rw [hab h hh r]; noncomm_ring
      _ = 0 := by rw [hz, mul_zero, zero_mul]

/-- Every `x ∉ J` has a nonzero idempotent in `R x R` on which `c` is `0` or `1` modulo `J`. -/
theorem exists_dichotomy (hab : P_40 R) (h48 : P_48 R) {b c : R} (hbc : b * c = b)
    (hc : ∀ h : R, IsIdempotentElem h → h * b = 0 → h * c = 0) {x : R}
    (hx : x ∉ Ring.jacobson R) :
    ∃ r s : R, IsIdempotentElem (r * x * s) ∧ r * x * s ≠ 0 ∧
      (r * x * s * c = 0 ∨ r * x * s * (1 - c) ∈ Ring.jacobson R) := by
  obtain ⟨r, hg, hg0⟩ := T100855.exists_idempotent h48 hx
  by_cases hJ : (1 - c) * (r * x) ∈ Ring.jacobson R
  · exact ⟨r, 1, by rwa [mul_one], by rwa [mul_one], .inr (by rwa [mul_one, hab _ hg])⟩
  · obtain ⟨f, hf, hf0, q, hq⟩ := ZornDual.exists_idempotent_mul h48 hJ
    have he : (1 - c) * r * x * q = f := by rw [hq]; noncomm_ring
    refine ⟨(1 - c) * r, q, by rwa [he], by rwa [he], .inl ?_⟩
    rw [he]
    refine hc f hf ?_
    calc f * b = b * ((1 - c) * (r * x) * q) := by rw [hab f hf b, hq]
      _ = (b - b * c) * (r * x * q) := by noncomm_ring
      _ = 0 := by rw [hbc, sub_self, zero_mul]

/-- Every `b` has a smallest central idempotent cover. -/
theorem exists_cover (hab : P_40 R) (hFI : P_108.left R) (h48 : P_48 R) (b : R) :
    ∃ e : R, IsIdempotentElem e ∧ b * e = b ∧
      ∀ h : R, IsIdempotentElem h → h * b = 0 → h * e = 0 := by
  obtain ⟨c, hbc, hc⟩ := exists_shift hab hFI b
  obtain ⟨z, hz⟩ := (P_95_iff R).mp (T_160 hFI) (c * c) c fun x hx => by
    refine eq_zero_of_dense hab hFI fun t ht => ?_
    obtain ⟨r, s, hh, h0, hor⟩ := exists_dichotomy hab h48 hbc hc ht
    refine ⟨r, s, hh, h0, ?_⟩
    generalize r * t * s = h at *
    rcases hor with hor | hor
    · rw [← mul_assoc, hab h hh x, mul_assoc, hor, mul_zero]
    · rw [hab h hh]
      refine (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hor).mul_left_eq_zero.mp ?_
      calc x * c * h * (1 - h * (1 - c)) = x * c * h - x * c * (h * h) * (1 - c) := by
            noncomm_ring
        _ = x * c * (h * c) := by rw [hh.eq]; noncomm_ring
        _ = x * (c * c) * h := by rw [hab h hh c]; noncomm_ring
        _ = 0 := by rw [hx, zero_mul]
  have hce : c * (1 - c * z) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hz, sub_self]
  have hbe : b * (c * z) = b := by
    calc b * (c * z) = b * c * c * z := by rw [hbc, mul_assoc]
      _ = b * (c * c * z) := by noncomm_ring
      _ = b := by rw [← hz, hbc]
  have hE : ∀ h : R, h * c = 0 → h * (c * z) = 0 := fun h hh => by
    rw [← mul_assoc, hh, zero_mul]
  refine ⟨c * z, ?_, hbe, fun h hh hb => hE h (hc h hh hb)⟩
  have hw : c * z * (1 - c * z) = 0 := by
    refine eq_zero_of_dense hab hFI fun t ht => ?_
    obtain ⟨r, s, hh, h0, hor⟩ := exists_dichotomy hab h48 hbc hc ht
    refine ⟨r, s, hh, h0, ?_⟩
    generalize r * t * s = h at *
    rcases hor with hor | hor
    · rw [← mul_assoc, hE h hor, zero_mul]
    · have h1 : h * (1 - c * z) = 0 := by
        refine (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hor).mul_right_eq_zero.mp ?_
        have hjh : h * (1 - c) * h = h * (1 - c) := by
          rw [mul_assoc, ← hab h hh (1 - c), ← mul_assoc, hh.eq]
        calc (1 - h * (1 - c)) * (h * (1 - c * z))
            = h * (1 - c * z) - h * (1 - c) * h * (1 - c * z) := by noncomm_ring
          _ = h * (c * (1 - c * z)) := by rw [hjh]; noncomm_ring
          _ = 0 := by rw [hce, mul_zero]
      rw [← mul_assoc, hab h hh, mul_assoc, h1, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at hw
  exact hw.symm

end AbelianFIUGP

open AbelianFIUGP

/-- An Abelian left FI-injective `I₀` ring has the left unique generator property. -/
@[dart_ring_theorem]
theorem T_102405 : P_40 R ∧ P_108.left R ∧ P_48 R → P_157.left R := by
  rintro ⟨hab, hFI, h48⟩ a b hset
  obtain ⟨v, hv⟩ : ∃ r, a = r * b := (Set.ext_iff.mp hset a).mp ⟨1, (one_mul a).symm⟩
  obtain ⟨w, hw⟩ : ∃ r, b = r * a := (Set.ext_iff.mp hset b).mpr ⟨1, (one_mul b).symm⟩
  obtain ⟨e, he, hbe, hcov⟩ := exists_cover hab hFI h48 b
  have hx : (1 - w * v) * b = 0 := by rw [sub_mul, one_mul, mul_assoc, ← hv, ← hw, sub_self]
  have hJ : (1 - w * v) * e ∈ Ring.jacobson R := by
    by_contra hJ
    obtain ⟨r, hg, hg0⟩ := T100855.exists_idempotent h48 hJ
    refine hg0 ?_
    have hge : r * ((1 - w * v) * e) * e = r * ((1 - w * v) * e) := by
      rw [mul_assoc r, mul_assoc _ e e, he.eq]
    rw [← hge]
    refine hcov _ hg ?_
    calc r * ((1 - w * v) * e) * b = r * ((1 - w * v) * (e * b)) := by noncomm_ring
      _ = 0 := by rw [hab e he b, hbe, hx, mul_zero]
  have : IsDedekindFiniteMonoid R := T_146 hab
  have huu : (w * e + (1 - e)) * (v * e + (1 - e)) = 1 - (1 - w * v) * e := by
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    calc _ = w * (e * v) * e + w * (e * (1 - e)) + ((1 - e) * v) * e + (1 - e) * (1 - e) := by
          noncomm_ring
      _ = w * v * (e * e) + w * (e * (1 - e)) + v * ((1 - e) * e) + (1 - e) * (1 - e) := by
          rw [hab e he v, hab _ he.one_sub v]; noncomm_ring
      _ = _ := by rw [h1, h2, he.eq, he.one_sub.eq]; noncomm_ring
  obtain ⟨t, ht⟩ := (TauCeti.Ring.isUnit_one_sub_of_mem_jacobson hJ).exists_left_inv
  rw [← huu, ← mul_assoc] at ht
  refine ⟨v * e + (1 - e), ⟨⟨_, _, mul_eq_one_comm.mp ht, ht⟩, rfl⟩, ?_⟩
  rw [add_mul, mul_assoc, hab e he b, hbe, sub_mul, one_mul, hab e he b, hbe, sub_self, add_zero]
  exact hv

/-- The right-handed form. -/
theorem T_102405_right : P_40 R ∧ P_108.right R ∧ P_48 R → P_157.right R :=
  fun ⟨hab, hFI, h48⟩ => T_102405 (R := Rᵐᵒᵖ)
    ⟨(P_40.symmetric_iff R).mp hab, hFI, (P_48.symmetric_iff R).mp h48⟩

end DartLean
