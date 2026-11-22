module

public import DartLean.Slop.Matrix.Corner
public import DartLean.Slop.Radicals.PrimitiveRing

@[expose] public section

namespace DartLean

universe u

/-! # A prime ring with a left primitive corner is left primitive

Let `T` be a prime ring (`a, b ≠ 0 ⟹ a T b ≠ 0`) and `h ≠ 0` an idempotent such that the corner
`F = hTh` is left primitive.  Then `T` is left primitive.

This is the corner lemma used for Bergman's ring `R_171`.
The textbook proof builds the simple module `Th ⊗_F N / U`; here it is done with left ideals only,
via `PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot`:

* take a maximal left ideal `m` of `F` with zero core (`PrimitiveRing.exists_isMaximal_core_eq_bot`);
* `L = {t ∈ T | h s t h ∈ m for all s ∈ T}` is a left ideal of `T`, proper since `h ∉ m`;
* `L` is maximal: if `h s x h ∉ m`, write `h = μ + f·(h s x h)` with `μ ∈ m`, `f ∈ F`; then
  `u = 1 - f s x` lies in `L` (`h s' u h = (h s' h)·μ`), so `1 = u + (f s)·x`;
* `L` has zero core: for `r ≠ 0`, primeness gives `s, t` with `q = h s r t h ≠ 0`, the zero core
  of `m` gives `f ∈ F` with `q f ∉ m`, and then `h s (r·(t f)) h = q f ∉ m`.
-/

namespace CornerPrimitive

open Corner

variable {T : Type u} [Ring T] {h : T}

/-- The left ideal `{t | ∀ s, h s t h ∈ m}` of `T` attached to a left ideal `m` of `hTh`. -/
def lift (hh : IsIdempotentElem h) (m : Ideal hh.Corner) : Ideal T where
  carrier := {t | ∀ s : T, proj hh (s * t) ∈ m}
  add_mem' {a b} ha hb s := by
    rw [mul_add, proj_add]
    exact m.add_mem (ha s) (hb s)
  zero_mem' s := by rw [mul_zero, proj_zero]; exact m.zero_mem
  smul_mem' c t ht s := by
    rw [smul_eq_mul, ← mul_assoc]
    exact ht (s * c)

theorem mem_lift (hh : IsIdempotentElem h) (m : Ideal hh.Corner) (t : T) :
    t ∈ lift hh m ↔ ∀ s : T, proj hh (s * t) ∈ m := Iff.rfl

/-- `h s' (1 - f s x) h = (h s' h) (h - f (h s x h))` for `f ∈ hTh`. -/
theorem proj_mul_one_sub (hh : IsIdempotentElem h) (f : hh.Corner) (s s' x : T) :
    proj hh (s' * (1 - f.val * s * x)) = proj hh s' * (1 - f * proj hh (s * x)) := by
  refine Subtype.ext ?_
  have h1 : h * f.val = f.val := mul_val hh f
  have h2 : f.val * h = f.val := val_mul hh f
  have hhh : h * h = h := hh.eq
  change h * (s' * (1 - f.val * s * x)) * h = h * s' * h * (h - f.val * (h * (s * x) * h))
  calc h * (s' * (1 - f.val * s * x)) * h
      = h * s' * h - h * s' * f.val * s * x * h := by noncomm_ring
    _ = h * s' * (h * h) - h * s' * (h * (f.val * h)) * s * x * h := by rw [hhh, h2, h1]
    _ = h * s' * h * (h - f.val * (h * (s * x) * h)) := by noncomm_ring

/-- **Corner lemma.** A prime ring with a nonzero idempotent `h` whose corner `hTh` is left
primitive is itself left primitive. -/
theorem P_74_left_of_corner (hh : IsIdempotentElem h) (hne : h ≠ 0)
    (hprime : ∀ a b : T, a ≠ 0 → b ≠ 0 → ∃ c, a * c * b ≠ 0)
    (hC : P_74.left hh.Corner) : P_74.left T := by
  obtain ⟨m, hm, hcore⟩ := PrimitiveRing.exists_isMaximal_core_eq_bot hC
  obtain ⟨hm1, hmax⟩ := Ideal.isMaximal_iff.mp hm
  have hproj1 : proj hh (1 * 1) = 1 :=
    Subtype.ext (by change h * (1 * 1) * h = h; rw [mul_one, mul_one, hh.eq])
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot
    (m := lift hh m) (Ideal.isMaximal_iff.mpr ⟨fun h1 => hm1 (hproj1 ▸ h1 1), ?_⟩) ?_
  · intro J x hLJ hxL hxJ
    rw [mem_lift] at hxL
    push Not at hxL
    obtain ⟨s, hs⟩ := hxL
    -- `m + F·q = F` for `q = h s x h ∉ m`.
    have hsup : (1 : hh.Corner) ∈ m ⊔ Submodule.span hh.Corner {proj hh (s * x)} := by
      obtain ⟨-, hm2⟩ := Ideal.isMaximal_iff.mp hm
      refine hm2 _ (proj hh (s * x)) le_sup_left hs (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))
    obtain ⟨μ, hμ, ν, hν, hμν⟩ := Submodule.mem_sup.mp hsup
    obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hν
    have hu : 1 - f.val * s * x ∈ lift hh m := by
      intro s'
      rw [proj_mul_one_sub]
      have : (1 : hh.Corner) - f * proj hh (s * x) = μ := by
        rw [← hμν, smul_eq_mul]; abel
      rw [this]
      exact m.smul_mem _ hμ
    have h1 : (1 : T) = (1 - f.val * s * x) + (f.val * s) • x := by
      rw [smul_eq_mul, mul_assoc f.val, ← mul_assoc]; abel
    rw [h1]
    exact J.add_mem (hLJ hu) (J.smul_mem _ hxJ)
  · intro r hr
    obtain ⟨s, hs⟩ := hprime h r hne hr
    obtain ⟨t, ht⟩ := hprime (h * s * r) h hs hne
    have hq : proj hh (s * r * t) ≠ 0 := by
      intro h0
      apply ht
      have := congrArg Subtype.val h0
      change h * (s * r * t) * h = 0 at this
      simpa [mul_assoc] using this
    obtain ⟨f, hf⟩ := hcore _ hq
    refine ⟨t * f.val, fun hmem => hf ?_⟩
    have heq : proj hh (s * (r * (t * f.val))) = proj hh (s * r * t) * f := by
      refine Subtype.ext ?_
      have h1 : h * f.val = f.val := mul_val hh f
      have h2 : f.val * h = f.val := val_mul hh f
      change h * (s * (r * (t * f.val))) * h = h * (s * r * t) * h * f.val
      calc h * (s * (r * (t * f.val))) * h = h * s * r * t * (f.val * h) := by noncomm_ring
        _ = h * s * r * t * (h * f.val) := by rw [h1, h2]
        _ = h * (s * r * t) * h * f.val := by noncomm_ring
    rw [← heq]
    exact hmem s

end CornerPrimitive

end DartLean
