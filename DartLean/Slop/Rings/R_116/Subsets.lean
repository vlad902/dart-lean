module

public import DartLean.Slop.Rings.R_116.Def
public import DartLean.Slop.Rings.R_116.P_157
public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Socle.SocleReduced

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_116_nilpotents_eq : nilpotents R_116 = {0} := by
  ext a
  simp only [nilpotents, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.eq_zero, fun h ↦ h ▸ IsNilpotent.zero⟩

/-- The only idempotents of `R_116` are `0` and `1`: the plane and the line are glued at the
origin, so an idempotent cannot be `0` on one and `1` on the other. -/
@[dart_ring_fact]
theorem R_116_idempotents_eq : idempotents R_116 = {0, 1} := by
  ext a
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ha'
    have ha : IsIdempotentElem a := ha'
    obtain ⟨f, rfl⟩ := π_116_surjective a
    have hP : IsIdempotentElem (toPlane_116 (π_116 f)) := by
      change _ * _ = _; rw [← map_mul, ha]
    have hL : IsIdempotentElem (toLine_116 (π_116 f)) := by
      change _ * _ = _; rw [← map_mul, ha]
    have hev : MvPolynomial.eval (0 : Fin 3 → ℚ) (σ_116 f)
        = MvPolynomial.eval (0 : Fin 3 → ℚ) (τ_116 f) := by
      rw [eval_zero_σ_116, eval_zero_τ_116]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hP with hP0 | hP1 <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp hL with hL0 | hL1
    · left
      exact eq_zero_of_toPlane_toLine hP0 hL0
    · exfalso
      rw [toPlane_116_π] at hP0
      rw [toLine_116_π] at hL1
      rw [hP0, hL1] at hev
      simp at hev
    · exfalso
      rw [toPlane_116_π] at hP1
      rw [toLine_116_π] at hL0
      rw [hP1, hL0] at hev
      simp at hev
    · right
      have h1 : toPlane_116 (π_116 f - 1) = 0 := by rw [map_sub, map_one, hP1, sub_self]
      have h2 : toLine_116 (π_116 f - 1) = 0 := by rw [map_sub, map_one, hL1, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_toPlane_toLine h1 h2)
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- The Jacobson radical of `ℚ[x, y, z]/(xz, yz)` is zero: it is a Jacobson ring (a finitely
generated `ℚ`-algebra) and reduced. -/
@[dart_ring_fact]
theorem R_116_jacobson_eq : Ring.jacobson R_116 = ⊥ := by
  rw [← Ideal.jacobson_bot]
  exact IsJacobsonRing.out' _ Ideal.isRadical_bot

/-- Both singular ideals of `ℚ[x, y, z]/(xz, yz)` are zero: it is reduced. -/
@[dart_ring_fact]
theorem R_116_singularIdeal_eq : singularIdeal R_116 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

theorem R_116_forall_idempotent (e : R_116) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  simpa using (Set.ext_iff.mp R_116_idempotents_eq e).mp he

/-- `R_116` has no minimal ideals — the input needed for both `socle R_116 = ⊥` and for
`PROP_000107` (simple-injectivity), which holds vacuously. -/
theorem R_116_not_isAtom (p : Ideal R_116) : ¬ IsAtom p :=
  not_isAtom_of_isReduced R_116_forall_idempotent R_116_not_isField p

/-- The socle of `ℚ[x, y, z]/(xz, yz)` is zero. -/
@[dart_ring_fact]
theorem R_116_socle_eq : Ring.socle R_116 = ⊥ :=
  socle_eq_bot_of_isReduced R_116_forall_idempotent R_116_not_isField

theorem y_116_mul_z_116 : y_116 * z_116 = 0 := by
  rw [y_116, z_116, ← map_mul, π_116_eq_zero_iff, I_116]
  exact Ideal.subset_span (by simp)

/-- In the commutative ring `R_116`, `a` is a zero divisor iff it kills a nonzero element. -/
theorem R_116_mem_zeroDivisors_iff {a : R_116} : a ∈ zeroDivisors R_116 ↔ ∃ b ≠ 0, a * b = 0 := by
  simp only [Set.mem_ofPred_eq, mem_nonZeroDivisors_iff_right, not_forall, exists_prop]
  constructor
  · rintro ⟨b, hb, hb0⟩
    exact ⟨b, hb0, by rwa [mul_comm]⟩
  · rintro ⟨b, hb0, hb⟩
    exact ⟨b, by rwa [mul_comm], hb0⟩

/-- DART's `SUBSET_000009` (zero divisors) for `RING_000116` (`ℚ[x, y, z]/(xz, yz)`):
`(z) ∪ (x, y)`, the union of the two minimal primes.  `⊇`: `(z)` kills `x ≠ 0` and `(x, y)` kills
`z ≠ 0`.  `⊆`: if `fg = 0` with `g ≠ 0`, push into the two domains along `toPlane_116`
(kernel `(z)`) and `toLine_116` (kernel `(x, y)`); `g` survives in one of them, so `f` dies there. -/
@[dart_ring_fact]
theorem R_116_zeroDivisors_eq :
    zeroDivisors R_116 = (Ideal.span {z_116} : Set R_116) ∪ Ideal.span {x_116, y_116} := by
  ext a
  rw [R_116_mem_zeroDivisors_iff, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe]
  constructor
  · rintro ⟨b, hb0, hab⟩
    obtain ⟨f, rfl⟩ := π_116_surjective a
    have hP : toPlane_116 (π_116 f) = 0 ∨ toPlane_116 b = 0 :=
      mul_eq_zero.mp (by rw [← map_mul, hab, map_zero])
    have hL : toLine_116 (π_116 f) = 0 ∨ toLine_116 b = 0 :=
      mul_eq_zero.mp (by rw [← map_mul, hab, map_zero])
    rw [toPlane_116_π] at hP
    rw [toLine_116_π] at hL
    rcases hP with hP | hP
    · left
      have hf : f ∈ J_z := ker_σ_116 ▸ hP
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rcases hL with hL | hL
      · right
        have hf : f ∈ J_xy := ker_τ_116 ▸ hL
        obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hf
        rw [map_add, map_mul, map_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [x_116])))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [y_116])))
      · exact absurd (eq_zero_of_toPlane_toLine hP hL) hb0
  · rintro (h | h)
    · refine ⟨x_116, x_116_ne_zero, ?_⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp h
      rw [mul_assoc, mul_comm z_116, x_116_mul_z_116, mul_zero]
    · refine ⟨z_116, z_116_ne_zero, ?_⟩
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp h
      rw [add_mul, mul_assoc, mul_assoc, x_116_mul_z_116, y_116_mul_z_116, mul_zero, mul_zero,
        add_zero]

open MvPolynomial in
/-- The units of `ℚ[x, y, z]/(xz, yz)` are the nonzero constants: on each of the two components
(plane and line) a unit is a constant, namely its value at the origin. -/
theorem R_116_mem_units_iff (a : R_116) :
    a ∈ units R_116 ↔ ∃ c : ℚ, c ≠ 0 ∧ a = π_116 (C c) := by
  constructor
  · intro hu
    refine ⟨ev0_116 a, (hu.map ev0_116).ne_zero, ?_⟩
    have comp : ∀ (φ : R_116 →+* MvPolynomial (Fin 3) ℚ),
        (∀ x, MvPolynomial.eval 0 (φ x) = ev0_116 x) → φ (π_116 (C (ev0_116 a))) = C (ev0_116 a) →
        φ (a - π_116 (C (ev0_116 a))) = 0 := by
      intro φ hφ hφc
      obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := φ a)).mp (hu.map φ)
      have hr' : r = ev0_116 a := by rw [← hφ, hr, eval_C]
      rw [map_sub, hφc, hr, hr', sub_self]
    have hPc : toPlane_116 (π_116 (C (ev0_116 a))) = C (ev0_116 a) := by
      rw [toPlane_116_π, σ_116, aeval_C]; rfl
    have hLc : toLine_116 (π_116 (C (ev0_116 a))) = C (ev0_116 a) := by
      rw [toLine_116_π, τ_116, aeval_C]; rfl
    exact sub_eq_zero.mp (eq_zero_of_toPlane_toLine (comp _ R_116_eval_toPlane hPc)
      (comp _ R_116_eval_toLine hLc))
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (π_116.comp C)

open MvPolynomial in
/-- `units R_116` as a set (`R_116_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_116_units_eq :
    (units R_116 : Set R_116) = {a : R_116 | ∃ c : ℚ, c ≠ 0 ∧ a = π_116 (C c)} :=
  Set.ext fun y => R_116_mem_units_iff (a := y)

end DartLean
