module

public import DartLean.Slop.Rings.R_209.Def
public import DartLean.Slop.Socle.SubringPiFieldSocle
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_209_nilpotents_eq : nilpotents R_209 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_209_jacobson_eq : Ring.jacobson R_209 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨y, hy⟩ := R_209_isVonNeumannRegular x
  have he : IsIdempotentElem (y * x) := by
    have : (y * x) * (y * x) = y * (x * y * x) := by ring
    rw [IsIdempotentElem, this, ← hy]
  have hzero : y * x = 0 := eq_zero_of_isIdempotentElem_of_mem_jacobson he
    (Ideal.mul_mem_left _ _ hx)
  calc x = x * y * x := hy
    _ = x * (y * x) := by ring
    _ = 0 := by rw [hzero, mul_zero]

@[dart_ring_fact]
theorem R_209_singularIdeal_eq : singularIdeal R_209 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_209_isLeftNonsingular

@[dart_ring_fact]
theorem R_209_singularIdeal_op_eq : singularIdeal R_209ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp
    (isLeftNonsingular_of_isReduced inferInstance)


/-- DART's `SUBSET_000008` (left socle) for `RING_000209`: `⊕ ℚ`, the finitely supported
sequences (`SubringPiSocle.socle_eq`; every `Pi.single i c` is eventually `0`). -/
@[dart_ring_fact]
theorem R_209_socle_eq : Ring.socle R_209 = SubringPiSocle.finsupp evConstSubring :=
  SubringPiSocle.socle_eq fun i c => ⟨0, i + 1, fun j (hj : i + 1 ≤ j) => by
    simp [show j ≠ i by omega]⟩

/-- DART's `SUBSET_000007` (right socle) for `RING_000209`: `R_209` is commutative, so the right
socle is the `op`-image of `⊕ ℚ`. -/
@[dart_ring_fact]
theorem R_209_socle_op_eq :
    Ring.socle R_209ᵐᵒᵖ =
      (SubringPiSocle.finsupp evConstSubring).map
        (RingEquiv.toOpposite R_209 : R_209 →+* R_209ᵐᵒᵖ) := by
  rw [socle_op_eq_map_toOpposite, R_209_socle_eq]

/-- The idempotents of the eventually-constant rational sequences are the `0/1` sequences. -/
theorem R_209_mem_idempotents_iff (x : R_209) :
    x ∈ idempotents R_209 ↔ ∀ i, x.val i = 0 ∨ x.val i = 1 :=
  isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- `idempotents R_209` as a set (`R_209_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_209_idempotents_eq :
    (idempotents R_209 : Set R_209) = {x : R_209 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun y => R_209_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_209_units_eq : units R_209 = {x | ∀ n, x.val n ≠ 0} := by
  ext x
  constructor
  · intro hx n
    have : IsUnit (x.val n) := (hx : IsUnit x).map
      ((Pi.evalRingHom (fun _ : ℕ => ℚ) n).comp (Subring.subtype evConstSubring))
    simpa [isUnit_iff_ne_zero] using this
  · intro h
    refine IsUnit.of_mul_eq_one (⟨fun n => (x.val n)⁻¹, x.property.inv⟩ : R_209) (Subtype.ext (funext fun n => ?_))
    change x.val n * (x.val n)⁻¹ = 1
    exact mul_inv_cancel₀ (h n)

@[dart_ring_fact]
theorem R_209_zeroDivisors_eq : zeroDivisors R_209 = {x | ∃ n, x.val n = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (fun h => hy (Subtype.ext h) : y.val ≠ 0)
    refine ⟨n, ?_⟩
    have h1 : y.val n * x.val n = 0 := congrFun (congrArg Subtype.val hyx) n
    exact (mul_eq_zero.mp h1).resolve_left hn
  · rintro ⟨n, hn⟩
    refine ⟨⟨Pi.single n 1, ⟨0, n + 1, fun i hi => ?_⟩⟩, ?_, ?_⟩
    · exact Pi.single_eq_of_ne (by omega) _
    · intro h
      have h1 : (Pi.single n (1 : ℚ) : ℕ → ℚ) n = (0 : ℕ → ℚ) n :=
        congrFun (congrArg Subtype.val h) n
      simp at h1
    · refine Subtype.ext (funext fun i => ?_)
      change (Pi.single n (1 : ℚ) : ℕ → ℚ) i * x.val i = 0
      by_cases hi : i = n
      · subst hi; simp [hn]
      · simp [hi]

end DartLean
