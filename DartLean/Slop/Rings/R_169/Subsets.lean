module

public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Ring
public import DartLean.Slop.Rings.R_169.P_21
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

open MvPolynomial in
/-- An element of `R_169` is a unit iff its image under `F` is a nonzero constant. -/
theorem R_169_mem_units_iff (r : R_169) :
    r ∈ units R_169 ↔ ∃ c : ℚ, c ≠ 0 ∧ R_169.F r = C c := by
  constructor
  · intro h
    obtain ⟨c, hc, hrc⟩ := isUnit_iff_eq_C_of_isReduced.mp (h.map R_169.F)
    exact ⟨c, hc.ne_zero, hrc⟩
  · rintro ⟨c, hc, h⟩
    exact R_169.isUnit_of_F_eq_C h hc

open MvPolynomial in
/-- `units R_169` as a set (`R_169_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_169_units_eq :
    (units R_169 : Set R_169) = {r : R_169 | ∃ c : ℚ, c ≠ 0 ∧ R_169.F r = C c} :=
  Set.ext fun y => R_169_mem_units_iff (r := y)

namespace R_169

theorem mem_span_γ_of_isNilpotent {r : R_169} (h : IsNilpotent r) :
    r ∈ Ideal.span ({γ_R169} : Set R_169) := by
  rw [← F_eq_zero_iff]
  exact (h.map F).eq_zero

theorem mul_eq_zero_iff_of_ε_ne_zero {x : R_169} (hx : ε x ≠ 0) {y : R_169} :
    y * x = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_mul]⟩
  have hFx : F x ≠ 0 := fun h0 => hx (by rw [ε_eq, h0, map_zero])
  have hFy : F y = 0 := by
    have := congrArg F h
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hFx
  obtain ⟨c, rfl⟩ := mem_span_γ.mp ((F_eq_zero_iff y).mp hFy)
  rw [mul_assoc, γ_mul, ← mul_assoc, ← map_mul] at h
  rw [κ_mul_γ_eq_zero h |> (mul_eq_zero.mp · |>.resolve_right hx), map_zero, zero_mul]

end R_169

open R_169

/-- **Jacobson radical** (`SUB_1`) of `RING_000169`: the minimal ideal `ℚγ = ker F`. -/
@[dart_ring_fact]
theorem R_169_jacobson_eq : Ring.jacobson R_169 = Ideal.span ({γ_R169} : Set R_169) := by
  refine le_antisymm (fun x hx => mem_span_γ_of_mem_jacobson hx) fun x hx => ?_
  rw [Ring.mem_jacobson_iff]
  intro y
  exact (isNilpotent_of_mem_span (Ideal.mul_mem_right y _ hx)).isUnit_add_one

/-- **Nilpotents** (`SUB_3`) of `RING_000169`: the minimal ideal `ℚγ`. -/
@[dart_ring_fact]
theorem R_169_nilpotents_eq :
    nilpotents R_169 = (Ideal.span ({γ_R169} : Set R_169) : Set R_169) := by
  ext r
  exact ⟨mem_span_γ_of_isNilpotent, isNilpotent_of_mem_span⟩

/-- **Prime radical** (`SUB_11`) of `RING_000169`: the minimal ideal `ℚγ`. -/
theorem R_169_mem_primeRadical_iff (r : R_169) :
    r ∈ primeRadical R_169 ↔ r ∈ Ideal.span ({γ_R169} : Set R_169) := by
  have h := congrArg (r ∈ ·) (primeRadical_eq_nilpotents_of_commRing (R := R_169))
  simp only [SetLike.mem_coe] at h
  rw [h]
  exact ⟨mem_span_γ_of_isNilpotent, isNilpotent_of_mem_span⟩

/-- `primeRadical R_169` as a set (`R_169_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_169_primeRadical_eq :
    (primeRadical R_169 : Set R_169) = {r : R_169 | r ∈ Ideal.span ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_169_mem_primeRadical_iff (r := y)

/-- **Zero divisors** (`SUB_9`) of `RING_000169`: the elements with zero constant term,
i.e. the annihilator `ker ε` of `γ`. -/
theorem R_169_mem_zeroDivisors_iff (r : R_169) : r ∈ zeroDivisors R_169 ↔ ε r = 0 := by
  constructor
  · intro h
    by_contra hr
    apply h
    exact mem_nonZeroDivisors_iff_right.mpr fun y hy => (mul_eq_zero_iff_of_ε_ne_zero hr).mp hy
  · intro hr hreg
    apply γ_R169_ne_zero
    refine (mem_nonZeroDivisors_iff_right.mp hreg) _ ?_
    rw [γ_mul, hr, map_zero, zero_mul]

/-- `zeroDivisors R_169` as a set (`R_169_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_169_zeroDivisors_eq :
    (zeroDivisors R_169 : Set R_169) = {r : R_169 | ε r = 0} :=
  Set.ext fun y => R_169_mem_zeroDivisors_iff (r := y)

/-- **Singular ideal** (`SUB_6`) of `RING_000169`: the minimal ideal `ℚγ`. -/
theorem R_169_mem_singularIdeal_iff (r : R_169) :
    r ∈ singularIdeal R_169 ↔ r ∈ Ideal.span ({γ_R169} : Set R_169) := by
  rw [mem_singularIdeal]
  constructor
  · intro h
    by_contra hr
    have hFr : F r ≠ 0 := fun h0 => hr ((F_eq_zero_iff r).mp h0)
    have hle : leftAnnihilator {r} ≤ Ideal.span ({γ_R169} : Set R_169) := by
      intro y hy
      rw [mem_leftAnnihilator_singleton] at hy
      rw [← F_eq_zero_iff]
      have := congrArg F hy
      rw [map_mul, map_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hFr
    have hb0 : Ideal.span ({π_169 (MvPolynomial.X (.b 0))} : Set R_169) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      intro h0
      have := congrArg F h0
      rw [F_b, map_zero] at this
      exact MvPolynomial.X_ne_zero _ this
    apply (h.mono hle) _ hb0
    rw [eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    obtain ⟨c, rfl⟩ := mem_span_γ.mp hz1
    rw [Submodule.mem_bot]
    by_contra hc
    have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0, map_zero, zero_mul])
    apply γ_notMem_span_b 0
    have := Ideal.mul_mem_left _ (κ c⁻¹) hz2
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at this
  · intro hr
    obtain ⟨c, rfl⟩ := mem_span_γ.mp hr
    refine isEssential_of_forall_exists_smul fun y hy => ?_
    by_cases hy0 : ε y = 0
    · refine ⟨1, by rwa [one_smul], ?_⟩
      rw [one_smul, mem_leftAnnihilator_singleton, mul_comm (κ c), ← mul_assoc, mul_γ, hy0,
        map_zero, zero_mul, zero_mul]
    · refine ⟨γ_R169, ?_, ?_⟩
      · rw [smul_eq_mul, γ_mul]
        intro h0
        exact hy0 (κ_mul_γ_eq_zero h0)
      · rw [smul_eq_mul, mem_leftAnnihilator_singleton, γ_mul, mul_comm (κ c), ← mul_assoc,
          mul_assoc (κ (ε y)), γ_mul_γ, mul_zero, zero_mul]

/-- `singularIdeal R_169` as a set (`R_169_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_169_singularIdeal_eq :
    (singularIdeal R_169 : Set R_169) = {r : R_169 | r ∈ Ideal.span ({γ_R169} : Set R_169)} :=
  Set.ext fun y => R_169_mem_singularIdeal_iff (r := y)

/-- The right singular ideal of the commutative ring `R_169`, read off the left one
(`R_169_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_169_singularIdeal_op_eq :
    (singularIdeal R_169ᵐᵒᵖ : Set R_169ᵐᵒᵖ) = MulOpposite.op ''
      {r : R_169 | r ∈ Ideal.span ({γ_R169} : Set R_169)} :=
  coe_singularIdeal_op_eq _ (R_169_singularIdeal_eq)

end DartLean
