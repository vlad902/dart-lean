module

public import DartLean.Slop.Rings.R_47.Properties
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_47.Structure
public import DartLean.Slop.Annihilators.CommAlgebraSubsets
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_47_idempotents_eq : idempotents R_47 = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx'
    have hx : IsIdempotentElem x := hx'
    have hev : IsIdempotentElem (ε_47 x) := by
      change ε_47 x * ε_47 x = ε_47 x
      rw [← map_mul, hx]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hev with h | h
    · exact Or.inl (IsIdempotentElem.eq_zero_of_isNilpotent hx
        (R_47_isNilpotent_of_ε_eq_zero h))
    · refine Or.inr ?_
      have h1 : ε_47 (1 - x) = 0 := by simp [h]
      have h1s : IsIdempotentElem (1 - x) := IsIdempotentElem.one_sub hx
      have h2 := IsIdempotentElem.eq_zero_of_isNilpotent h1s
        (R_47_isNilpotent_of_ε_eq_zero h1)
      exact (sub_eq_zero.mp h2).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- The Jacobson radical of `RING_000047` is the maximal ideal `ker ε_47`: the elements with
vanishing residue at `x = 0`. -/
theorem R_47_mem_jacobson_iff (z : R_47) : z ∈ Ring.jacobson R_47 ↔ ε_47 z = 0 := by
  constructor
  · intro hz
    by_contra h
    exact RadicalShape.not_isUnit_of_mem_jacobson hz (isUnit_of_ε_47_ne_zero h)
  · intro h
    exact PiNilIndex.mem_jacobson_of_isNilpotent (R_47_isNilpotent_of_ε_eq_zero h)

/-- `Ring.jacobson R_47` as a set (`R_47_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_47_jacobson_eq :
    (Ring.jacobson R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_jacobson_iff (z := y)

/-- The dyadic midpoint of `a` and `1`. -/
theorem dyadicMonoid_mid_mem {a : dyadicMonoid} : ((a : ℚ) + 1) / 2 ∈ dyadicMonoid := by
  obtain ⟨ha, m, n, hmn⟩ := a.property
  refine ⟨by linarith, m + 2 ^ n, n + 1, ?_⟩
  rw [hmn]
  push_cast
  field_simp
  ring

/-- **`R_47` has no minimal ideals.** -/
theorem not_isAtom_R_47 (I : Ideal R_47) : ¬ IsAtom I := by
  rintro ⟨hIne, hmin⟩
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
  obtain ⟨a, u, hu, rfl⟩ := exists_x47_mul_unit hz
  obtain ⟨U, rfl⟩ := hu
  have hxa : x47 a ∈ I := by
    have : x47 a * (U : R_47) * (↑U⁻¹ : R_47) ∈ I := Ideal.mul_mem_right _ _ hzI
    simpa [mul_assoc] using this
  have hane : x47 a ≠ 0 := fun h ↦ hz (by rw [h, zero_mul])
  have ha1 : (a : ℚ) < 1 := lt_of_not_ge fun h ↦ hane (x47_eq_zero_iff.mpr h)
  set a' : dyadicMonoid := ⟨((a : ℚ) + 1) / 2, dyadicMonoid_mid_mem⟩ with ha'
  have haa' : (a : ℚ) < (a' : ℚ) := by change (a : ℚ) < ((a : ℚ) + 1) / 2; linarith
  have ha'1 : (a' : ℚ) < 1 := by change ((a : ℚ) + 1) / 2 < 1; linarith
  obtain ⟨e, he⟩ := dyadicMonoid_exists_add a a' haa'.le
  have hle : Ideal.span ({x47 a'} : Set R_47) ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← he, ← x47_mul]
    exact Ideal.mul_mem_right _ _ hxa
  have hlt : Ideal.span ({x47 a'} : Set R_47) < I :=
    lt_of_le_of_ne hle fun h ↦ x47_notMem_span_of_lt haa' ha1 (h ▸ hxa)
  exact x47_ne_zero ha'1 (Ideal.span_singleton_eq_bot.mp (hmin _ hlt))

@[dart_ring_fact]
theorem R_47_socle_eq : Ring.socle R_47 = ⊥ := by
  rw [socle_eq_sSup_atoms]
  have hempty : {p : Ideal R_47 | IsAtom p} = ∅ :=
    Set.eq_empty_of_forall_notMem not_isAtom_R_47
  rw [hempty, sSup_empty]

/-- **Nilpotents** of `ℚ[x^{1/2^∞}]/(x)`: the elements with vanishing residue `ε_47` (those are
the maximal ideal, which is nil). -/
theorem R_47_mem_nilpotents_iff (z : R_47) : z ∈ nilpotents R_47 ↔ ε_47 z = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have : ε_47 z ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · exact R_47_isNilpotent_of_ε_eq_zero

/-- `nilpotents R_47` as a set (`R_47_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_47_nilpotents_eq :
    (nilpotents R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_nilpotents_iff (z := y)

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
theorem R_47_mem_primeRadical_iff (z : R_47) : z ∈ primeRadical R_47 ↔ ε_47 z = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_47_mem_nilpotents_iff z

/-- `primeRadical R_47` as a set (`R_47_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_47_primeRadical_eq :
    (primeRadical R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_primeRadical_iff (z := y)

local instance : IsLocalRing R_47 := P_23_R_47

/-- The maximal ideal of `RING_000047` is `ker ε_47`. -/
theorem R_47_mem_maximalIdeal_iff (z : R_47) : z ∈ IsLocalRing.maximalIdeal R_47 ↔ ε_47 z = 0 := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_47_mem_jacobson_iff z

/-- `IsLocalRing.maximalIdeal R_47` as a set (`R_47_mem_maximalIdeal_iff`). -/
@[dart_ring_fact]
theorem R_47_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_maximalIdeal_iff (z := y)

theorem R_47_mem_units_iff (z : R_47) : z ∈ units R_47 ↔ ε_47 z ≠ 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_47_mem_jacobson_iff]

/-- `units R_47` as a set (`R_47_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_47_units_eq :
    (units R_47 : Set R_47) = {z : R_47 | ε_47 z ≠ 0} :=
  Set.ext fun y => R_47_mem_units_iff (z := y)

/-- A nonzero ideal of `R_47` contains a nonzero monomial `x^a`, `a < 1`. -/
theorem R_47_exists_x47_mem {I : Ideal R_47} (hI : I ≠ ⊥) :
    ∃ a : dyadicMonoid, (a : ℚ) < 1 ∧ x47 a ∈ I := by
  obtain ⟨z, hzI, hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨a, u, hu, rfl⟩ := exists_x47_mul_unit hz
  obtain ⟨U, rfl⟩ := hu
  have hxa : x47 a ∈ I := by
    have : x47 a * (U : R_47) * (↑U⁻¹ : R_47) ∈ I := Ideal.mul_mem_right _ _ hzI
    simpa [mul_assoc] using this
  have hane : x47 a ≠ 0 := fun h ↦ hz (by rw [h, zero_mul])
  exact ⟨a, lt_of_not_ge fun h ↦ hane (x47_eq_zero_iff.mpr h), hxa⟩

/-- **`R_47` is uniform**: two nonzero ideals both contain the larger of their monomials. -/
theorem R_47_uniform (I J : Ideal R_47) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  obtain ⟨a, ha, haI⟩ := R_47_exists_x47_mem hI
  obtain ⟨b, hb, hbJ⟩ := R_47_exists_x47_mem hJ
  have key : ∀ {a b : dyadicMonoid} {I J : Ideal R_47}, a ≤ b → (b : ℚ) < 1 → x47 a ∈ I →
      x47 b ∈ J → I ⊓ J ≠ ⊥ := by
    intro a b I J hab hb haI hbJ hbot
    obtain ⟨d, rfl⟩ := dyadicMonoid_exists_add a b hab
    have hmem : x47 (a + d) ∈ I ⊓ J := ⟨by rw [← x47_mul]; exact Ideal.mul_mem_right _ _ haI, hbJ⟩
    rw [hbot] at hmem
    exact x47_ne_zero hb ((Submodule.mem_bot _).mp hmem)
  rcases le_total a b with h | h
  · exact key h hb haI hbJ
  · rw [inf_comm]; exact key h ha hbJ haI

/-- **Zero divisors** of `RING_000047`: the maximal ideal `ker ε_47` (which is nil). -/
theorem R_47_mem_zeroDivisors_iff (z : R_47) : z ∈ zeroDivisors R_47 ↔ ε_47 z = 0 := by
  rw [mem_zeroDivisors_iff_mem_maximalIdeal_of_nil, R_47_mem_maximalIdeal_iff]
  intro x hx
  exact R_47_isNilpotent_of_ε_eq_zero ((R_47_mem_maximalIdeal_iff x).mp hx)

/-- `zeroDivisors R_47` as a set (`R_47_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_47_zeroDivisors_eq :
    (zeroDivisors R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_zeroDivisors_iff (z := y)

/-- **The singular ideal** of `RING_000047` is the maximal ideal `ker ε_47`: `R_47` is uniform,
so `ann(z)` is essential exactly when it is nonzero. -/
theorem R_47_mem_singularIdeal_iff (z : R_47) : z ∈ singularIdeal R_47 ↔ ε_47 z = 0 := by
  rw [mem_singularIdeal_iff_mem_zeroDivisors_of_uniform R_47_uniform, R_47_mem_zeroDivisors_iff]

/-- `singularIdeal R_47` as a set (`R_47_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_47_singularIdeal_eq :
    (singularIdeal R_47 : Set R_47) = {z : R_47 | ε_47 z = 0} :=
  Set.ext fun y => R_47_mem_singularIdeal_iff (z := y)

/-- The right singular ideal of the commutative ring `R_47`, read off the left one
(`R_47_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_47_singularIdeal_op_eq :
    (singularIdeal R_47ᵐᵒᵖ : Set R_47ᵐᵒᵖ) = MulOpposite.op '' {z : R_47 | ε_47 z = 0} :=
  coe_singularIdeal_op_eq _ (R_47_singularIdeal_eq)

end DartLean
