module

public import DartLean.Slop.Rings.R_212.Semilocal
public import DartLean.Slop.Annihilators.CommAlgebraSubsets
public import DartLean.Slop.Rings.R_212.Frohn

@[expose] public section

namespace DartLean

universe u

/-- An element of `R_212` is a unit iff it avoids both maximal ideals `M` and `Q`. -/
theorem R_212_mem_units_iff (prm : R_212.Param.{u}) (r : R_212 prm) :
    r ∈ units (R_212 prm) ↔ evM_212' prm r ≠ 0 ∧ evQ_212' prm r ≠ 0 :=
  R_212.isUnit_iff prm r

/-- `units (R_212 prm)` as a set (`R_212_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_212_units_eq (prm : R_212.Param.{u}) :
    (units (R_212 prm) : Set (R_212 prm)) =
      {r : R_212 prm | evM_212' prm r ≠ 0 ∧ evQ_212' prm r ≠ 0} :=
  Set.ext fun y => R_212_mem_units_iff (r := y)

/-- **The Jacobson radical** of the semilocal ring `RING_000212` is `M ∩ Q`: the elements killed
by both residue maps. -/
theorem R_212_mem_jacobson_iff (prm : R_212.Param.{u}) (r : R_212 prm) :
    r ∈ Ring.jacobson (R_212 prm) ↔ evM_212' prm r = 0 ∧ evQ_212' prm r = 0 :=
  mem_jacobson_iff_of_isUnit_iff_two _ _ (R_212.evM_212'_surjective prm)
    (R_212.evQ_212'_surjective prm) (R_212.isUnit_iff prm) r

/-- `Ring.jacobson (R_212 prm)` as a set (`R_212_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_212_jacobson_eq (prm : R_212.Param.{u}) :
    (Ring.jacobson (R_212 prm) : Set (R_212 prm)) =
      {r : R_212 prm | evM_212' prm r = 0 ∧ evQ_212' prm r = 0} :=
  Set.ext fun y => R_212_mem_jacobson_iff (r := y)

namespace R_212

variable (prm : R_212.Param.{u})

/-- Frohn's primes of `R_212` meet in `0`. -/
theorem eq_zero_of_forall_mem_frohnPrime' (y : R_212 prm)
    (h : ∀ i, y ∈ frohnPrime' prm (V i)) : y = 0 := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (S_212 prm) y
  have ha : a = 0 := by
    refine eq_zero_of_forall_mem_frohnPrime prm a fun i => ?_
    rw [← comap_frohnPrime' prm, Ideal.mem_comap, ← IsLocalization.mk'_spec (R_212 prm) a s]
    exact Ideal.mul_mem_right _ _ (h i)
  rw [ha, IsLocalization.mk'_zero]

/-- The element of `R₀` killing Frohn's prime `P_i`: `x₀` for `i = 0`, `x_i (y_{i-1} - 1)`
otherwise.  It lies in every `P_j`, `j ≠ i`, but not in `P_i`. -/
noncomputable def annFrohn (i : ℕ) : R_212Base prm :=
  if i = 0 then x_212 prm 0 else x_212 prm i * (y_212 prm (i - 1) - 1)

theorem annFrohn_mem {i j : ℕ} (hij : j ≠ i) : annFrohn prm i ∈ frohnPrime prm (V j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hi : i ≠ 0 := by omega
    simp only [annFrohn, hi, ↓reduceIte]
    refine Ideal.mul_mem_left _ _ ?_
    rw [y_sub_one_mem_frohnPrime_iff prm (good_V j), inr_mem_V]
    omega
  · have hx : x_212 prm i ∈ frohnPrime prm (V j) := by
      rw [x_mem_frohnPrime_iff prm (good_V j), inl_mem_V]; exact h
    unfold annFrohn
    split_ifs
    · subst i; exact hx
    · exact Ideal.mul_mem_right _ _ hx

theorem annFrohn_notMem (i : ℕ) : annFrohn prm i ∉ frohnPrime prm (V i) := by
  have hx : x_212 prm i ∉ frohnPrime prm (V i) := by
    rw [x_mem_frohnPrime_iff prm (good_V i), inl_mem_V]; exact lt_irrefl i
  unfold annFrohn
  split_ifs with hi
  · subst i; exact hx
  · intro hmem
    rcases (isPrime_frohnPrime prm (W := V i)).mem_or_mem hmem with h | h
    · exact hx h
    · rw [y_sub_one_mem_frohnPrime_iff prm (good_V i), inr_mem_V] at h
      omega

/-- The image of `annFrohn` in `R_212`: nonzero, and it kills `P_i · R_212`. -/
theorem annFrohn'_ne_zero (i : ℕ) :
    algebraMap (R_212Base prm) (R_212 prm) (annFrohn prm i) ≠ 0 := by
  intro h
  apply annFrohn_notMem prm i
  rw [← comap_frohnPrime' prm, Ideal.mem_comap, h]
  exact Ideal.zero_mem _

theorem annFrohn'_mul_eq_zero {i : ℕ} {z : R_212 prm} (hz : z ∈ frohnPrime' prm (V i)) :
    algebraMap (R_212Base prm) (R_212 prm) (annFrohn prm i) * z = 0 := by
  refine eq_zero_of_forall_mem_frohnPrime' prm _ fun j => ?_
  by_cases hji : j = i
  · subst hji; exact Ideal.mul_mem_left _ _ hz
  · exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (annFrohn_mem prm hji))

end R_212

/-- **Zero divisors** of the reduced ring `RING_000212`: the union of Frohn's (minimal) primes
`P_i = (x_n : n < i; y_n - 1 : n ≥ i)`. -/
theorem R_212_mem_zeroDivisors_iff (prm : R_212.Param.{u}) (r : R_212 prm) :
    r ∈ zeroDivisors (R_212 prm) ↔ ∃ i, r ∈ R_212.frohnPrime' prm (R_212.V i) := by
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyr⟩
    by_contra hno
    push Not at hno
    refine hy (R_212.eq_zero_of_forall_mem_frohnPrime' prm y fun i => ?_)
    have h0 : y * r ∈ R_212.frohnPrime' prm (R_212.V i) := hyr ▸ Ideal.zero_mem _
    exact ((R_212.isPrime_frohnPrime' prm).mem_or_mem h0).resolve_right (hno i)
  · rintro ⟨i, hi⟩
    exact ⟨_, R_212.annFrohn'_ne_zero prm i, R_212.annFrohn'_mul_eq_zero prm hi⟩

/-- `zeroDivisors (R_212 prm)` as a set (`R_212_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_212_zeroDivisors_eq (prm : R_212.Param.{u}) :
    (zeroDivisors (R_212 prm) : Set (R_212 prm)) =
      {r : R_212 prm | ∃ i, r ∈ R_212.frohnPrime' prm (R_212.V i)} :=
  Set.ext fun y => R_212_mem_zeroDivisors_iff (r := y)

end DartLean
