module

public import DartLean.Slop.Rings.R_149.P_23
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Completion.MvPowerSeriesComplete
public import DartLean.Slop.Rings.R_149.KillX
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

universe u

/-! # DART's `SUBSET_000007`/`SUBSET_000008` (right/left socle) for `RING_000149`

DaRT records both socles of `k[[x,y]]/(x², xy)` as `(x)`, and enters both directly.  The left
one is `isAtom_span_x_149` (minimality) together with `socle_le_span_x_149` (nothing else is in
the socle, because `y` kills the socle); the right one follows by commutativity. -/

/-- **DART's `SUBSET_000008` for `RING_000149`**: the left socle of `k[[x, y]]/(x², xy)` is
`(x)`. -/
@[dart_ring_fact]
theorem R_149_socle_eq (prm : R_149.Param.{u}) : Ring.socle (R_149 prm) = Ideal.span {x_149 prm} :=
  le_antisymm (socle_le_span_x_149 prm)
    (by rw [socle_eq_sSup_atoms]; exact le_sSup (isAtom_span_x_149 prm))

/-- **DART's `SUBSET_000010` for `RING_000149`**: the unique maximal ideal of
`k[[x, y]]/(x², xy)` is `(x, y)` — the image of the maximal ideal `(X₀, X₁)` of `k[[x, y]]`
(`maximalIdeal_mvPowerSeries_of_field`). -/
@[dart_ring_fact]
theorem R_149_maximalIdeal_eq (prm : R_149.Param.{u}) :
    IsLocalRing.maximalIdeal (R_149 prm) = Ideal.span {x_149 prm, y_149 prm} := by
  rw [← IsLocalRing.map_maximalIdeal_of_surjective (π_149 prm) (π_149_surjective prm),
    maximalIdeal_mvPowerSeries_of_field, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨MvPowerSeries.X 0, ⟨0, rfl⟩, rfl⟩
    · exact ⟨MvPowerSeries.X 1, ⟨1, rfl⟩, rfl⟩

/-- **DART's `SUBSET_000001` for `RING_000149`**: `R_149` is local, so its Jacobson radical is the
maximal ideal `(x, y)`. -/
@[dart_ring_fact]
theorem R_149_jacobson_eq (prm : R_149.Param.{u}) :
    Ring.jacobson (R_149 prm) = Ideal.span {x_149 prm, y_149 prm} := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, R_149_maximalIdeal_eq]

/-- **Nilpotents** of `k[[x,y]]/(x², xy)`: the ideal `(x)`. -/
@[dart_ring_fact]
theorem R_149_nilpotents_eq (prm : R_149.Param.{u}) :
    nilpotents (R_149 prm) = (Ideal.span {x_149 prm} : Set (R_149 prm)) := by
  ext z
  rw [SetLike.mem_coe, ← R_149.ker_φ₀ prm, RingHom.mem_ker]
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have : R_149.φ₀ prm z ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · intro h
    have hz : z ∈ Ideal.span {x_149 prm} := by
      rw [← R_149.ker_φ₀ prm]; exact h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact ⟨2, by
      calc (c * x_149 prm) ^ 2 = c ^ 2 * (x_149 prm * x_149 prm) := by ring
        _ = 0 := by rw [x_149_mul_self, mul_zero]⟩

namespace R_149

variable (prm : R_149.Param.{u})

theorem exists_eq_x_mul {a : R_149 prm} (h : φ₀ prm a = 0) : ∃ g : R_149 prm, a = x_149 prm * g := by
  obtain ⟨c, rfl⟩ := exists_eq_of_φ₀_eq_zero prm h
  exact ⟨π_149 prm (MvPowerSeries.C c), by rw [mul_comm]⟩

theorem x_mul_y : x_149 prm * y_149 prm = 0 := by
  have := mul_x_149 prm (y_149 prm)
  have hev : ev_149 prm (y_149 prm) = 0 := by
    rw [y_149, ev_149_π]; simp
  rw [hev, map_zero, map_zero, zero_mul] at this
  rw [mul_comm]; exact this

theorem ker_mul_ker {a b : R_149 prm} (ha : φ₀ prm a = 0) (hb : φ₀ prm b = 0) : a * b = 0 := by
  obtain ⟨g, rfl⟩ := exists_eq_x_mul prm ha
  obtain ⟨h, rfl⟩ := exists_eq_x_mul prm hb
  calc x_149 prm * g * (x_149 prm * h) = (x_149 prm * x_149 prm) * (g * h) := by ring
    _ = 0 := by rw [x_149_mul_self, zero_mul]

end R_149

/-- **`SUB_6`**: the singular ideal of `k[[x, y]]/(x², xy)` is `(x) = ker φ₀`. -/
@[dart_ring_fact]
theorem R_149_singularIdeal_eq (prm : R_149.Param.{u}) :
    (singularIdeal (R_149 prm) : Set (R_149 prm)) = (RingHom.ker (R_149.φ₀ prm) : Set (R_149 prm)) := by
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · intro h
    by_contra hz
    have hy : y_149 prm ≠ 0 := by
      intro h0
      have := congrArg (R_149.φ₀ prm) h0
      rw [R_149.φ₀_y, map_zero] at this
      exact PowerSeries.X_ne_zero this
    obtain ⟨r, hr, hr0⟩ := h (y_149 prm) hy
    have h1 : R_149.φ₀ prm r * PowerSeries.X * R_149.φ₀ prm z = 0 := by
      rw [← R_149.φ₀_y, ← map_mul, ← map_mul, hr0, map_zero]
    have h2 : R_149.φ₀ prm r = 0 := by
      rcases mul_eq_zero.mp h1 with h3 | h3
      · rcases mul_eq_zero.mp h3 with h4 | h4
        · exact h4
        · exact absurd h4 PowerSeries.X_ne_zero
      · exact absurd h3 hz
    obtain ⟨g, hg⟩ := R_149.exists_eq_x_mul prm h2
    apply hr
    rw [hg]
    calc x_149 prm * g * y_149 prm = (x_149 prm * y_149 prm) * g := by ring
      _ = 0 := by rw [R_149.x_mul_y, zero_mul]
  · intro hz f hf
    by_cases hf0 : R_149.φ₀ prm f = 0
    · refine ⟨1, by simpa using hf, ?_⟩
      rw [one_mul, R_149.ker_mul_ker prm hf0 hz]
    · refine ⟨y_149 prm, ?_, ?_⟩
      · intro h0
        have := congrArg (R_149.φ₀ prm) h0
        rw [map_mul, R_149.φ₀_y, map_zero] at this
        rcases mul_eq_zero.mp this with h | h
        · exact PowerSeries.X_ne_zero h
        · exact hf0 h
      · obtain ⟨g, rfl⟩ := R_149.exists_eq_x_mul prm hz
        calc y_149 prm * f * (x_149 prm * g) = (x_149 prm * y_149 prm) * (f * g) := by ring
          _ = 0 := by rw [R_149.x_mul_y, zero_mul]

theorem R_149_mem_units_iff (prm : R_149.Param.{u}) (z : R_149 prm) :
    z ∈ units (R_149 prm) ↔ z ∉ Ideal.span {x_149 prm, y_149 prm} := by
  have : IsLocalRing (R_149 prm) := P_23_R_149 prm
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_149_jacobson_eq]

/-- `units (R_149 prm)` as a set (`R_149_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_149_units_eq (prm : R_149.Param.{u}) :
    (units (R_149 prm) : Set (R_149 prm)) =
      {z : R_149 prm | z ∉ Ideal.span {x_149 prm, y_149 prm}} :=
  Set.ext fun y => R_149_mem_units_iff (z := y)

/-- **Zero divisors** of `k[[x,y]]/(x², xy)`: the maximal ideal `(x, y)`, all of which `x` kills
(so `(x, y)` is an associated prime). -/
theorem R_149_mem_zeroDivisors_iff (prm : R_149.Param.{u}) (z : R_149 prm) :
    z ∈ zeroDivisors (R_149 prm) ↔ z ∈ Ideal.span {x_149 prm, y_149 prm} := by
  constructor
  · intro hz
    by_contra h
    exact hz (((R_149_mem_units_iff prm z).mpr h).mem_nonZeroDivisors)
  · intro hz
    rw [mem_zeroDivisors_iff_exists_ne_zero]
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
    refine ⟨x_149 prm, x_149_ne_zero prm, ?_⟩
    calc x_149 prm * (a * x_149 prm + b * y_149 prm)
        = a * (x_149 prm * x_149 prm) + b * (x_149 prm * y_149 prm) := by ring
      _ = 0 := by rw [x_149_mul_self, R_149.x_mul_y]; ring

/-- `zeroDivisors (R_149 prm)` as a set (`R_149_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_149_zeroDivisors_eq (prm : R_149.Param.{u}) :
    (zeroDivisors (R_149 prm) : Set (R_149 prm)) =
      {z : R_149 prm | z ∈ Ideal.span {x_149 prm, y_149 prm}} :=
  Set.ext fun y => R_149_mem_zeroDivisors_iff (z := y)

end DartLean
