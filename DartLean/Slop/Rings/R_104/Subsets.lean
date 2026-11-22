module

public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Rings.R_104.Def
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

namespace DartLean

/-- The nilradical of a product of domains is trivial. -/
@[dart_ring_fact]
theorem R_104_nilpotents_eq : nilpotents R_104 = {0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.eq_zero, fun h ↦ h ▸ IsNilpotent.zero⟩

/-- **`soc(ℚ[[X,Y]]) = 0`**: `ℚ[[X,Y]]` is a domain (`MvPowerSeries` over a domain has no zero
divisors) and `X` is a nonzero non-unit (it has zero constant term), so there are no minimal
ideals. -/
instance : IsDomain (MvPowerSeries (Fin 2) ℚ) := NoZeroDivisors.to_isDomain _

theorem socle_mvPowerSeries_eq_bot : Ring.socle (MvPowerSeries (Fin 2) ℚ) = ⊥ := by
  refine socle_eq_bot_of_not_isUnit (x := MvPowerSeries.X 0) ?_ ?_
  · intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) h
    rw [MvPowerSeries.coeff_index_single_self_X] at this
    simp at this
  · exact not_isUnit_of_map_eq_zero (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ))
      (MvPowerSeries.constantCoeff_X 0)

/-- **DART's `SUBSET_000008` for `RING_000104`**: the left socle of `∏_{i} ℚ[[X,Y]]` is `{0}` —
a minimal left ideal of a product lives at a single coordinate (`PiSocle.socle_le_pi`), and no
factor has one. -/
@[dart_ring_fact]
theorem R_104_socle_eq : Ring.socle R_104 = ⊥ :=
  socle_eq_bot_of_forall_socle_eq_bot (R := fun _ : ℕ => MvPowerSeries (Fin 2) ℚ)
    fun _ => socle_mvPowerSeries_eq_bot

/-- The idempotents of `∏_ℕ ℚ[[X,Y]]` are the `0/1` sequences (each factor is a domain). -/
theorem R_104_mem_idempotents_iff (f : R_104) :
    f ∈ idempotents R_104 ↔ ∀ i, f i = 0 ∨ f i = 1 :=
  isIdempotentElem_pi_iff (A := fun _ : ℕ => MvPowerSeries (Fin 2) ℚ)

/-- `idempotents R_104` as a set (`R_104_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_104_idempotents_eq :
    (idempotents R_104 : Set R_104) = {f : R_104 | ∀ i, f i = 0 ∨ f i = 1} :=
  Set.ext fun y => R_104_mem_idempotents_iff (f := y)

@[dart_ring_fact]
theorem R_104_units_eq :
    units R_104 = {x | ∀ i, MvPowerSeries.constantCoeff (x i) ≠ 0} := by
  ext x
  refine (mem_units_pi_iff (A := fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) (x := x)).trans
    (forall_congr' fun i => ?_)
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

@[dart_ring_fact]
theorem R_104_zeroDivisors_eq : zeroDivisors R_104 = {x | ∃ i, x i = 0} := by
  ext x
  refine (mem_zeroDivisors_pi_iff (A := fun _ : ℕ => MvPowerSeries (Fin 2) ℚ) (x := x)).trans
    (exists_congr fun i => mem_zeroDivisors_iff_eq_zero)

/-- **`J(∏ ℚ⟦X,Y⟧)`**: the product of the maximal ideals (`J` of a product is the product of the
radicals, and `ℚ⟦X,Y⟧` is local). -/
@[dart_ring_fact]
theorem R_104_jacobson_eq :
    Ring.jacobson R_104 =
      Ideal.pi (fun _ : ℕ => IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℚ)) := by
  rw [show Ring.jacobson R_104 = Ring.jacobson (∀ _ : ℕ, MvPowerSeries (Fin 2) ℚ) from rfl,
    PiIdeal.jacobson_pi]
  exact congrArg Ideal.pi (funext fun _ => IsLocalRing.ringJacobson_eq_maximalIdeal _)

end DartLean
