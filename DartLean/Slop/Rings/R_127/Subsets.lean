module

public import DartLean.Ring
public import DartLean.Slop.Rings.R_127.Properties
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

namespace DartLean

universe u

/-! # Subsets of `RING_000127`, given locality (`P_23_R_127`)

* **Idempotents `= {0, 1}`**: a local ring has no nontrivial idempotents.
* **Units / unique maximal ideal**: `aW + b` is a unit iff `b` is a unit of `S`
  (`R_127.Core.isUnit_iff_isUnit_coeff_zero`, `P_23.lean`).
* **Jacobson radical `=` the unique maximal ideal** (local ring). -/

variable (prm : R_127.Param.{u})

@[dart_ring_fact]
theorem R_127_idempotents_eq : idempotents (R_127 prm) = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing,
    fun h => h.elim (fun h => h ▸ IsIdempotentElem.zero) (fun h => h ▸ IsIdempotentElem.one)⟩

@[dart_ring_fact]
theorem R_127_units_eq :
    units (R_127 prm) =
      { x | ∃ a b : S_127 prm, IsUnit b ∧
          x = AdjoinRoot.mk (f_127 prm) (Polynomial.C a * Polynomial.X + Polynomial.C b) } := by
  ext x
  simp only [units]
  constructor
  · intro hx
    obtain ⟨a, b, hx'⟩ := R_127.Core.exists_normal_form (zS_127 prm) x
    exact ⟨a, b, (R_127.Core.isUnit_iff_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm)).mp
      (hx' ▸ hx), hx'⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact R_127.Core.isUnit_of_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm) hb

/-- **The unique maximal ideal of `R_127 prm`.** -/
@[dart_ring_fact]
theorem R_127_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal (R_127 prm) : Set (R_127 prm)) =
      { x | ∃ a b : S_127 prm, b ∈ IsLocalRing.maximalIdeal (S_127 prm) ∧
          x = AdjoinRoot.mk (f_127 prm) (Polynomial.C a * Polynomial.X + Polynomial.C b) } := by
  ext x
  simp only [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hx
    obtain ⟨a, b, hx'⟩ := R_127.Core.exists_normal_form (zS_127 prm) x
    exact ⟨a, b, fun hb => hx (hx' ▸
      R_127.Core.isUnit_of_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm) hb), hx'⟩
  · rintro ⟨a, b, hb, rfl⟩ hx
    exact hb ((R_127.Core.isUnit_iff_isUnit_coeff_zero (zS_127_mem_maximalIdeal prm)).mp hx)

/-- **Jacobson radical `=` the unique maximal ideal**, since `R_127` is local. -/
@[dart_ring_fact]
theorem R_127_jacobson_eq :
    Ring.jacobson (R_127 prm) = IsLocalRing.maximalIdeal (R_127 prm) :=
  IsLocalRing.ringJacobson_eq_maximalIdeal (R_127 prm)

end DartLean
