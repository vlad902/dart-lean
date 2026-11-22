module

public import DartLean.Slop.Socle.SocleZeroCells
public import DartLean.Slop.Rings.R_105.Def
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_105_nilpotents_eq : nilpotents R_105 = {0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, Set.mem_singleton_iff, IsNilpotent]
  constructor
  · rintro ⟨n, hn⟩
    funext p
    exact isNilpotent_iff_eq_zero.mp ⟨n, congrFun hn p⟩
  · rintro rfl
    exact ⟨1, by simp⟩

/-- **`soc(ℤ_p) = 0`**: `ℤ_p` is a discrete valuation ring, hence a domain that is not a field, so
it has no minimal ideals at all. -/
theorem socle_padicInt_eq_bot (p : ℕ) [Fact (Nat.Prime p)] : Ring.socle (PadicInt p) = ⊥ := by
  obtain ⟨x, hx0, hx⟩ :=
    exists_ne_zero_not_isUnit_of_not_isField (R := PadicInt p)
      (IsDiscreteValuationRing.not_isField (PadicInt p))
  exact socle_eq_bot_of_not_isUnit hx0 hx

/-- **DART's `SUBSET_000008` for `RING_000105`**: the left socle of `Ẑ = ∏_p ℤ_p` is `{0}` —
every minimal left ideal of a product is concentrated at one coordinate (`PiSocle`), and each
`ℤ_p` is a domain that is not a field. -/
@[dart_ring_fact]
theorem R_105_socle_eq : Ring.socle R_105 = ⊥ :=
  socle_eq_bot_of_forall_socle_eq_bot (R := fun p : Nat.Primes => PadicInt (p : ℕ))
    fun p => socle_padicInt_eq_bot (p : ℕ)

/-- The idempotents of `∏_p ℤ_p` are the `0/1` families. -/
theorem R_105_mem_idempotents_iff (f : R_105) :
    f ∈ idempotents R_105 ↔ ∀ p, f p = 0 ∨ f p = 1 :=
  isIdempotentElem_pi_iff (A := fun p : Nat.Primes => PadicInt (p : ℕ))

/-- `idempotents R_105` as a set (`R_105_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_105_idempotents_eq :
    (idempotents R_105 : Set R_105) = {f : R_105 | ∀ p, f p = 0 ∨ f p = 1} :=
  Set.ext fun y => R_105_mem_idempotents_iff (f := y)

@[dart_ring_fact]
theorem R_105_units_eq : units R_105 = {x | ∀ p : Nat.Primes, ‖x p‖ = 1} := by
  ext x
  refine (mem_units_pi_iff (A := fun p : Nat.Primes => PadicInt (p : ℕ)) (x := x)).trans
    (forall_congr' fun p => PadicInt.isUnit_iff)

@[dart_ring_fact]
theorem R_105_zeroDivisors_eq : zeroDivisors R_105 = {x | ∃ p : Nat.Primes, x p = 0} := by
  ext x
  refine (mem_zeroDivisors_pi_iff (A := fun p : Nat.Primes => PadicInt (p : ℕ)) (x := x)).trans
    (exists_congr fun p => mem_zeroDivisors_iff_eq_zero)

/-- **`J(∏_p ℤ_p)`**: the product of the maximal ideals `(p)`. -/
@[dart_ring_fact]
theorem R_105_jacobson_eq :
    Ring.jacobson R_105 =
      Ideal.pi (fun p : Nat.Primes => Ideal.span {((p : ℕ) : PadicInt (p : ℕ))}) := by
  rw [show Ring.jacobson R_105 = Ring.jacobson (∀ p : Nat.Primes, PadicInt (p : ℕ)) from rfl,
    PiIdeal.jacobson_pi]
  refine congrArg Ideal.pi (funext fun p => ?_)
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact PadicInt.maximalIdeal_eq_span_p

end DartLean
