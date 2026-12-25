module

public import DartLean.Slop.Rings.R_231.Def
public import DartLean.Slop.Socle.SubringPiFieldSocle
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

/-! # Subsets of `RING_000231`

Units, idempotents and zero divisors of the eventually periodic rational sequences are determined
coordinatewise, and the socle is the ideal `⊕ ℚ` of finitely supported sequences. -/

namespace DartLean

namespace R_231

/-- The coordinatewise inverse (with `0⁻¹ = 0`) of an eventually periodic sequence. -/
def inv (x : R_231) : R_231 :=
  ⟨fun i => (x.val i)⁻¹, by
    obtain ⟨n, hn, N, h⟩ := x.property
    exact ⟨n, hn, N, fun i hi => ⟨congrArg Inv.inv (h i hi).1, trivial⟩⟩⟩

/-- `R_231` contains `⊕ ℚ`. -/
theorem single_mem (k : ℕ) (c : ℚ) : Pi.single k c ∈ EvPeriodic (⊤ : Subring ℚ) :=
  mem_iff.mpr ⟨1, one_pos, k + 1, fun i hi => by
    rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]⟩

end R_231

/-- The units are the eventually periodic sequences without zero entries. -/
@[dart_ring_fact]
theorem R_231_units_eq : units R_231 = {x | ∀ n, x.val n ≠ 0} := by
  ext x
  constructor
  · intro hx n
    exact ((hx : IsUnit x).map
      ((Pi.evalRingHom (fun _ : ℕ => ℚ) n).comp (EvPeriodic (⊤ : Subring ℚ)).subtype)).ne_zero
  · intro h
    exact IsUnit.of_mul_eq_one (R_231.inv x)
      (Subtype.ext (funext fun n => mul_inv_cancel₀ (h n)))

/-- The idempotents are the eventually periodic `0/1` sequences. -/
@[dart_ring_fact]
theorem R_231_idempotents_eq :
    idempotents R_231 = {x : R_231 | ∀ i, x.val i = 0 ∨ x.val i = 1} :=
  Set.ext fun _ => isIdempotentElem_subring_pi_iff (A := fun _ : ℕ => ℚ) _

/-- The zero divisors are the eventually periodic sequences with a zero entry. -/
@[dart_ring_fact]
theorem R_231_zeroDivisors_eq : zeroDivisors R_231 = {x | ∃ n, x.val n = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp fun h : y.val = 0 => hy (Subtype.ext h)
    have h1 : y.val n * x.val n = 0 := congrFun (congrArg Subtype.val hyx) n
    exact ⟨n, (mul_eq_zero.mp h1).resolve_left hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨⟨Pi.single n 1, R_231.single_mem n 1⟩, fun h => ?_, Subtype.ext (funext fun i => ?_)⟩
    · have h1 : (Pi.single n (1 : ℚ) : ℕ → ℚ) n = 0 := congrFun (congrArg Subtype.val h) n
      simp at h1
    · change (Pi.single n (1 : ℚ) : ℕ → ℚ) i * x.val i = 0
      by_cases hi : i = n
      · rw [hi, hn, mul_zero]
      · rw [Pi.single_eq_of_ne hi, zero_mul]

/-- The left socle is `⊕ ℚ`, the finitely supported sequences. -/
@[dart_ring_fact]
theorem R_231_socle_eq :
    Ring.socle R_231 = SubringPiSocle.finsupp (EvPeriodic (⊤ : Subring ℚ)) :=
  SubringPiSocle.socle_eq R_231.single_mem

/-- The right socle is `⊕ ℚ`, the finitely supported sequences. -/
@[dart_ring_fact]
theorem R_231_socle_op_eq :
    (Ring.socle R_231ᵐᵒᵖ : Set R_231ᵐᵒᵖ) = {x | {j | x.unop.val j ≠ 0}.Finite} := by
  ext x
  rw [SetLike.mem_coe, unop_mem_socle_op_iff, R_231_socle_eq]
  exact SubringPiSocle.mem_finsupp

end DartLean
