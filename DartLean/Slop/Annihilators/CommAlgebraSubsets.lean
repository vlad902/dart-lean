module

public import DartLean.Ring
public import DartLean.Slop.Annihilators.Singular
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! # Generic lemmas for subset cells of commutative rings

* In a **uniform** commutative ring (any two nonzero ideals meet), an element is singular iff it
  is a zero divisor: `l(x)` is essential iff it is nonzero.
* A ring with a **least nonzero left ideal** `L` has socle `L`.
* In a local ring whose maximal ideal is **nil**, the zero divisors are the maximal ideal.
-/

/-- In a nontrivial commutative ring in which any two nonzero ideals meet nontrivially, the
singular ideal is the set of zero divisors. -/
theorem mem_singularIdeal_iff_mem_zeroDivisors_of_uniform {R : Type*} [CommRing R]
    [Nontrivial R] (h : ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥) (x : R) :
    x ∈ singularIdeal R ↔ x ∈ zeroDivisors R := by
  rw [mem_singularIdeal, mem_zeroDivisors_iff_exists_ne_zero]
  constructor
  · intro hx
    have hne : leftAnnihilator ({x} : Set R) ≠ ⊥ := by
      have := hx ⊤ (by simp)
      rwa [inf_top_eq] at this
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨y, hy0, (mem_leftAnnihilator_singleton).mp hy⟩
  · rintro ⟨y, hy0, hyx⟩ K hK
    refine h _ _ ?_ hK
    intro hbot
    have : y ∈ leftAnnihilator ({x} : Set R) := mem_leftAnnihilator_singleton.mpr hyx
    rw [hbot] at this
    exact hy0 ((Submodule.mem_bot R).mp this)

/-- In a local ring whose maximal ideal is nil, the zero divisors are the maximal ideal. -/
theorem mem_zeroDivisors_iff_mem_maximalIdeal_of_nil {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) (x : R) :
    x ∈ zeroDivisors R ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [zeroDivisors_eq_compl_units_of_nonunits_nilpotent
    (fun y hy => h y ((IsLocalRing.mem_maximalIdeal y).mpr hy))]
  exact (IsLocalRing.mem_maximalIdeal x).symm

/-- A commutative ring whose units are detected by two surjections `f`, `g` onto fields
(`r` is a unit iff `f r ≠ 0` and `g r ≠ 0`) has Jacobson radical `ker f ∩ ker g`. -/
theorem mem_jacobson_iff_of_isUnit_iff_two {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* K) (g : R →+* L) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hu : ∀ r : R, IsUnit r ↔ f r ≠ 0 ∧ g r ≠ 0) (x : R) :
    x ∈ Ring.jacobson R ↔ f x = 0 ∧ g x = 0 := by
  rw [← Ideal.jacobson_bot]
  constructor
  · intro hx
    have h1 : Ideal.jacobson (⊥ : Ideal R) ≤ RingHom.ker f :=
      sInf_le ⟨bot_le, RingHom.ker_isMaximal_of_surjective f hf⟩
    have h2 : Ideal.jacobson (⊥ : Ideal R) ≤ RingHom.ker g :=
      sInf_le ⟨bot_le, RingHom.ker_isMaximal_of_surjective g hg⟩
    exact ⟨h1 hx, h2 hx⟩
  · rintro ⟨h1, h2⟩
    rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
    intro y
    rw [hu]
    simp [h1, h2]

/-- In a commutative ring every **nilpotent** element is singular: for `k ≠ 0` take the largest
`j` with `k zʲ ≠ 0`; then `k zʲ` is a nonzero element of `(k) ∩ ann(z)`. -/
theorem mem_singularIdeal_of_isNilpotent {R : Type*} [CommRing R] {z : R} (hz : IsNilpotent z) :
    z ∈ singularIdeal R := by
  classical
  rw [mem_singularIdeal, isEssential_iff_forall_ne_zero]
  intro k hk
  obtain ⟨n, hn⟩ := hz
  have hex : ∃ j, k * z ^ j = 0 := ⟨n, by rw [hn, mul_zero]⟩
  set j := Nat.find hex
  have hj0 : j ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h, pow_zero, mul_one] at this
    exact hk this
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hne : k * z ^ i ≠ 0 := Nat.find_min hex (by omega)
  refine ⟨z ^ i, by rwa [smul_eq_mul, mul_comm], ?_⟩
  rw [smul_eq_mul, mem_leftAnnihilator_singleton, mul_comm (z ^ i) k, mul_assoc, ← pow_succ]
  have := Nat.find_spec hex
  rwa [show Nat.find hex = i + 1 from hi] at this

/-- In a nontrivial commutative ring the singular ideal consists of non-units. -/
theorem not_isUnit_of_mem_singularIdeal {R : Type*} [CommRing R] [Nontrivial R] {z : R}
    (hz : z ∈ singularIdeal R) : ¬ IsUnit z := by
  intro hu
  rw [mem_singularIdeal] at hz
  have h := hz ⊤ (by simp)
  rw [inf_top_eq] at h
  apply h
  rw [eq_bot_iff]
  intro y hy
  have : y * z = 0 := mem_leftAnnihilator_singleton.mp hy
  exact (Submodule.mem_bot R).mpr ((hu.mul_left_eq_zero).mp this)

end DartLean
