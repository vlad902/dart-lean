module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain
public import DartLean.Attributes
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000055`: `ℤ_S`, `S = ((2) ∪ (3))ᶜ`

DART's `RING_000055` is the (semi)localization of `ℤ` at the multiplicative set `S` of integers
not divisible by either `2` or `3`. Unlike `RING_000069` (`ℤ_{(2)}`, localized at a single prime),
this inverts everything *except* multiples of `2` or `3`, leaving a semilocal PID with exactly
two maximal ideals — the images of `(2)` and `(3)`.
-/

/-- The multiplicative set `S = \{n ∈ ℤ : 2 ∤ n ∧ 3 ∤ n\}`. -/
def S_55 : Submonoid ℤ where
  carrier := {n : ℤ | ¬ (2 : ℤ) ∣ n ∧ ¬ (3 : ℤ) ∣ n}
  one_mem' := by norm_num
  mul_mem' := by
    rintro a b ⟨ha2, ha3⟩ ⟨hb2, hb3⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Int.prime_two.2.2 a b h with h' | h'
      exacts [ha2 h', hb2 h']
    · rcases Int.prime_three.2.2 a b h with h' | h'
      exacts [ha3 h', hb3 h']

theorem mem_S_55 {n : ℤ} : n ∈ S_55 ↔ ¬ (2 : ℤ) ∣ n ∧ ¬ (3 : ℤ) ∣ n := Iff.rfl

/-- Every element of `S_55` is nonzero: `2 ∣ 0`, so `0 ∉ S_55`. -/
theorem S_55_ne_zero {n : ℤ} (hn : n ∈ S_55) : n ≠ 0 := fun h ↦ (mem_S_55.mp hn).1 (h ▸ dvd_zero 2)

theorem S_55_le_nonZeroDivisors : (S_55 : Set ℤ) ≤ (nonZeroDivisors ℤ : Set ℤ) := by
  intro n hn
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (S_55_ne_zero hn)

/-- DART's `RING_000055`: `ℤ_S`, the localization of `ℤ` at `S_55`. -/
@[implicit_reducible]
noncomputable def R_55 := Localization S_55

noncomputable instance : CommRing R_55 := by unfold R_55; infer_instance
noncomputable instance : Algebra ℤ R_55 := by unfold R_55; infer_instance
instance : IsLocalization S_55 R_55 := by unfold R_55; infer_instance

instance R_55_isDomain : IsDomain R_55 :=
  IsLocalization.isDomain_localization S_55_le_nonZeroDivisors

theorem R_55_algebraMap_injective : Function.Injective (algebraMap ℤ R_55) :=
  IsLocalization.injective R_55 S_55_le_nonZeroDivisors

/-- **A localization of a PID is a PID.** Every ideal `J` of the localization `S` is the
extension of its contraction `J.under R` (`IsLocalization.map_under`, true for *every* ideal
of a localization, not just prime ones); since `R` is a PID, `J.under R` is principal, and
`Ideal.map` carries a principal ideal to a principal ideal. -/
theorem isPrincipalIdealRing_of_isLocalization {R S : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing S] (M : Submonoid R) [Algebra R S] [IsLocalization M S] :
    IsPrincipalIdealRing S := by
  refine ⟨fun J ↦ ?_⟩
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (J.under R)
  exact ⟨algebraMap R S a, by rw [← IsLocalization.map_under M S J, ha, Ideal.map_span,
    Set.image_singleton]⟩

instance R_55_isPrincipalIdealRing : IsPrincipalIdealRing R_55 :=
  isPrincipalIdealRing_of_isLocalization S_55

/-- The image of `2` in `R_55` is not a unit: `(2) ⊆ ℤ` is disjoint from `S_55` (by definition
of `S_55`), so its extension stays a proper ideal
(`IsLocalization.map_algebraMap_ne_top_iff_disjoint`), and a unit would generate the unit ideal. -/
theorem R_55_not_isUnit_two : ¬ IsUnit (algebraMap ℤ R_55 (2 : ℤ)) := by
  intro hu
  have htop : (Ideal.span ({(2 : ℤ)} : Set ℤ)).map (algebraMap ℤ R_55) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact hu
  have hdisj : Disjoint (S_55 : Set ℤ) ((Ideal.span ({(2 : ℤ)} : Set ℤ)) : Set ℤ) := by
    rw [Set.disjoint_left]
    intro n hnS hnI
    exact (mem_S_55.mp hnS).1 (Ideal.mem_span_singleton.mp hnI)
  exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint S_55 R_55 _).mpr hdisj htop

theorem R_55_not_isField : ¬ IsField R_55 := by
  intro hF
  have h2ne : algebraMap ℤ R_55 (2 : ℤ) ≠ 0 :=
    fun h ↦ (by norm_num : (2 : ℤ) ≠ 0) (R_55_algebraMap_injective (by simpa using h))
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel h2ne
  exact R_55_not_isUnit_two (IsUnit.of_mul_eq_one b hb)

instance R_55_infinite : Infinite R_55 :=
  Infinite.of_injective _ R_55_algebraMap_injective

instance R_55_countable : Countable R_55 :=
  Function.Surjective.countable
    (f := fun p : ℤ × S_55 ↦ IsLocalization.mk' R_55 p.1 p.2)
    fun z ↦ by
      obtain ⟨p, hp⟩ := IsLocalization.mk'_surjective S_55 z
      exact ⟨p, hp⟩

attribute [dart_ring] R_55

end DartLean
