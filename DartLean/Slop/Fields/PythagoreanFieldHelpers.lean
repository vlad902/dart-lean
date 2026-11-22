module

public import DartLean.Slop.Radicals.Periodic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.FieldTheory.Perfect

/-! # Pythagorean fields, orderability, and periodic fields

Helpers for a rule DaRT does not state (`T_100571`).

* `exists_linearOrder_of_not_isSumSq_neg_one` — the **Artin–Schreier** orderability criterion
  (one direction): a field in which `-1` is not a sum of squares admits a linear order making it a
  strict ordered ring.  Zorn's lemma gives a maximal subsemiring `P` containing all squares and
  missing `-1`; maximality forces `a ∈ P ∨ -a ∈ P` (otherwise `P + aP` is a larger such
  subsemiring), and `P ∩ -P = 0`, so `P` is the positive cone of a linear order.
* `exists_mul_self_of_pythagorean` — the core of T_100571: a perfect Pythagorean field which is not
  orderable is quadratically closed.
* `perfectField_of_periodic` — a periodic field is perfect (Frobenius permutes the finite set of
  powers of each element).
-/

@[expose] public section

universe u

namespace DartLean

namespace PythagoreanFieldHelpers

variable {K : Type u} [Field K]

/-- Zorn: a maximal subsemiring containing all squares and not containing `-1`. -/
theorem exists_maximal_preordering (h : ¬ IsSumSq (-1 : K)) :
    ∃ P : Subsemiring K, (∀ x : K, x * x ∈ P) ∧ (-1 : K) ∉ P ∧
      ∀ Q : Subsemiring K, (∀ x : K, x * x ∈ Q) → (-1 : K) ∉ Q → P ≤ Q → Q ≤ P := by
  let S : Set (Subsemiring K) := {P | (∀ x : K, x * x ∈ P) ∧ (-1 : K) ∉ P}
  have h0 : Subsemiring.sumSq K ∈ S :=
    ⟨fun x => Subsemiring.mem_sumSq.2 (IsSumSq.mul_self x),
      fun hm => h (Subsemiring.mem_sumSq.1 hm)⟩
  obtain ⟨P, -, hP⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    refine ⟨sSup c, ⟨fun x => ?_, fun hm => ?_⟩, fun z hz => le_sSup hz⟩
    · exact (Subsemiring.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).2
        ⟨y, hy, (hcS hy).1 x⟩
    · obtain ⟨z, hz, hmz⟩ := (Subsemiring.mem_sSup_of_directedOn ⟨y, hy⟩ hc.directedOn).1 hm
      exact (hcS hz).2 hmz) _ h0
  exact ⟨P, hP.prop.1, hP.prop.2, fun Q hQ1 hQ2 hPQ => hP.2 ⟨hQ1, hQ2⟩ hPQ⟩

/-- A maximal preordering of a field is total: `a ∈ P ∨ -a ∈ P`. -/
theorem mem_or_neg_mem_of_maximal {P : Subsemiring K} (hsq : ∀ x : K, x * x ∈ P)
    (hneg : (-1 : K) ∉ P)
    (hmax : ∀ Q : Subsemiring K, (∀ x : K, x * x ∈ Q) → (-1 : K) ∉ Q → P ≤ Q → Q ≤ P)
    (a : K) : a ∈ P ∨ -a ∈ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hna⟩ := hcon
  let Q : Subsemiring K :=
    { carrier := {z | ∃ p ∈ P, ∃ q ∈ P, z = p + a * q}
      mul_mem' := by
        rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
        exact ⟨p * p' + (a * a) * (q * q'),
          P.add_mem (P.mul_mem hp hp') (P.mul_mem (hsq a) (P.mul_mem hq hq')),
          p * q' + q * p', P.add_mem (P.mul_mem hp hq') (P.mul_mem hq hp'), by ring⟩
      one_mem' := ⟨1, P.one_mem, 0, P.zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨p, hp, q, hq, rfl⟩ ⟨p', hp', q', hq', rfl⟩
        exact ⟨p + p', P.add_mem hp hp', q + q', P.add_mem hq hq', by ring⟩
      zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by ring⟩ }
  have hPQ : P ≤ Q := fun p hp => ⟨p, hp, 0, P.zero_mem, by ring⟩
  have hQneg : (-1 : K) ∉ Q := by
    rintro ⟨p, hp, q, hq, he⟩
    by_cases hq0 : q = 0
    · subst hq0
      exact hneg (by rw [he]; simpa using hp)
    · apply hna
      have : -a = (1 + p) * q * (q⁻¹ * q⁻¹) := by
        field_simp
        linear_combination he
      rw [this]
      exact P.mul_mem (P.mul_mem (P.add_mem P.one_mem hp) hq) (hsq _)
  exact ha (hmax Q (fun x => hPQ (hsq x)) hQneg hPQ ⟨0, P.zero_mem, 1, P.one_mem, by ring⟩)

/-- **Artin–Schreier** (one direction): a field in which `-1` is not a sum of squares is
orderable. -/
theorem exists_linearOrder_of_not_isSumSq_neg_one (h : ¬ IsSumSq (-1 : K)) :
    ∃ _ : LinearOrder K, IsStrictOrderedRing K := by
  classical
  obtain ⟨P, hsq, hneg, hmax⟩ := exists_maximal_preordering h
  have hpt : P.IsPointed := fun x hx hnx => by
    by_contra hx0
    apply hneg
    have : (-1 : K) = -x * x * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact P.mul_mem (P.mul_mem hnx hx) (hsq _)
  have hsp : P.IsSpanning :=
    fun a => mem_or_neg_mem_of_maximal hsq hneg hmax a
  let _ : LinearOrder K := LinearOrder.ofAddSubmonoid hpt hsp
  have : IsOrderedRing K := IsOrderedRing.ofSubsemiring hpt
  exact ⟨_, IsOrderedRing.toIsStrictOrderedRing K⟩

/-- In a Pythagorean field every sum of squares is a square. -/
theorem exists_mul_self_of_isSumSq (hpy : ∀ x y : K, ∃ z : K, x * x + y * y = z * z) {s : K}
    (hs : IsSumSq s) : ∃ z : K, s = z * z := by
  induction hs with
  | zero => exact ⟨0, by ring⟩
  | sq_add a _ ih =>
    obtain ⟨w, rfl⟩ := ih
    obtain ⟨z, hz⟩ := hpy a w
    exact ⟨z, hz⟩

/-- **Core of T_100571.** A perfect Pythagorean field that admits no field ordering is quadratically
closed.  In characteristic `2` perfectness makes Frobenius onto.  Otherwise `-1` is a sum of
squares (Artin–Schreier), hence a square `s²`, and
`x = ((x + 1) / 2)² + (s (x - 1) / 2)²` is a square. -/
theorem exists_mul_self_of_pythagorean [PerfectField K]
    (hpy : ∀ x y : K, ∃ z : K, x * x + y * y = z * z)
    (hno : ¬ ∃ _ : LinearOrder K, IsStrictOrderedRing K) (x : K) : ∃ y : K, x = y * y := by
  by_cases h2 : ringChar K = 2
  · have : CharP K 2 := ringChar.of_eq h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨(frobeniusEquiv K 2).symm x, ?_⟩
    have := frobenius_apply_frobeniusEquiv_symm K 2 x
    rw [frobenius_def, pow_two] at this
    exact this.symm
  · have h2' : (2 : K) ≠ 0 := Ring.two_ne_zero h2
    obtain ⟨s, hs⟩ : ∃ s : K, (-1 : K) = s * s := by
      by_contra hns
      exact hno (exists_linearOrder_of_not_isSumSq_neg_one fun h =>
        hns (exists_mul_self_of_isSumSq hpy h))
    obtain ⟨z, hz⟩ := hpy ((x + 1) / 2) (s * (x - 1) / 2)
    refine ⟨z, ?_⟩
    rw [← hz]
    field_simp
    linear_combination (x - 1) ^ 2 * hs

/-- A periodic field (`∀ x, ∃ n > 1, x ^ n = x`) is perfect: Frobenius `y ↦ y ^ p` is injective on
the finite set of powers of `x` and maps it into itself, so it hits `x`. -/
theorem perfectField_of_periodic (h : ∀ x : K, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : PerfectField K := by
  obtain ⟨p, hp⟩ := ExpChar.exists K
  suffices hs : Function.Surjective (frobenius K p) by
    have := PerfectRing.ofSurjective K p hs
    exact PerfectRing.toPerfectField K p
  intro x
  obtain ⟨n, hn, hx⟩ := h x
  have hfin := Periodic.powSet_finite hn hx
  have hmaps : Set.MapsTo (frobenius K p) (Periodic.powSet x) (Periodic.powSet x) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i * p, by simp only [frobenius_def]; exact pow_mul x i p⟩
  have hbij := (hfin.injOn_iff_bijOn_of_mapsTo hmaps).1 (frobenius_inj K p).injOn
  obtain ⟨y, -, hy⟩ := hbij.surjOn (by simpa using Periodic.pow_mem_powSet x 1)
  exact ⟨y, hy⟩

/-- A periodic field is not orderable (`2 ^ n = 2` with `n > 1` is impossible in an ordered
field). -/
theorem not_exists_linearOrder_of_periodic (h : ∀ x : K, ∃ n : ℕ, 1 < n ∧ x ^ n = x) :
    ¬ ∃ _ : LinearOrder K, IsStrictOrderedRing K := by
  rintro ⟨_, _⟩
  obtain ⟨n, hn, h2⟩ := h 2
  have : (2 : K) ^ 1 < 2 ^ n := pow_lt_pow_right₀ (by norm_num) hn
  rw [pow_one, h2] at this
  exact lt_irrefl _ this

end PythagoreanFieldHelpers

end DartLean
