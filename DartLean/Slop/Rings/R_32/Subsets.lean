module

public import DartLean.Slop.Rings.R_32.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_32_jacobson_eq : Ring.jacobson R_32 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hx0
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hne : p.eval 1 ≠ 0 ∨ p.eval (-1) ≠ 0 := by
    rw [← not_and_or]
    rintro ⟨h1, h2⟩
    exact hx0 (R_32_toPairQuot_injective (by rw [R_32_toPairQuot_mk, h1, h2]; exact (map_zero _).symm))
  rcases hne with hn | hn
  · exact R_32_not_mem_jacobson_of_ne_zero (by norm_num) hn hx
  · exact R_32_not_mem_jacobson_of_ne_zero (by norm_num) hn hx

@[dart_ring_fact]
theorem R_32_nilpotents_eq : nilpotents R_32 = {0} := by
  dsimp [R_32, nilpotents]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    apply R_32_toPairQuot_injective
    have : IsNilpotent (R_32_toPairQuot x) := hx.map R_32_toPairQuot
    simpa using this.eq_zero
  · rintro rfl
    exact IsNilpotent.zero

@[dart_ring_fact]
theorem R_32_idempotents_eq : idempotents R_32 = {0, 1} := by
  dsimp [R_32, idempotents]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hidem : IsIdempotentElem (R_32_toPairQuot (Ideal.Quotient.mk R_32_ideal p)) := hx.map _
    rw [R_32_toPairQuot_mk] at hidem
    have h1 : IsIdempotentElem (p.eval 1) := congrArg Prod.fst hidem
    have h2 : IsIdempotentElem (p.eval (-1)) := congrArg Prod.snd hidem
    have hpar : (2 : ℤ) ∣ p.eval 1 - p.eval (-1) := by
      simpa using Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) p
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp h1 with he1 | he1 <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp h2 with he2 | he2
    · exact Or.inl (R_32_toPairQuot_injective (by rw [R_32_toPairQuot_mk, he1, he2]; simp))
    · rw [he1, he2] at hpar; omega
    · rw [he1, he2] at hpar; omega
    · exact Or.inr (R_32_toPairQuot_injective (by rw [R_32_toPairQuot_mk, he1, he2]; simp))
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

@[dart_ring_fact]
theorem R_32_units_eq : units R_32 = {x | ((R_32_toPairQuot x).1 = 1 ∨ (R_32_toPairQuot x).1 = -1) ∧
    ((R_32_toPairQuot x).2 = 1 ∨ (R_32_toPairQuot x).2 = -1)} := by
  ext x
  constructor
  · intro hx
    have := (hx : IsUnit x).map R_32_toPairQuot
    rw [Prod.isUnit_iff, Int.isUnit_iff, Int.isUnit_iff] at this
    exact this
  · intro h
    have hXX : (Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ)) *
        (Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ)) = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk R_32_ideal), Ideal.Quotient.eq, ← sq]
      exact Ideal.mem_span_singleton_self _
    have hXu : IsUnit (Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ)) :=
      IsUnit.of_mul_eq_one _ hXX
    have hX : R_32_toPairQuot (Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ)) = (1, -1) := by
      rw [R_32_toPairQuot_mk]; simp
    obtain ⟨h1 | h1, h2 | h2⟩ := h
    · have : x = 1 := R_32_toPairQuot_injective (by rw [map_one]; exact Prod.ext h1 h2)
      rw [this]; exact isUnit_one
    · have : x = Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ) :=
        R_32_toPairQuot_injective (by rw [hX]; exact Prod.ext h1 h2)
      rw [this]; exact hXu
    · have : x = -Ideal.Quotient.mk R_32_ideal (X : Polynomial ℤ) :=
        R_32_toPairQuot_injective (by rw [map_neg, hX]; exact Prod.ext (by simpa using h1) (by simpa using h2))
      rw [this]; exact hXu.neg
    · have : x = -1 := R_32_toPairQuot_injective (by rw [map_neg, map_one]; exact Prod.ext (by simpa using h1) (by simpa using h2))
      rw [this]; exact isUnit_one.neg

@[dart_ring_fact]
theorem R_32_zeroDivisors_eq : zeroDivisors R_32 =
    {x | (R_32_toPairQuot x).1 = 0 ∨ (R_32_toPairQuot x).2 = 0} := by
  ext x
  rw [mem_zeroDivisors_iff_exists_ne_zero (R := R_32)]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h1 := congrArg R_32_toPairQuot hyx
    have hy' : ¬ ((R_32_toPairQuot y).1 = 0 ∧ (R_32_toPairQuot y).2 = 0) := fun h =>
      hy (R_32_toPairQuot_injective (by rw [map_zero]; exact Prod.ext h.1 h.2))
    rw [map_mul, map_zero] at h1
    have e1 : (R_32_toPairQuot y).1 * (R_32_toPairQuot x).1 = 0 := congrArg Prod.fst h1
    have e2 : (R_32_toPairQuot y).2 * (R_32_toPairQuot x).2 = 0 := congrArg Prod.snd h1
    by_cases h0 : (R_32_toPairQuot y).1 = 0
    · right
      have : (R_32_toPairQuot y).2 ≠ 0 := fun h => hy' ⟨h0, h⟩
      exact (mul_eq_zero.mp e2).resolve_left this
    · left
      exact (mul_eq_zero.mp e1).resolve_left h0
  · rintro (h | h)
    · refine ⟨Ideal.Quotient.mk R_32_ideal (1 + X : Polynomial ℤ), ?_, ?_⟩
      · intro h0
        have := congrArg (fun z => (R_32_toPairQuot z).1) h0
        simp [R_32_toPairQuot_mk] at this
      · refine R_32_toPairQuot_injective ?_
        rw [map_mul, map_zero, R_32_toPairQuot_mk]
        refine Prod.ext ?_ ?_ <;> simp [h]
    · refine ⟨Ideal.Quotient.mk R_32_ideal (1 - X : Polynomial ℤ), ?_, ?_⟩
      · intro h0
        have := congrArg (fun z => (R_32_toPairQuot z).2) h0
        simp [R_32_toPairQuot_mk] at this
      · refine R_32_toPairQuot_injective ?_
        rw [map_mul, map_zero, R_32_toPairQuot_mk]
        refine Prod.ext ?_ ?_ <;> simp [h]

end DartLean
