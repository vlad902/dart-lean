module

public import DartLean.RingProperties.P_69.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.RingProperties.P_105.Def
public import DartLean.Slop.RingTheorems.T_273
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.FreeField.UniversalField

@[expose] public section

/-! # The "division ring ⊇ non-Ore domain" `MP_3` engine

A domain `T` with two nonzero elements `a, b` whose principal left ideals meet trivially
(`p * a = q * b → q * b = 0`) is not left Ore (`P_94`, `P_69`), not duo (`P_84`), not uniform
(`P_105`), and has infinite left uniform dimension (`P_85`, hence not Goldie `P_86`) — the last via
Lam's independence lemma `linearIndependent_of_ne_common_left_multiple` (`T_273`).  Every division
ring has all six properties.  So any such `T` embedded in a division ring refutes `MP_3` for each of
them; the free algebra `ℚ⟨x,y⟩ = RING_000165` embeds in its universal field of fractions (the free
field, `FreeField.hasUniversalFieldOfFractions_freeAlgebra`). -/

namespace DartLean

namespace NonOreDomain

section Domain

variable {T : Type*} [Ring T] [IsDomain T] {a b : T}

theorem not_P_94_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_94.left T := fun h => by
  obtain ⟨r', s', hrs⟩ := (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors).mp h b
    ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
  exact mul_ne_zero (nonZeroDivisors.coe_ne_zero s') hb (hz _ _ hrs.symm)

theorem not_P_69_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_69.left T := fun h => not_P_94_left ha hb hz h.2

theorem not_P_85_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_85.left T := fun hfd => hfd ⟨fun i => T ∙ (b * a ^ i), fun n => by
      simp only [ne_eq, Submodule.span_singleton_eq_bot]
      exact mul_ne_zero hb (pow_ne_zero n ha),
      (iSupIndep_iff_linearIndependent_of_ne_zero
        (fun i => mul_ne_zero hb (pow_ne_zero i ha))).mpr
        (linearIndependent_of_ne_common_left_multiple ha hb hz)⟩

theorem not_P_86_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_86.left T := fun h => not_P_85_left ha hb hz h.1

omit [IsDomain T] in
theorem not_P_105_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_105.left T := by
  rintro ⟨_, h⟩
  refine h (Ideal.span {a}) (Ideal.span {b}) ?_ ?_ ?_
  · rwa [ne_eq, Ideal.span_singleton_eq_bot]
  · rwa [ne_eq, Ideal.span_singleton_eq_bot]
  · rw [eq_bot_iff]
    rintro z ⟨hza, hzb⟩
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hza
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hzb
    rw [Ideal.mem_bot, ← hq]
    exact hz p q hq.symm

theorem not_P_84_left (ha : a ≠ 0) (hb : b ≠ 0) (hz : ∀ p q : T, p * a = q * b → q * b = 0) :
    ¬ P_84.left T := by
  intro h
  have := h (Ideal.span {a})
  have hab : a * b ∈ Ideal.span {a} := Ideal.mul_mem_right b _ (Ideal.subset_span rfl)
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hab
  exact mul_ne_zero ha hb (hz p a hp)

end Domain

section DivisionRing

variable (K : Type*) [DivisionRing K]

theorem P_94_left_of_divisionRing : P_94.left K :=
  (OreLocalization.nonempty_oreSet_iff_of_noZeroDivisors).mpr fun r s =>
    ⟨r * (s : K)⁻¹, 1, by
      rw [Submonoid.coe_one, one_mul, mul_assoc,
        inv_mul_cancel₀ (nonZeroDivisors.coe_ne_zero s), mul_one]⟩

theorem P_69_left_of_divisionRing : P_69.left K :=
  ⟨inferInstance, P_94_left_of_divisionRing K⟩

theorem P_85_left_of_divisionRing : P_85.left K :=
  findim_of_oreSet (P_94_left_of_divisionRing K)

theorem P_86_left_of_divisionRing : P_86.left K :=
  ⟨P_85_left_of_divisionRing K, inferInstance⟩

theorem P_84_left_of_divisionRing : P_84.left K := fun I => by
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;> infer_instance

theorem P_105_left_of_divisionRing : P_105.left K :=
  ⟨inferInstance, fun I J hI hJ => by
    rw [(Ideal.eq_bot_or_top I).resolve_left hI, (Ideal.eq_bot_or_top J).resolve_left hJ]
    simp⟩

end DivisionRing

/-- The free algebra `k⟨X⟩` is a subring of a division ring (its universal field of fractions). -/
theorem exists_divisionRing_subringOf_freeAlgebra.{u, v} (k : Type u) [Field k] (X : Type v) :
    ∃ (K : Type (max u v)) (_ : DivisionRing K), SubringOf (FreeAlgebra k X) K := by
  obtain ⟨K, _, ι, hι⟩ := FreeField.hasUniversalFieldOfFractions_freeAlgebra k X
  exact ⟨K, inferInstance, ι, hι.injective⟩

end NonOreDomain

end DartLean
