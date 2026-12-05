module

public import DartLean.Slop.Rings.R_102239.Def
public import DartLean.Slop.Distributive.PIRDistributive

@[expose] public section

/-! # Principal injectivity and one-sided distributivity of R_102239 -/

namespace DartLean

namespace R102239

open R102239Coeff
open DartLean.R102239.Quotient (B pair)

private theorem left_symbol_divisibility (a b : B)
    (h : ∀ W, ∃ d : Coord W, coordinateMap W b = d * coordinateMap W a) :
    ∃ d : B, b = d * a := by
  obtain ⟨a, q, rfl⟩ := Quotient.pair_surjective a
  obtain ⟨b, p, rfl⟩ := Quotient.pair_surjective b
  by_cases ha : a = 0
  · subst a
    by_cases hq : q = 0
    · subst q
      obtain ⟨d, hd⟩ := h trivialPlace
      have hh : pair b p = 0 := coordinateMap_injective trivialPlace (by simpa using hd)
      exact ⟨0, by simpa using hh⟩
    · obtain ⟨d, hd⟩ := h trivialPlace
      have hb : b = 0 := by
        apply coeff_injective trivialPlace
        simpa [TrivSqZeroExt.fst_mul] using congrArg TrivSqZeroExt.fst hd
      subst b
      exact ⟨pair (p / q) 0, by rw [Quotient.pair_mul]; simp [div_mul_cancel₀ _ hq]⟩
  · obtain ⟨u, hu⟩ := (Quotient.isUnit_pair (b := q) ha).exists_left_inv
    exact ⟨pair b p * u, by rw [mul_assoc, hu, mul_one]⟩

private theorem conjugate_uniformizer (a : K) :
    uniformizer * scalar a * uniformizer⁻¹ = scalar (σ.symm a) := by
  have h := Series.scalar_mul_t σ (σ.symm a)
  rw [RingEquiv.apply_symm_apply] at h
  rw [← h, mul_assoc, mul_inv_cancel₀ uniformizer_ne_zero, mul_one]

private theorem ratio_mem_of_coordinate (W : Place) {h : D} (hh : h ≠ 0) (k : D)
    {z : V W} (hz : radicalRep k - radicalRep h * (z : Series.Q σ) ∈ V W) :
    σ.symm ((k / h : D) : K) ∈ W.val := by
  have hcancel : (scalar ((h : K)⁻¹)) * scalar (h : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (show (h : K) ≠ 0 from fun e => hh (Subtype.ext e)),
      map_one]
  have hm := Series.t_scalar_mul_mem_V σ W.val ((h : K)⁻¹) hz
  have hm' : uniformizer * scalar ((h : K)⁻¹) *
      (radicalRep k - radicalRep h * (z : Series.Q σ)) =
      scalar (σ.symm ((k / h : D) : K)) - (z : Series.Q σ) := by
    rw [mul_sub]
    congr 1
    · unfold radicalRep
      rw [← mul_assoc, mul_assoc uniformizer, ← map_mul]
      change uniformizer * scalar ((h : K)⁻¹ * (k : K)) * uniformizer⁻¹ =
        scalar (σ.symm ((k / h : D) : K))
      rw [conjugate_uniformizer]
      congr 2
      change (h : K)⁻¹ * (k : K) = (k : K) / (h : K)
      rw [div_eq_mul_inv, mul_comm]
    · rw [← mul_assoc, radicalRep, ← mul_assoc, mul_assoc uniformizer, hcancel, mul_one,
        mul_inv_cancel₀ uniformizer_ne_zero, one_mul]
  rw [hm'] at hm
  exact (Series.scalar_mem_V σ W.val _).mp
    (by simpa using (V W).add_mem hm z.property)

private theorem right_symbol_divisibility (a b : B)
    (h : ∀ W, ∃ d : Coord W, coordinateMap W b = coordinateMap W a * d) :
    ∃ d : B, b = a * d := by
  obtain ⟨a, q, rfl⟩ := Quotient.pair_surjective a
  obtain ⟨b, p, rfl⟩ := Quotient.pair_surjective b
  by_cases ha : a = 0
  · subst a
    by_cases hq : q = 0
    · subst q
      obtain ⟨d, hd⟩ := h trivialPlace
      have hh : pair b p = 0 := coordinateMap_injective trivialPlace (by simpa using hd)
      exact ⟨0, by simpa using hh⟩
    · have hb : b = 0 := by
        obtain ⟨d, hd⟩ := h trivialPlace
        apply coeff_injective trivialPlace
        simpa [TrivSqZeroExt.fst_mul] using congrArg TrivSqZeroExt.fst hd
      subst b
      have hr := mem_tail_of_forall_place (p / q).property fun W => by
        obtain ⟨d, hd⟩ := h W
        obtain ⟨z, r, rfl⟩ := Idealization.pair_surjective (V W) d
        rw [coordinateMap_pair, coordinateMap_pair, Idealization.pair_mul] at hd
        have hsd := congrArg TrivSqZeroExt.snd hd
        change Idealization.cls (V W) (radicalRep p) =
          Idealization.cls (V W) ((coeff W (0 : D) : Series.Q σ) * r +
            radicalRep q * (z : Series.Q σ)) at hsd
        rw [map_zero, Subring.coe_zero, zero_mul, zero_add] at hsd
        exact ratio_mem_of_coordinate W hq p ((Idealization.cls_eq _ _ _).mp hsd)
      let d : D := ⟨_, hr⟩
      have hd : Quotient.shift d = p / q := by
        apply Subtype.ext
        exact σ.apply_symm_apply _
      refine ⟨pair d 0, ?_⟩
      rw [Quotient.pair_mul, hd, zero_mul, zero_mul, zero_add, mul_comm q, div_mul_cancel₀ _ hq]
  · obtain ⟨u, hu⟩ := (Quotient.isUnit_pair (b := q) ha).exists_right_inv
    exact ⟨u * pair b p, by rw [← mul_assoc, hu, one_mul]⟩

end R102239

open R102239 R102239Coeff

theorem P_95_left_R_102239 : P_95.left R_102239 :=
  principal_injective_left coordinateMap
    (fun W => Idealization.principal_injective_left (V W) (Series.total σ W.val))
    right_symbol_divisibility

theorem P_95_right_R_102239 : P_95.right R_102239 :=
  principal_injective_right coordinateMap
    (fun W => Idealization.principal_injective_right (V W) (Series.total σ W.val))
    left_symbol_divisibility

theorem P_104_left_R_102239 : P_104.left R_102239 :=
  distributive_left coordinateMap
    (fun a b => by
      rcases Quotient.left_comparable a b with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact Or.inl ⟨z, hz.symm⟩
      · exact Or.inr ⟨z, hz.symm⟩)
    (fun W => Idealization.left_comparable (V W) (Series.total σ W.val))

theorem not_P_104_right_R_102239 : ¬ P_104.right R_102239 :=
  fun h => Quotient.not_distributive_right
    (PIRDistributive.P_104_right_of_surjective (symbol coordinateMap)
      (symbol_surjective coordinateMap) h)

end DartLean
