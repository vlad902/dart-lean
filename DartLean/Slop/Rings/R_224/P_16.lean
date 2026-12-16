module

public import DartLean.Slop.Rings.R_224.Def
public import DartLean.Slop.RingProperties.P_16.Def
import DartLean.Slop.Rings.R_125.KrullDeviation
import DartLean.Slop.Rings.R_125.Properties
import DartLean.Slop.Dimension.KrullDeviationGenerators

/-! # The Herbera–Menal restricted product is fully semiprime

A uniform bound on the number of two-sided multiples needed to generate one in the
second Weyl algebra lets us express the support idempotent of a sequence in its
generated two-sided ideal.
-/

namespace DartLean

namespace R_224

/-- Every nonzero element of the coefficient Weyl algebra generates one using at most six
two-sided multiples. -/
private theorem bounded_simplicity {a : R_125} (ha : a ≠ 0) :
    ∃ u v : Fin 6 → R_125, ∑ j, u j * a * v j = 1 := by
  let : IsSimpleRing R_125 := P_3_R_125
  let : IsNoetherianRing R_125 := R_125.leftNoetherian
  let A : Ideal R_125 := Ideal.span {a}
  have hsmall : KrullDev.Small (5 : Ordinal) A ⊤ :=
    Or.inr ⟨4, by exact_mod_cast (show (4 : ℕ) < 5 by decide),
      R_125.leftKrullDev_le_four.sub bot_le le_rfl⟩
  obtain ⟨v, hv⟩ := KrullDev.exists_mul_generators_modulo 5
    (c := a) (fun _ hs ↦ mul_ne_zero hs ha) le_top hsmall (fun x _ ↦ by
      obtain ⟨r, s, h⟩ := OreLocalization.oreCondition x
        ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩
      refine ⟨s, nonZeroDivisors.coe_ne_zero s, ?_⟩
      change (s : R_125) * x ∈ Ideal.span {a}
      rw [h]
      exact (Ideal.span {a}).mul_mem_left r (Ideal.subset_span (Set.mem_singleton a)))
  let w : Fin 6 → R_125 := Fin.cons 1 v
  have hcons : (fun i ↦ a * w i) = Fin.cons a (fun i ↦ a * v i) := by
    funext i
    cases i using Fin.cases <;> simp [w]
  have hspan : Ideal.span (Set.range fun i ↦ a * w i) = ⊤ := by
    rw [hcons, Fin.range_cons, ← Set.singleton_union, Ideal.span_union]
    exact hv
  have h1 : (1 : R_125) ∈ Ideal.span (Set.range fun i ↦ a * w i) :=
    hspan ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun R_125).mp h1
  exact ⟨u, w, by simpa only [smul_eq_mul, mul_assoc] using hu⟩

open scoped Classical in
/-- If the square of a sequence lies in a two-sided ideal, its support idempotent lies there. -/
public theorem exists_support_idempotent_mem (J : TwoSidedIdeal R_224) (a : R_224)
    (ha : a * a ∈ J) :
    ∃ E ∈ J, ∀ i, eval i E = if eval i a = 0 then 0 else 1 := by
  classical
  let e (i : ℕ) : R_125.Frac := if eval i a = 0 then 0 else 1
  have hex (i : ℕ) : ∃ u v : Fin 6 → R_125.Frac,
      (eval i a ∈ coefficientRing → (∀ j, u j ∈ coefficientRing) ∧
        (∀ j, v j ∈ coefficientRing)) ∧
      ∑ j, u j * (eval i a * eval i a) * v j = e i := by
    by_cases hz : eval i a = 0
    · exact ⟨0, 0, by simp, by simp [e, hz]⟩
    by_cases hA : eval i a ∈ coefficientRing
    · obtain ⟨b, hb⟩ := hA
      have hb₀ : b ≠ 0 := by
        intro he
        apply hz
        rw [← hb, he, map_zero]
      obtain ⟨u, v, huv⟩ := bounded_simplicity (mul_ne_zero hb₀ hb₀)
      refine ⟨fun j ↦ R_125.toFrac (u j), fun j ↦ R_125.toFrac (v j),
        fun _ ↦ ⟨fun j ↦ ⟨u j, rfl⟩, fun j ↦ ⟨v j, rfl⟩⟩, ?_⟩
      simpa only [e, ite_eq_right hz, ← hb, map_mul, map_sum, map_one] using
        congrArg R_125.toFrac huv
    · refine ⟨Fin.cons (α := fun _ ↦ R_125.Frac) (eval i a * eval i a)⁻¹ (fun _ ↦ 0),
        fun _ ↦ 1, fun h ↦ (hA h).elim, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul,
        Finset.sum_const_zero, add_zero, mul_one, e, ite_eq_right hz]
      exact inv_mul_cancel₀ (mul_ne_zero hz hz)
  choose u v huv he using hex
  let U (j : Fin 6) : R_224 := RestrictedProduct.mk (fun i ↦ u i j)
    (a.property.mono fun i hi ↦ (huv i hi).1 j)
  let V (j : Fin 6) : R_224 := RestrictedProduct.mk (fun i ↦ v i j)
    (a.property.mono fun i hi ↦ (huv i hi).2 j)
  let E : R_224 := ∑ j, U j * (a * a) * V j
  have hE (i : ℕ) : eval i E = e i := by
    dsimp only [E]
    rw [map_sum]
    simp only [map_mul]
    exact he i
  have hJ : E ∈ J := J.asIdeal.sum_mem fun j _ ↦
    J.mul_mem_right _ _ (J.mul_mem_left _ _ ha)
  exact ⟨E, hJ, hE⟩

private theorem mem_of_square_mem (J : TwoSidedIdeal R_224) (a : R_224)
    (ha : a * a ∈ J) : a ∈ J := by
  classical
  obtain ⟨E, hJ, hE⟩ := exists_support_idempotent_mem J a ha
  have hEa : E * a = a := ext fun i ↦ by
    rw [map_mul, hE]
    by_cases h : eval i a = 0 <;> simp [h]
  rw [← hEa]
  exact J.mul_mem_right _ _ hJ

end R_224

/-- Every two-sided quotient of the Herbera–Menal restricted product is semiprime. -/
@[dart_ring_property]
public theorem P_16_R_224 : P_16 R_224 := by
  intro J _
  rw [semiprime_quotient_iff]
  intro a ha
  apply R_224.mem_of_square_mem J a
  simpa only [mul_one] using ha 1

end DartLean
