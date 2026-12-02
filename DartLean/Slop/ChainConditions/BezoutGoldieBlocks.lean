module

public import DartLean.Slop.ChainConditions.BezoutCentralLift
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.RingProperties.P_67.Meta

@[expose] public section

/-! # Central blocks over a semiprime left Goldie quotient

Central idempotents of the classical left quotient ring of a left Bézout ring
are already in the ring. Clearing denominators and principalizing two
orthogonal pieces of the denominator produces the corresponding projection.
-/

namespace DartLean
namespace BezoutGoldieBlocks

open MulOpposite OreLocalization

universe v

variable {R : Type*} [Ring R]

/-- A central idempotent of the classical left quotient ring is in the image of
the left Bézout base ring. -/
theorem exists_preimage_of_central_idempotent [IsBezout R] [OreSet (nonZeroDivisors R)]
    [IsDedekindFiniteMonoid (OreLocalization (nonZeroDivisors R) R)]
    {e : OreLocalization (nonZeroDivisors R) R} (he : IsIdempotentElem e)
    (hc : e ∈ Set.center (OreLocalization (nonZeroDivisors R) R)) :
    ∃ x : R, GoldieQuotient.ι x = e := by
  obtain ⟨a, s, hs⟩ := GoldieQuotient.exists_mul_eq e
  let b := (s : R) - a
  let f : R →+* OreLocalization (nonZeroDivisors R) R := GoldieQuotient.ι
  have ha : f a = f s * e := hs.symm
  have hb : f b = f s * (1 - e) := by simp [b, mul_sub, ha]
  obtain ⟨d, hd⟩ := (IsBezout.span_pair_isPrincipal a b).principal
  have hmem {y} : y ∈ Ideal.span ({a, b} : Set R) ↔ ∃ z, z * d = y := by
    rw [hd]; exact Ideal.mem_span_singleton'
  obtain ⟨p, hp⟩ := hmem.mp (Ideal.subset_span (a := a) (by simp))
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp (hmem.mpr ⟨1, one_mul d⟩)
  have hpa : f p * f d = f a := by rw [← map_mul, hp]
  have hsum : f u * f a + f v * f b = f d := by
    simpa only [map_add, map_mul] using congrArg f huv
  have he₁ : f a * e = f a := by rw [ha, mul_assoc, he.eq]
  have he₂ : f b * e = 0 := by
    rw [hb, mul_assoc, sub_mul, one_mul, he.eq, sub_self, mul_zero]
  have hproj : f d * e = f u * f a := by
    rw [← hsum, add_mul, mul_assoc (f u), mul_assoc (f v), he₁, he₂, mul_zero, add_zero]
  have hsab : a + b = s := by dsimp [b]; abel
  obtain ⟨c, hc'⟩ := hmem.mp (hsab ▸ (Ideal.span ({a, b} : Set R)).add_mem
    (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  have hs' : f c * f d = f s := by rw [← map_mul, hc']
  have hu : IsUnit (f s) := GoldieQuotient.isUnit_ι s
  have hd' : IsUnit (f d) := by
    have hcd : (↑hu.unit⁻¹ * f c) * f d = 1 := by
      rw [mul_assoc, hs', IsUnit.val_inv_mul]
    exact ⟨⟨f d, ↑hu.unit⁻¹ * f c, mul_eq_one_symm hcd, hcd⟩, rfl⟩
  have hpe : f p * e = f p := by
    apply hd'.mul_right_cancel
    rw [mul_assoc, (hc.comm (f d)).eq, ← mul_assoc, hpa, he₁]
  have hpu : f (p * u) * e = e := by
    apply hu.mul_right_cancel
    calc
      _ = f p * (f u * f a) := by rw [map_mul, mul_assoc (f p * f u),
        (hc.comm (f s)).eq, ← ha, mul_assoc]
      _ = f a * e := by rw [← hproj, ← mul_assoc, hpa]
      _ = _ := by rw [he₁, ha, (hc.comm (f s)).eq]
  refine ⟨p * u, ?_⟩
  change f (p * u) = e
  rw [map_mul, mul_assoc, ← (hc.comm (f u)).eq, ← mul_assoc, hpe] at hpu
  simpa only [map_mul] using hpu

/-- The central matrix blocks of the classical left quotient ring pull back
to a complete orthogonal family in a left Bézout ring with nil kernel. -/
theorem exists_completeOrthogonalIdempotents_of_quotient
    {S : Type v} [Ring S] (f : R →+* S) (hf : Function.Surjective f)
    (hnil : ∀ a, f a = 0 → IsNilpotent a)
    (hker : ∀ a, f a = 0 → a ∈ Ring.jacobson R)
    (hb : IsBezout R) (h11 : P_11 S) (h86 : P_86.left S) :
    let _ := GoldieSemiprime.oreSet h11 h86
    ∃ (n : ℕ) (D : Fin n → Type v) (d : Fin n → ℕ) (_ : ∀ i, DivisionRing (D i)) (_ : ∀ i, NeZero (d i))
      (φ : OreLocalization (nonZeroDivisors S) S ≃+* (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)))
      (e : Fin n → R),
      CompleteOrthogonalIdempotents e ∧ (∀ i, e i ∈ Set.center R) ∧
        ∀ i, φ (GoldieQuotient.ι (f (e i))) = Pi.single i 1 := by
  classical
  let := GoldieSemiprime.oreSet h11 h86
  let Q := OreLocalization (nonZeroDivisors S) S
  let : IsSemisimpleRing Q := GoldieSemiprime.isSemisimpleRing_oreLocalization h11 h86
  let : IsDedekindFiniteMonoid Q := GoldieSemiprime.isDedekindFiniteMonoid_oreLocalization h11 h86
  let : IsBezout S := IsBezout.of_surjective f hf
  obtain ⟨n, D, d, hD, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing Q
  let B (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let E (i : Fin n) : ∀ j, B j := Pi.single i 1
  have hE : CompleteOrthogonalIdempotents E := by
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · change E i * E i = E i
      change Pi.single i (1 : B i) * Pi.single i 1 = Pi.single i 1
      rw [← Pi.single_mul, one_mul]
    · funext k
      change E i k * E j k = 0
      by_cases hik : k = i
      · subst k
        simp [E, Pi.single_eq_of_ne hij]
      · simp [E, Pi.single_eq_of_ne hik]
    · exact Finset.univ_sum_single 1
  have hEc (i : Fin n) : E i ∈ Set.center (∀ j, B j) := by
    apply Semigroup.mem_center_iff.mpr
    intro x
    funext j
    change x j * (E i j) = (E i j) * x j
    by_cases h : j = i
    · subst j
      simp [E]
    · simp [E, Pi.single_eq_of_ne h]
  let g : S →+* Q := GoldieQuotient.ι
  have hg : Function.Injective g := GoldieQuotient.ι_injective
  let F : Fin n → Q := fun i => φ.symm (E i)
  have hF : CompleteOrthogonalIdempotents F := by
    change CompleteOrthogonalIdempotents ((φ.symm : _ →+* Q) ∘ E)
    exact hE.map (φ.symm : _ →+* Q)
  have hFc (i : Fin n) : F i ∈ Set.center Q := (hEc i).map φ.symm.surjective
  choose x hx using fun i => exists_preimage_of_central_idempotent (hF.idem i) (hFc i)
  have hx' : g ∘ x = F := funext hx
  have hxc : CompleteOrthogonalIdempotents x :=
    (CompleteOrthogonalIdempotents.map_injective_iff g hg).mp (hx' ▸ hF)
  obtain ⟨e, he, hemap⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker f hnil hxc
    (fun i => hf (x i))
  have hmap (i : Fin n) : f (e i) = x i := congrFun hemap i
  have hxmap (i : Fin n) : g (x i) = F i := hx i
  refine ⟨n, D, d, hD, hd, φ, e, he, fun i => ?_, fun i => ?_⟩
  · apply BezoutCentralLift.mem_center_of_image hb (g.comp f) (fun a ha => hker a
      (hg (ha.trans g.map_zero.symm))) (he.idem i)
    change g (f (e i)) ∈ Set.center Q
    rw [hmap, hxmap]
    exact hFc i
  · change φ (g (f (e i))) = E i
    rw [hmap, hxmap]
    exact φ.apply_symm_apply _

end BezoutGoldieBlocks
end DartLean
