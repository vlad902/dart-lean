module

public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Regular.ExchangeMaximalBadIdeal
public import DartLean.Slop.RingTheorems.T_102303.Pivot

@[expose] public section

/-! # Principally injective McCoy rings are stably finite

If a matrix right inverse is not a left inverse, record a defect entry outside the
Jacobson radical as a generator of a nonzero principal right ideal. Finite pivot
selection preserves this generation property and gives an interpretation on a
nonzero additive subgroup of a simple right module. In the interpretation the
matrix right inverse is also a left inverse, contradicting invertibility of the
defect entry. No published source is known.
-/

namespace DartLean

open Matrix PrincipallyInjectiveMcCoy

universe u

variable {R : Type u} [Ring R]

private theorem exists_generating_of_not_mem_jacobson (hp : P_95.left R)
    {q : R} (hq : q ∉ Ring.jacobson R) : ∃ b : R, b ≠ 0 ∧ Generates b q := by
  have hex : ∃ c : R, ¬ ∃ d : R, (1 - q * c) * d = 1 := by
    by_contra! h
    apply hq
    apply ChenExchange.mem_jacobson_of_forall_right_inv
    intro c
    simpa only [mul_neg, sub_neg_eq_add] using h (-c)
  obtain ⟨c, hc⟩ := hex
  obtain ⟨b, hb0, hb⟩ := exists_separator hp (v := 1) hc
  refine ⟨b, by simpa using hb, c, ?_⟩
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at hb0
  exact hb0.symm

/-- Left principally injective left McCoy rings are stably finite. -/
@[dart_ring_theorem]
theorem T_102303 : P_95.left R ∧ P_156.left R → P_42 R := by
  classical
  rintro ⟨hp, hm⟩
  change IsStablyFiniteRing R
  refine ⟨fun n => ⟨?_⟩⟩
  intro A B hAB
  by_contra hBA
  let E := 1 - B * A
  have hE0 : E ≠ 0 := fun h => hBA (sub_eq_zero.mp h).symm
  have hE : IsIdempotentElem E := by
    change (1 - B * A) * (1 - B * A) = 1 - B * A
    have h : B * A * (B * A) = B * A := by rw [← Matrix.mul_assoc, Matrix.mul_assoc B A B, hAB, Matrix.mul_one]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, sub_self, sub_zero]
  have hEJ : E ∉ Ring.jacobson (Matrix (Fin n) (Fin n) R) :=
    fun h => hE0 (eq_zero_of_isIdempotentElem_of_mem_jacobson hE h)
  rw [ring_jacobson_matrix, Ideal.mem_matrix] at hEJ
  push Not at hEJ
  obtain ⟨i, j, hij⟩ := hEJ
  obtain ⟨b, hb, hgen⟩ := exists_generating_of_not_mem_jacobson hp hij
  let F : Finset R := Finset.univ.image (fun p : Fin n × Fin n => B p.1 p.2)
  obtain ⟨s, hs, hF⟩ := exists_translate_deciding hp hb F
  obtain ⟨l, hl, hrec⟩ := exists_translate_for_matrix hp hm A hs
  obtain ⟨K, D, rD, hD, φ, hφ⟩ := exists_interpretation hp hm hl
  have hφ' : Interprets (1 * (l * (s * b))) φ := by simpa only [one_mul] using hφ
  obtain ⟨hA, hrec⟩ := hrec 1 φ hφ'
  have hB (k m : Fin n) : B k m ∈ K :=
    hφ.mem_of_decided (decided_of_translate
      (hF _ (Finset.mem_image.mpr ⟨(k, m), Finset.mem_univ _, rfl⟩)) l)
  let A' : Matrix (Fin n) (Fin n) K := fun k m => ⟨A k m, hA k m⟩
  let B' : Matrix (Fin n) (Fin n) K := fun k m => ⟨B k m, hB k m⟩
  have hAB' : A' * B' = 1 := by
    have hinj : Function.Injective (K.subtype.mapMatrix : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) R) := by
      intro X Y h
      ext k m
      exact congrArg (fun M : Matrix (Fin n) (Fin n) R => M k m) h
    apply hinj
    rw [map_mul, map_one]
    exact hAB
  have hAB'' : interpretMatrix φ A hA * interpretMatrix φ B hB = 1 := by
    change φ.mapMatrix A' * φ.mapMatrix B' = 1
    rw [← map_mul, hAB', map_one]
  have hBA'' := hrec (interpretMatrix φ B hB) hAB''
  let E' : Matrix (Fin n) (Fin n) K := 1 - B' * A'
  have hE' : K.subtype.mapMatrix E' = E := by simp only [E', map_sub, map_mul, map_one]; rfl
  have hzero : φ.mapMatrix E' = 0 := by
    rw [show φ.mapMatrix E' = 1 - interpretMatrix φ B hB * interpretMatrix φ A hA from by
      simp only [E', map_sub, map_one, map_mul]; rfl, hBA'', sub_self]
  have hgen' : Generates (l * (s * b)) ((E' i j : K) : R) := by
    have he := congrArg (fun M : Matrix (Fin n) (Fin n) R => M i j) hE'
    change ((E' i j : K) : R) = E i j at he
    rw [he]
    exact (hgen.translate s).translate l
  have hu := hφ.isUnit_of_generates (E' i j) hgen'
  have hz : φ (E' i j) = 0 := congrArg (fun M : Matrix (Fin n) (Fin n) D => M i j) hzero
  exact not_isUnit_zero (hz ▸ hu)

/-- Right principally injective right McCoy rings are stably finite. -/
theorem T_102303_mirror : P_95.right R ∧ P_156.right R → P_42 R :=
  fun h => (SymmetricRingProperty.symmetric_iff R P_42).mpr (T_102303 (R := Rᵐᵒᵖ) h)

end DartLean
