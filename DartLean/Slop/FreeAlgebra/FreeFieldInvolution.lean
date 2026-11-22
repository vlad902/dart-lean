module

public import DartLean.Slop.FreeField.Interface

@[expose] public section

/-! # Involutions of a universal field of fractions

If `ρ` is an involutive anti-automorphism of a ring `R` (as a ring hom `R →+* Rᵐᵒᵖ` with
`unop ∘ ρ ∘ unop ∘ ρ = id`), it extends to an involution of the universal field of fractions
`K` of `R`: a full matrix `A` stays full after applying `ρ` entrywise and transposing, so
`ι ∘ ρ : R → Kᵐᵒᵖ` is full-inverting and lifts to `K → Kᵐᵒᵖ`; its square fixes `ι(R)`, hence is the
identity.  For the free algebra, word reversal gives the involution of the free field
(Cohn, *Skew Fields* §4.5).
-/

namespace DartLean.FreeField

open Matrix MulOpposite

universe u v

/-- Transposing and passing to `ᵐᵒᵖ` preserves invertibility of square matrices. -/
theorem isUnit_transpose_op {K : Type*} [Ring K] {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : IsUnit M) : IsUnit (of fun i j => op (M j i)) := by
  obtain ⟨w, rfl⟩ := hM
  have key : ∀ (P Q : Matrix (Fin n) (Fin n) K), Q * P = 1 →
      (of fun i j => op (P j i)) * (of fun i j => op (Q j i)) = 1 := by
    intro P Q hQP
    ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, ← op_mul]
    rw [← Finset.op_sum]
    have := congrFun (congrFun hQP j) i
    rw [Matrix.mul_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  exact ⟨⟨_, _, key _ _ w.inv_mul, key _ _ w.mul_inv⟩, rfl⟩

variable {R : Type u} [Ring R]

/-- An anti-automorphism maps full matrices to full matrices after transposing. -/
theorem isFull_transpose_anti (ρ : R →+* Rᵐᵒᵖ) (hρ : ∀ r, unop (ρ (unop (ρ r))) = r) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsFull A) :
    IsFull (of fun i j => unop (ρ (A j i))) := by
  intro r hr P Q hPQ
  apply hA r hr (of fun i k => unop (ρ (Q k i))) (of fun k j => unop (ρ (P j k)))
  ext i j
  have := congrFun (congrFun hPQ j) i
  rw [Matrix.mul_apply] at this
  simp only [of_apply] at this
  rw [Matrix.mul_apply]
  simp only [of_apply]
  calc ∑ k, unop (ρ (Q k i)) * unop (ρ (P j k)) = unop (ρ (∑ k, P j k * Q k i)) := by
        simp [map_sum, Finset.unop_sum]
    _ = A i j := by rw [this, hρ]

variable {K : Type v} [DivisionRing K] {ι : R →+* K}

/-- **The involution of a universal field of fractions** extending an involutive
anti-automorphism `ρ` of `R`. -/
theorem nonempty_starRing_of_anti (h : IsUniversalFieldOfFractions K ι) (ρ : R →+* Rᵐᵒᵖ)
    (hρ : ∀ r, unop (ρ (unop (ρ r))) = r) : Nonempty (StarRing K) := by
  let g : R →+* Kᵐᵒᵖ := (RingHom.op ι).comp ρ
  have hg : IsFullInverting g := by
    intro n A hA
    have hB := h.fullInverting n _ (isFull_transpose_anti ρ hρ hA)
    convert isUnit_transpose_op hB using 1
    ext i j
    simp [g]
  obtain ⟨G, hG⟩ := h.exists_lift Kᵐᵒᵖ g hg
  have hGι : ∀ r, G (ι r) = op (ι (unop (ρ r))) := fun r => by
    rw [← RingHom.comp_apply, hG]
    rfl
  let H : K →+* K := (RingEquiv.opOp K).symm.toRingHom.comp ((RingHom.op G).comp G)
  have hH : ∀ k, H k = unop (G (unop (G k))) := fun _ => rfl
  have hHι : H.comp ι = (RingHom.id K).comp ι := by
    ext r
    simp only [RingHom.comp_apply, hH, hGι, unop_op, hρ, RingHom.id_apply]
  have hinv : ∀ k, unop (G (unop (G k))) = k := fun k => by
    rw [← hH, h.ext K H (RingHom.id K) hHι, RingHom.id_apply]
  exact ⟨{ star := fun k => unop (G k)
           star_involutive := hinv
           star_mul := fun a b => by simp
           star_add := fun a b => by simp }⟩

end DartLean.FreeField
