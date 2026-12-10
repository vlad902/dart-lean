module

public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.RegularContinuousCorners
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.RingTheory.Idempotents.Full
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

namespace DartLean.Corner

universe u

private def cornerEquivOfEqual {R : Type u} [Ring R] {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : e = f) :
    he.Corner ≃+* hf.Corner := by
  subst f
  exact RingEquiv.refl _

/-- A semiperfect ring has a full idempotent whose corner has a product of division
rings as its radical quotient. Choose a rank-one matrix unit in each simple block. -/
theorem exists_basic_idempotent (R : Type u) [Ring R] [TauCeti.IsSemiperfectRing R] :
    ∃ (e : R) (he : IsIdempotentElem e), TwoSidedIdeal.span {e} = ⊤ ∧
      ∃ (n : ℕ) (D : Fin n → Type u) (_ : ∀ i, DivisionRing (D i)),
        Nonempty (he.Corner ⧸ Ring.jacobson he.Corner ≃+* ∀ i, D i) := by
  classical
  let J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  obtain ⟨n, D, d, hD, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ J)
  let i₀ : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
  let B := Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)
  let E : B := fun i => Matrix.single (i₀ i) (i₀ i) 1
  have hE : IsIdempotentElem E := Pi.isIdempotentElem_iff.mpr fun i => matrixUnit_idem (i₀ i)
  have hfullE : TwoSidedIdeal.span ({E} : Set B) = ⊤ := by
    let U : (i : Fin n) → Fin (d i) → B := fun i j => Pi.single i (Matrix.single j (i₀ i) 1)
    let V : (i : Fin n) → Fin (d i) → B := fun i j => Pi.single i (Matrix.single (i₀ i) j 1)
    have hUV (i : Fin n) (j : Fin (d i)) :
        U i j * E * V i j = Pi.single i (Matrix.single j j 1) := by
      funext k
      change U i j k * E k * V i j k = _
      rcases eq_or_ne k i with rfl | hk
      · simp [U, V, E]
      · simp [U, V, hk]
    have hsum : ∑ i, ∑ j, U i j * E * V i j = 1 := by
      simp_rw [hUV]
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Finset.sum_apply]
        simp only [Pi.single_eq_same]
        rw [Matrix.sum_single_one, Pi.one_apply]
      · intro i _ hik
        rw [Finset.sum_apply]
        simp [Ne.symm hik]
      · simp
    apply (TwoSidedIdeal.one_mem_iff _).mp
    rw [← hsum]
    exact sum_mem fun i _ => sum_mem fun j _ =>
      TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  let p := φ.symm E
  have hp : IsIdempotentElem p := hE.map φ.symm
  have hfullp : TwoSidedIdeal.span ({p} : Set (R ⧸ J)) = ⊤ := by
    apply (φ.toRingHom.twoSidedIdeal_span_image_eq_top_iff φ.surjective (by simp) _).mp
    simpa [p] using hfullE
  obtain ⟨e, he, hpe, hfull⟩ := TauCeti.IsSemiperfectRing.exists_isIdempotentElem_full_eq p hp hfullp
  refine ⟨e, he, hfull, n, D, hD, ⟨(CornerJ.quotientJacobsonEquiv he).trans ?_⟩⟩
  have hφe : φ (π e) = E := by rw [show π e = p from hpe, φ.apply_symm_apply]
  exact ((he.map π).cornerEquiv φ).trans
    ((cornerEquivOfEqual ((he.map π).map φ) hE hφe).trans
      (hE.cornerPiEquiv.trans (RingEquiv.piCongrRight fun i => matrixCornerEquiv (i₀ i))))

end DartLean.Corner
