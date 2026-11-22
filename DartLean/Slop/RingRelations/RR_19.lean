module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Rings.R_168.UnitVectors

@[expose] public section

namespace DartLean

/-- The evaluation `x_i ↦ e_i` (the `i`-th coordinate indicator), a ring homomorphism
`MvPolynomial ℕ ℤ →+* R_168` since `R_168` is (as any ring) a `ℤ`-algebra canonically. -/
noncomputable def RR_19.f : MvPolynomial ℕ ℤ →+* R_168 :=
  MvPolynomial.eval₂Hom (Int.castRingHom R_168) R_168_e

/-- Evaluation of `R_168` at coordinate `j`, as a ring homomorphism to `ℤ`. -/
noncomputable def RR_19.evj (j : ℕ) : R_168 →+* ℤ :=
  (Pi.evalRingHom (fun _ : ℕ => ℤ) j).comp evConstIntSubring.subtype

theorem RR_19.evj_apply (j : ℕ) (x : R_168) :
    RR_19.evj j x = evConstIntSubring.subtype x j := rfl

theorem RR_19.evj_e (j i : ℕ) : RR_19.evj j (R_168_e i) = if j = i then 1 else 0 := by
  rw [RR_19.evj_apply,
    show evConstIntSubring.subtype (R_168_e i) = Pi.single i 1 from evConstIntE_coe i]
  by_cases h : j = i
  · subst h; simp [Pi.single_eq_same]
  · simp [h]

theorem RR_19.evj_f_C (j : ℕ) (c : ℤ) : RR_19.evj j (RR_19.f (MvPolynomial.C c)) = c := by
  rw [RR_19.f, MvPolynomial.eval₂Hom_C]
  exact map_intCast (RR_19.evj j) c

theorem RR_19.evj_f_X (j i : ℕ) : RR_19.evj j (RR_19.f (MvPolynomial.X i)) = if j = i then 1 else 0 := by
  rw [RR_19.f, MvPolynomial.eval₂Hom_X', RR_19.evj_e]

theorem RR_19.f_surjective : Function.Surjective RR_19.f := by
  rintro ⟨a, ha⟩
  obtain ⟨b, N, hN⟩ := mem_evConstIntSubring.mp ha
  refine ⟨MvPolynomial.C b + ∑ i ∈ Finset.range N, MvPolynomial.C (a i - b) * MvPolynomial.X i, ?_⟩
  apply Subtype.ext
  funext j
  change RR_19.evj j (RR_19.f
      (MvPolynomial.C b + ∑ i ∈ Finset.range N, MvPolynomial.C (a i - b) * MvPolynomial.X i)) = a j
  have key : RR_19.evj j (RR_19.f
      (MvPolynomial.C b + ∑ i ∈ Finset.range N, MvPolynomial.C (a i - b) * MvPolynomial.X i))
      = b + ∑ i ∈ Finset.range N, (a i - b) * (if j = i then 1 else 0) := by
    simp only [map_add, map_sum, map_mul, RR_19.evj_f_C, RR_19.evj_f_X]
  rw [key]
  by_cases hj : j < N
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro hjN; exact absurd (Finset.mem_range.mpr hj) hjN
  · rw [Finset.sum_eq_zero, add_zero]
    · exact (hN j (not_lt.mp hj)).symm
    · intro i hi
      have : i ≠ j := by
        intro h; exact hj (h ▸ Finset.mem_range.mp hi)
      simp [Ne.symm this]

/-- `RINGRELATION_000019`: `RING_000168` (eventually constant sequences in `ℤ`) `IMAGE_OF`
`RING_000167` (`ℤ[x_0, x_1, x_2, …]`). Substituting `x_i ↦ e_i` (the coordinate indicator
sequences) surjects onto `R_168`: any eventually-constant sequence with eventual value `b` from
index `N` on is `C b + ∑_{i<N} C(a_i - b) · x_i`. -/
@[dart_ring_rel]
theorem RR_19 : ImageOf R_168 R_167 :=
  ⟨RR_19.f, RR_19.f_surjective⟩

end DartLean
