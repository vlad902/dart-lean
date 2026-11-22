module

public import DartLean.Slop.Rings.R_24.Basis

@[expose] public section

namespace DartLean

/-! # Coordinates and the multiplication table of `RING_000024`

`co i : R_24 →+ 𝔽₂` reads off the coefficient of the `i`-th basis word
(`1, x, y, z, xy, yx, yz, zy, zx, xz, xzy, yxz, zyx`, `Basis.lean`), and the six chain
representations of `Basis.lean` turn each coordinate of a product into an explicit bilinear
expression (`co_mul_*`): every representation is upper unitriangular-by-scalar, so the entry
`(a, b)` of `ψ(r s) = ψ(r) ψ(s)` is `∑_{a ≤ k ≤ b} ψ(r)_{ak} ψ(s)_{kb}`. -/

namespace R_24

open Matrix

/-- The coefficient vector of `r` in the word basis. -/
noncomputable def coeffs (r : R_24) : Fin 13 → ZMod 2 := basisEquiv.symm r

theorem lc_coeffs (r : R_24) : lc (coeffs r) = r := basisEquiv.apply_symm_apply r

theorem lc_add (u w : Fin 13 → ZMod 2) : lc (u + w) = lc u + lc w := by
  simp [lc, add_smul, Finset.sum_add_distrib]

theorem lc_zero : lc 0 = 0 := by simp [lc]

theorem coeffs_add (r s : R_24) : coeffs (r + s) = coeffs r + coeffs s := by
  apply lc_injective
  rw [lc_add, lc_coeffs, lc_coeffs, lc_coeffs]

theorem coeffs_zero : coeffs 0 = 0 := by
  apply lc_injective
  rw [lc_coeffs, lc_zero]

/-- The `i`-th coordinate, as an additive map. -/
noncomputable def co (i : Fin 13) : R_24 →+ ZMod 2 where
  toFun r := coeffs r i
  map_zero' := by rw [coeffs_zero]; rfl
  map_add' r s := by rw [coeffs_add]; rfl

theorem co_apply (i : Fin 13) (r : R_24) : co i r = coeffs r i := rfl

theorem eq_zero_iff_co (r : R_24) : r = 0 ↔ ∀ i, co i r = 0 := by
  constructor
  · rintro rfl i; exact map_zero _
  · intro h
    rw [← lc_coeffs r]
    have : coeffs r = 0 := funext h
    rw [this, lc_zero]

noncomputable def psiA : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2) := exists_psiA.choose
noncomputable def psiB : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2) := exists_psiB.choose
noncomputable def psiC : R_24 →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2) := exists_psiC.choose
noncomputable def psiD : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) := exists_psiD.choose
noncomputable def psiE : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) := exists_psiE.choose
noncomputable def psiF : R_24 →ₐ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) := exists_psiF.choose

theorem psiA_eq (r : R_24) :
    psiA r = !![co 0 r, co 1 r, co 4 r; 0, co 0 r, co 2 r; 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiA, map_lc _ gA exists_psiA.choose_spec, matA]; rfl

theorem psiB_eq (r : R_24) :
    psiB r = !![co 0 r, co 2 r, co 6 r; 0, co 0 r, co 3 r; 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiB, map_lc _ gB exists_psiB.choose_spec, matB]; rfl

theorem psiC_eq (r : R_24) :
    psiC r = !![co 0 r, co 3 r, co 8 r; 0, co 0 r, co 1 r; 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiC, map_lc _ gC exists_psiC.choose_spec, matC]; rfl

theorem psiD_eq (r : R_24) :
    psiD r = !![co 0 r, co 1 r, co 9 r, co 10 r; 0, co 0 r, co 3 r, co 7 r;
      0, 0, co 0 r, co 2 r; 0, 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiD, map_lc _ gD exists_psiD.choose_spec, matD]; rfl

theorem psiE_eq (r : R_24) :
    psiE r = !![co 0 r, co 3 r, co 7 r, co 12 r; 0, co 0 r, co 2 r, co 5 r;
      0, 0, co 0 r, co 1 r; 0, 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiE, map_lc _ gE exists_psiE.choose_spec, matE]; rfl

theorem psiF_eq (r : R_24) :
    psiF r = !![co 0 r, co 2 r, co 5 r, co 11 r; 0, co 0 r, co 1 r, co 9 r;
      0, 0, co 0 r, co 3 r; 0, 0, 0, co 0 r] := by
  conv_lhs => rw [← lc_coeffs r]
  rw [psiF, map_lc _ gF exists_psiF.choose_spec, matF]; rfl

section mul
variable (r s : R_24)

theorem co_mul_0 : co 0 (r * s) = co 0 r * co 0 s := by
  have h := congrArg (fun M => M 0 0) (map_mul psiA r s)
  simpa [psiA_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_1 : co 1 (r * s) = co 0 r * co 1 s + co 1 r * co 0 s := by
  have h := congrArg (fun M => M 0 1) (map_mul psiA r s)
  simpa [psiA_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_2 : co 2 (r * s) = co 0 r * co 2 s + co 2 r * co 0 s := by
  have h := congrArg (fun M => M 1 2) (map_mul psiA r s)
  simpa [psiA_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_3 : co 3 (r * s) = co 0 r * co 3 s + co 3 r * co 0 s := by
  have h := congrArg (fun M => M 1 2) (map_mul psiB r s)
  simpa [psiB_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_4 : co 4 (r * s) = co 0 r * co 4 s + co 1 r * co 2 s + co 4 r * co 0 s := by
  have h := congrArg (fun M => M 0 2) (map_mul psiA r s)
  simpa [psiA_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_6 : co 6 (r * s) = co 0 r * co 6 s + co 2 r * co 3 s + co 6 r * co 0 s := by
  have h := congrArg (fun M => M 0 2) (map_mul psiB r s)
  simpa [psiB_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_8 : co 8 (r * s) = co 0 r * co 8 s + co 3 r * co 1 s + co 8 r * co 0 s := by
  have h := congrArg (fun M => M 0 2) (map_mul psiC r s)
  simpa [psiC_eq, Matrix.mul_apply, Fin.sum_univ_three] using h

theorem co_mul_9 : co 9 (r * s) = co 0 r * co 9 s + co 1 r * co 3 s + co 9 r * co 0 s := by
  have h := congrArg (fun M => M 0 2) (map_mul psiD r s)
  simpa [psiD_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

theorem co_mul_7 : co 7 (r * s) = co 0 r * co 7 s + co 3 r * co 2 s + co 7 r * co 0 s := by
  have h := congrArg (fun M => M 1 3) (map_mul psiD r s)
  simpa [psiD_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

theorem co_mul_5 : co 5 (r * s) = co 0 r * co 5 s + co 2 r * co 1 s + co 5 r * co 0 s := by
  have h := congrArg (fun M => M 0 2) (map_mul psiF r s)
  simpa [psiF_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

theorem co_mul_10 : co 10 (r * s) =
    co 0 r * co 10 s + co 1 r * co 7 s + co 9 r * co 2 s + co 10 r * co 0 s := by
  have h := congrArg (fun M => M 0 3) (map_mul psiD r s)
  simpa [psiD_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

theorem co_mul_12 : co 12 (r * s) =
    co 0 r * co 12 s + co 3 r * co 5 s + co 7 r * co 1 s + co 12 r * co 0 s := by
  have h := congrArg (fun M => M 0 3) (map_mul psiE r s)
  simpa [psiE_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

theorem co_mul_11 : co 11 (r * s) =
    co 0 r * co 11 s + co 2 r * co 9 s + co 5 r * co 3 s + co 11 r * co 0 s := by
  have h := congrArg (fun M => M 0 3) (map_mul psiF r s)
  simpa [psiF_eq, Matrix.mul_apply, Fin.sum_univ_four] using h

end mul

end R_24

end DartLean
