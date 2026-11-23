module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Triangular.TriangularRefutations
public import DartLean.Slop.Rings.R_19.Def
public import DartLean.Rings.R_1.Def

@[expose] public section

/-! # `RING_000001` (`ℤ`) is the center of `RING_000019` (`[[ℤ, ℚ], [0, ℚ]]`)

A central `[[a, n], [0, b]]` has `n = 0` (commute with `E₁₁`) and `a = b` in `ℚ` (commute with
`[[0, 1], [0, 0]]`), so it is the integer cast `[[a, 0], [0, a]]`; `ℤ → Z(R_19)` is injective
because `ℤ → ℚ` is.  Not a DaRT row. -/

namespace DartLean

namespace RR_100023

/-- An integer cast in `R_19` is `[[m, 0], [0, m]]`. -/
theorem intCast_eq (m : ℤ) : (m : R_19) = R_19.mk m m 0 := by
  refine Triangular.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_intCast]; exact (R_19.fst_mk _ _ _).symm
  · rw [TrivSqZeroExt.snd_intCast, R_19.mk, Triangular.snd_mk]; rfl

/-- **A central element of `R_19` is an integer cast.** -/
theorem eq_intCast_of_mem_center {z : R_19} (hz : z ∈ Subring.center R_19) :
    z = ((z.fst.1 : ℤ) : R_19) := by
  have hsm := Triangular.fst_smul_eq_op_snd_smul_of_mem_center (z := z) hz (R_19N.of 1)
  change ((z.fst.1 • (1 : ℚ)) : ℚ) = 1 * z.fst.2 at hsm
  rw [zsmul_eq_mul, mul_one, one_mul] at hsm
  obtain ⟨a, b, n, rfl⟩ := R_19.exists_mk z
  have he := Subring.mem_center_iff.mp hz (R_19.mk 1 0 0)
  rw [R_19.mk_mul_mk, R_19.mk_mul_mk, R_19.mk_eq_mk_iff] at he
  have hn : n = 0 := by simpa using he.2.2
  simp only [R_19.fst_mk] at hsm ⊢
  rw [intCast_eq, hn, hsm]

/-- **`Z(R_19) ≅ ℤ`.** -/
noncomputable def centerEquiv : R_1 ≃+* Subring.center R_19 := by
  refine RingEquiv.ofBijective (Int.castRingHom (Subring.center R_19)) ⟨?_, ?_⟩
  · intro m k hmk
    have h := congrArg (fun z : Subring.center R_19 => (z : R_19)) hmk
    change (((show ℤ from m) : R_19)) = ((show ℤ from k) : R_19) at h
    rw [intCast_eq, intCast_eq, R_19.mk_eq_mk_iff] at h
    exact h.1
  · rintro ⟨z, hz⟩
    refine ⟨z.fst.1, Subtype.ext ?_⟩
    exact (eq_intCast_of_mem_center hz).symm

end RR_100023

/-- `RING_000001` (`ℤ`) `CENTER_OF` `RING_000019` (`[[ℤ, ℚ], [0, ℚ]]`): the center is the
scalar matrices `[[m, 0], [0, m]]`, `m ∈ ℤ`. Not a DaRT row. -/
@[dart_ring_rel]
theorem RR_100023 : CenterOf R_1 R_19 := ⟨RR_100023.centerEquiv⟩

end DartLean
