module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.Rings.R_50.Def

@[expose] public section

namespace DartLean

namespace RR_90

/-- `ℝ[x, y, z] → ℝ[ε]`, `x ↦ ε`, `y, z ↦ 0`. -/
noncomputable def aevalD : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] R_49 :=
  MvPolynomial.aeval ![TrivSqZeroExt.inr 1, 0, 0]

theorem I_50_le_ker_aevalD : I_50 ≤ RingHom.ker aevalD.toRingHom := by
  rw [I_50, Ideal.span_le]
  rintro f (rfl | rfl | rfl | rfl | rfl) <;>
    simp [RingHom.mem_ker, aevalD, R_49, pow_two, DualNumber.eps_mul_eps]

/-- `R_50 → ℝ[ε]`, descended from `aevalD`. -/
noncomputable def toDual : R_50 →+* R_49 :=
  Ideal.Quotient.lift I_50 aevalD.toRingHom fun _ ha => I_50_le_ker_aevalD ha

@[simp]
theorem toDual_π (f : MvPolynomial (Fin 3) ℝ) : toDual (π_50 f) = aevalD f := rfl

/-- The `R_49`-algebra map agrees with `TrivSqZeroExt.inl` (both come from the same underlying
`TrivSqZeroExt ℝ ℝ` instance). -/
theorem algebraMap_R49_eq_inl (r : ℝ) : algebraMap ℝ R_49 r = TrivSqZeroExt.inl r := rfl

theorem toDual_surjective : Function.Surjective toDual := by
  intro d
  refine ⟨π_50 (MvPolynomial.C d.fst + MvPolynomial.C d.snd * MvPolynomial.X 0), ?_⟩
  rw [toDual_π]
  simp only [map_add, map_mul, aevalD, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, algebraMap_R49_eq_inl]
  apply TrivSqZeroExt.ext <;>
    simp [R_49, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]

end RR_90

/-- `RINGRELATION_000090`: `RING_000049` (`ℝ[x]/(x²)`) `IMAGE_OF` `RING_000050`
(`ℝ[x, y, z]/(x², y², xz, yz, z² − xy)`). The map sends `x ↦ ε`, `y, z ↦ 0`: every generator of
the defining ideal of `R_50` lies in its kernel, and every element `a + bε` of the dual numbers
is hit by the class of `a + bx`. -/
@[dart_ring_rel]
theorem RR_90 : ImageOf R_49 R_50 :=
  ⟨RR_90.toDual, RR_90.toDual_surjective⟩

end DartLean
