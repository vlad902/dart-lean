module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_202.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

namespace DartLean

/-- `ℕ → Fin 3`, the identity on `{0,1,2}` (and `0` elsewhere) — surjective, giving a variable
renaming `ℝ[x₀,x₁,…] ↠ ℝ[x,y,z]`. -/
noncomputable def natToFin3 (n : ℕ) : Fin 3 := if h : n < 3 then ⟨n, h⟩ else 0

theorem natToFin3_surjective : Function.Surjective natToFin3 := by
  intro i
  refine ⟨i.val, ?_⟩
  simp [natToFin3, i.isLt]

/-- `RINGRELATION_000194`: `RING_000202` (`ℝ[x,y,z]/(x²+y²+z²-1)`) `IMAGE_OF` `RING_000088`
(`ℝ[x₀,x₁,x₂,…]`). Rename `xᵢ ↦ x_{i mod 3}` (surjective onto `ℝ[x,y,z]`), then quotient. -/
@[dart_ring_rel]
theorem RR_194 : ImageOf R_202 R_88 :=
  ⟨π_202.comp (MvPolynomial.rename natToFin3).toRingHom,
    π_202_surjective.comp (MvPolynomial.rename_surjective natToFin3 natToFin3_surjective)⟩

end DartLean
