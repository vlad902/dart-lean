module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_89.Def
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

open Polynomial

/-- `ℚ[x,y] → ℚ[t]`, `x ↦ t²`, `y ↦ t³`. -/
noncomputable def toR_89Ambient : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval ![(X : Polynomial ℚ) ^ 2, (X : Polynomial ℚ) ^ 3]

theorem range_toR_89Ambient : toR_89Ambient.range = R_89 := by
  have hrange : Set.range (![(X : Polynomial ℚ) ^ 2, X ^ 3]) = {X ^ 2, X ^ 3} := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  unfold toR_89Ambient
  rw [← Algebra.adjoin_range_eq_range_aeval, hrange, ← R_89_eq_adjoin]

theorem toR_89Ambient_mem (p : MvPolynomial (Fin 2) ℚ) : toR_89Ambient p ∈ R_89 := by
  rw [← range_toR_89Ambient]
  exact AlgHom.mem_range_self toR_89Ambient p

/-- `ℚ[x,y] → ℚ[t²,t³]`, corestricted to the subalgebra `R_89`. -/
noncomputable def toR_89 : R_207 →+* R_89 :=
  RingHom.codRestrict toR_89Ambient.toRingHom R_89 toR_89Ambient_mem

theorem toR_89_surjective : Function.Surjective toR_89 := by
  intro y
  have hy : (y : Polynomial ℚ) ∈ toR_89Ambient.range := by rw [range_toR_89Ambient]; exact y.property
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, Subtype.ext hp⟩

/-- `RINGRELATION_000210`: `RING_000089` (`ℚ[x,y]/(x²-y³)`, modelled as `ℚ[t²,t³] ⊆ ℚ[t]`)
`IMAGE_OF` `RING_000207` (`ℚ[x,y]`). `x ↦ t²`, `y ↦ t³`. -/
@[dart_ring_rel]
theorem RR_210 : ImageOf R_89 R_207 :=
  ⟨toR_89, toR_89_surjective⟩

end DartLean
