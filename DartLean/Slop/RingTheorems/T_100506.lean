module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.RingProperties.P_98.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Matrix.SkewMatrixSubsets
public import Mathlib.RingTheory.Length
public import DartLean.Slop.RingTheorems.T_154
public import DartLean.Slop.RingTheorems.T_155

@[expose] public section

universe u

namespace DartLean

/-! # `T_100506` — a ring with nonzero finitely generated socle (on one side) has IBN

**No citation.**  We found no source stating this; the argument is the composition-length proof
of Lam, *Lectures on Modules and Rings* (GTM 189), Example (1.6)(f), p 5 ("a nonzero right
Artinian ring has IBN"), with the socle in place of `R`.  The socle is functorial, so an
isomorphism `Rⁿ ≅ Rᵐ` of left modules restricts to `Soc(Rⁿ) ≅ Soc(Rᵐ)`.  Since
`Soc(Rⁿ) = Soc(R)ⁿ` (`MatrixRows.socle_pi`) and `Soc(R)` is semisimple, finitely generated and
nonzero, it has finite composition length `ℓ ≥ 1`, so `nℓ = mℓ` and `n = m`.

**Strengthening.** One might propose "simple socle (left) ⟹ IBN".  The row proved here is
"finitely generated socle ∧ nonzero socle (left) ⟹ IBN", auto-mirrored.  Simple socle implies
both hypotheses (`LOG_000154`/`LOG_000155`, `DartLean.T_155`, `DartLean.T_154`),
so that statement is a special case (`P_44_of_P_98_left`).  Neither hypothesis can be dropped:
the full linear ring `R_15` has nonzero (non-f.g.) socle and no IBN, and the zero socle is
finitely generated in, e.g., the Leavitt algebra `L(1, 2)`, which lacks IBN. -/

variable {R : Type u} [Ring R]

/-- `Soc(Rᵏ)` has length `k · ℓ(Soc R)`. -/
theorem length_socle_fin_pi (k : ℕ) :
    Module.length R (TauCeti.socle R (Fin k → R)) = k * Module.length R (Ring.socle R) := by
  rw [MatrixRows.socle_pi]
  let e : (Submodule.pi Set.univ (fun _ : Fin k => Ring.socle R)) ≃ₗ[R]
      (Fin k → Ring.socle R) :=
    { toFun := fun v i => ⟨v.val i, v.property i (Set.mem_univ _)⟩
      invFun := fun w => ⟨fun i => (w i).val, fun i _ => (w i).property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.length_eq, Module.length_pi]
  simp

/-- A linear equivalence carries the socle onto the socle. -/
theorem map_socle_eq {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M ≃ₗ[R] N) : (TauCeti.socle R M).map (f : M →ₗ[R] N) = TauCeti.socle R N := by
  refine le_antisymm (map_socle_le _) fun x hx => ?_
  exact Submodule.mem_map.mpr ⟨f.symm x,
    map_socle_le (f.symm : N →ₗ[R] M) (Submodule.mem_map_of_mem hx), by simp⟩

/-- **T_100506**, left version: nonzero finitely generated left socle ⟹ IBN. -/
theorem P_44_of_P_99_left_of_P_100_left (h99 : P_99.left R) (h100 : P_100.left R) : P_44 R := by
  have : Module.Finite R (Ring.socle R) := Module.Finite.iff_fg.mpr h99
  have : Nontrivial (Ring.socle R) := Submodule.nontrivial_iff_ne_bot.mpr h100
  have htop : Module.length R (Ring.socle R) ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length R (Ring.socle R) := Module.length_pos
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp htop
  refine ⟨fun {n m} f => ?_⟩
  have h := (f.submoduleMap (TauCeti.socle R (Fin n → R))).length_eq
  rw [map_socle_eq f, length_socle_fin_pi, length_socle_fin_pi, ← hl] at h
  have hl0 : 0 < l := by rw [← hl] at hpos; exact_mod_cast hpos
  have h' : n * l = m * l := by exact_mod_cast h
  exact Nat.eq_of_mul_eq_mul_right hl0 h'

/-- The simple-socle form of T_100506: simple left socle ⟹ IBN. -/
theorem P_44_of_P_98_left (h : P_98.left R) : P_44 R :=
  P_44_of_P_99_left_of_P_100_left (DartLean.T_155 h) (DartLean.T_154 h)

/-- **T_100506** (DaRT side codes `2, 2 ⟹ 0`, auto-mirrored): a ring whose socle on one side is
nonzero and finitely generated has IBN. -/
@[dart_ring_theorem]
theorem T_100506 : P_99.left R ∧ P_100.left R → P_44 R :=
  fun ⟨h1, h2⟩ => P_44_of_P_99_left_of_P_100_left h1 h2

end DartLean
