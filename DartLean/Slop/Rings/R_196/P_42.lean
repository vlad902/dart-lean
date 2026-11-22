module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.RingProperties.P_42.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

open FreeField R196 R_196 TrivSqZeroExt

/-- `PROP_000042` for `RING_000196`: stably finite.  Reducing mod the square-zero ideal `0 ⋉ M`
embeds `R_196 / (0 ⋉ M) ≅ A8` into the division ring `D` (`φ_injective`); `B * A - 1` then has
entries in `0 ⋉ M`, so it squares to `0`, and the idempotent `B * A` is a unit, hence `1`. -/
@[dart_ring_property]
theorem P_42_R_196 (prm : R_196.Param.{u}) : P_42 (R_196 prm) := by
  change IsStablyFiniteRing (T prm)
  refine ⟨fun n => ⟨fun {A B} hAB => ?_⟩⟩
  let ψ : T prm →+* prm.D := (φ prm).comp
    { toFun := fun x => x.fst, map_one' := fst_one, map_mul' := fun x y => fst_mul x y,
      map_zero' := fst_zero, map_add' := fun x y => fst_add x y }
  have hψ : ∀ x : T prm, ψ x = φ prm x.fst := fun x => rfl
  let Ψ := ψ.mapMatrix (m := Fin n)
  have h1 : Ψ A * Ψ B = 1 := by rw [← map_mul, hAB, map_one]
  have h2 : Ψ (B * A - 1) = 0 := by
    rw [map_sub, map_mul, map_one, mul_eq_one_comm.mp h1, sub_self]
  have hN : ∀ i j, ((B * A - 1 : Matrix (Fin n) (Fin n) (T prm)) i j).fst = 0 := by
    intro i j
    have h3 := congrFun (congrFun h2 i) j
    simp only [Ψ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, hψ] at h3
    exact φ_injective (by rw [h3, map_zero])
  set N : Matrix (Fin n) (Fin n) (T prm) := B * A - 1 with hNdef
  have hNN : N * N = 0 := by
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_fst (hN i j) (hN j k)
  have hE : B * A = 1 + N := by rw [hNdef]; abel
  have hidem : (B * A) * (B * A) = B * A := by
    rw [mul_assoc, ← mul_assoc A, hAB, one_mul]
  have hinv : (B * A) * (1 - N) = 1 := by
    rw [hE]
    calc (1 + N) * (1 - N) = 1 - N * N := by simp only [add_mul, mul_sub, one_mul, mul_one]; abel
      _ = 1 := by rw [hNN, sub_zero]
  calc B * A = (B * A) * ((B * A) * (1 - N)) := by rw [hinv, mul_one]
    _ = ((B * A) * (B * A)) * (1 - N) := (mul_assoc _ _ _).symm
    _ = 1 := by rw [hidem, hinv]

end DartLean
