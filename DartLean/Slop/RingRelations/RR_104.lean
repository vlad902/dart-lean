module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_139.Def

@[expose] public section

namespace DartLean

namespace RR_104

/-- `ℤ[X] → ℤ/8 ⋉ ℤ/8`, sending `X ↦ ε`. Stated at the underlying `TrivSqZeroExt` type (rather
than the opaque `R_139`) so that Mathlib's `TrivSqZeroExt` simp set applies directly. -/
noncomputable def f' : Polynomial ℤ →+* TrivSqZeroExt (ZMod 8) (ZMod 8) :=
  Polynomial.eval₂RingHom (Int.castRingHom (TrivSqZeroExt (ZMod 8) (ZMod 8))) (TrivSqZeroExt.inr 1)

/-- Every integer casts through `ZMod 8`, since `ℤ → R` is the unique ring hom out of `ℤ`. -/
theorem castRingHom_eq (n : ℤ) :
    (Int.castRingHom (TrivSqZeroExt (ZMod 8) (ZMod 8))) n = TrivSqZeroExt.inl (n : ZMod 8) :=
  RingHom.congr_fun
    (RingHom.ext_int (Int.castRingHom (TrivSqZeroExt (ZMod 8) (ZMod 8)))
      ((TrivSqZeroExt.inlHom (ZMod 8) (ZMod 8)).comp (Int.castRingHom (ZMod 8)))) n

theorem f'_surjective : Function.Surjective f' := by
  intro x
  obtain ⟨ta, hta⟩ := ZMod.intCast_surjective (n := 8) x.fst
  obtain ⟨tb, htb⟩ := ZMod.intCast_surjective (n := 8) x.snd
  refine ⟨Polynomial.C ta + Polynomial.C tb * Polynomial.X, ?_⟩
  change Polynomial.eval₂ (Int.castRingHom (TrivSqZeroExt (ZMod 8) (ZMod 8))) (TrivSqZeroExt.inr 1)
    (Polynomial.C ta + Polynomial.C tb * Polynomial.X) = x
  rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, castRingHom_eq, castRingHom_eq, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
    mul_one, hta, htb]
  apply TrivSqZeroExt.ext <;> simp

/-- `ℤ[X] → ℤ[X]/(X², 8)`, sending `X ↦ ε_139`. -/
noncomputable def f : Polynomial ℤ →+* R_139 :=
  show Polynomial ℤ →+* TrivSqZeroExt (ZMod 8) (ZMod 8) from f'

theorem f_surjective : Function.Surjective f := f'_surjective

end RR_104

/-- `RINGRELATION_000104`: `RING_000139` (`ℤ[X]/(X², 8)`) `IMAGE_OF` `RING_000006` (`ℤ[x]`).
The map sends `X ↦ ε_139`; every element `(a, b)` of `R_139` is hit by `C tₐ + C t_b · X` for
integer lifts `tₐ, t_b` of `a, b`. -/
@[dart_ring_rel]
theorem RR_104 : ImageOf R_139 R_6 :=
  ⟨RR_104.f, RR_104.f_surjective⟩

end DartLean
