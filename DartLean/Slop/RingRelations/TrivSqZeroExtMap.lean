module

public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# A ring hom between trivial square-zero extensions along a base change

Mathlib's `TrivSqZeroExt.map` only changes the module, keeping the base ring fixed. Several
`RINGRELATION_<n>` proofs about triangular rings (`RR_206`) need to change the base ring too,
along a ring hom `ρ : R →+* R'` and a `ρ`-semilinear additive map on the bimodules.
-/

@[expose] public section

namespace DartLean

variable {R M R' M' : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [Ring R'] [AddCommGroup M'] [Module R' M'] [Module R'ᵐᵒᵖ M']

/-- Extend a ring hom `ρ : R →+* R'` and an additive map `β : M →+ M'` intertwining the left and
right module actions along `ρ` to a ring hom between trivial square-zero extensions.

Built from `TrivSqZeroExt.inl`/`.inr` rather than a raw pair literal: the latter elaborates at
the underlying `R' × M'` type, which later blocks `simp`/`rw` from seeing the result as a
`TrivSqZeroExt` term (the two are only reducibly, not syntactically, the same type). -/
def TrivSqZeroExtMapOfRingHom (ρ : R →+* R') (β : M →+ M')
    (hl : ∀ (r : R) (m : M), β (r • m) = ρ r • β m)
    (hr : ∀ (r : R) (m : M), β ((MulOpposite.op r : Rᵐᵒᵖ) • m)
      = (MulOpposite.op (ρ r) : R'ᵐᵒᵖ) • β m) :
    TrivSqZeroExt R M →+* TrivSqZeroExt R' M' where
  toFun x := TrivSqZeroExt.inl (ρ x.fst) + TrivSqZeroExt.inr (β x.snd)
  map_one' := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_one]) (by simp [TrivSqZeroExt.snd_one])
  map_zero' := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_zero])
    (by simp [TrivSqZeroExt.snd_zero])
  map_add' x y := TrivSqZeroExt.ext
    (by simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, map_add])
    (by simp [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, map_add])
  map_mul' x y := TrivSqZeroExt.ext
    (by simp [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_mul, map_mul])
    (by
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, zero_add, add_zero,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]
      rw [map_add, hl, hr])

@[simp] theorem TrivSqZeroExtMapOfRingHom_fst (ρ : R →+* R') (β : M →+ M') (hl hr)
    (x : TrivSqZeroExt R M) : (TrivSqZeroExtMapOfRingHom ρ β hl hr x).fst = ρ x.fst := by
  simp [TrivSqZeroExtMapOfRingHom, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.fst_inr]

@[simp] theorem TrivSqZeroExtMapOfRingHom_snd (ρ : R →+* R') (β : M →+ M') (hl hr)
    (x : TrivSqZeroExt R M) : (TrivSqZeroExtMapOfRingHom ρ β hl hr x).snd = β x.snd := by
  simp [TrivSqZeroExtMapOfRingHom, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.snd_inr]

theorem TrivSqZeroExtMapOfRingHom_surjective (ρ : R →+* R') (β : M →+ M') (hl hr)
    (hρ : Function.Surjective ρ) (hβ : Function.Surjective β) :
    Function.Surjective (TrivSqZeroExtMapOfRingHom (M' := M') ρ β hl hr) := by
  intro y
  obtain ⟨r, hr'⟩ := hρ y.fst
  obtain ⟨m, hm'⟩ := hβ y.snd
  refine ⟨TrivSqZeroExt.inl r + TrivSqZeroExt.inr m, TrivSqZeroExt.ext ?_ ?_⟩
  · rw [TrivSqZeroExtMapOfRingHom_fst, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, hr']
  · rw [TrivSqZeroExtMapOfRingHom_snd, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, hm']

end DartLean
