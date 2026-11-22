module

public import DartLean.Slop.Triangular.TriangularRing
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import DartLean.Slop.Idealization.SkewSquareZero

/-! # Jacobson radical of the skew square-zero ring

`mem_jacobson_iff_of_ringEquiv` shows the Jacobson radical is invariant under ring isomorphism.
`SkewSquareZero.mem_jacobson_iff_fst_eq_zero` computes it for any ring isomorphic to `(Dual k)ᵐᵒᵖ`
(`k[x; σ]/(x²)`): `x` lies in `J` iff the first coordinate of its image is `0`.
-/

@[expose] public section

namespace DartLean

/-- The Jacobson radical is invariant under ring isomorphisms. -/
theorem mem_jacobson_iff_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) (x : A) :
    x ∈ Ring.jacobson A ↔ e x ∈ Ring.jacobson B := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  constructor
  · intro h
    exact Ring.le_comap_jacobson (f := e.toRingHom) h
  · intro h
    have := Ring.le_comap_jacobson (f := e.symm.toRingHom) h
    simpa using this

namespace SkewSquareZero

/-- **The Jacobson radical of `k[x; σ]/(x²)`** (through the pair model) over a field `k`: the pairs
`(0, b)`, i.e. exactly the nilpotents. -/
theorem mem_jacobson_iff_fst_eq_zero {k : Type*} [Field k]
    [MulSemiringAction (Multiplicative ℕ) k] {A : Type*} [Ring A] (e : A ≃+* (Dual k)ᵐᵒᵖ)
    (x : A) : x ∈ Ring.jacobson A ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  have h2 := TauCeti.Ring.op_mem_jacobson_mulOpposite_iff (R := Dual k) (x := (e x).unop)
  rw [MulOpposite.op_unop] at h2
  have h0 : Ring.jacobson k = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  rw [mem_jacobson_iff_of_ringEquiv e x, h2, TrivSqZeroExt.mem_jacobson_iff, h0, Ideal.mem_bot]

end SkewSquareZero

end DartLean
