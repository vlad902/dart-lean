module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Products.PiUpperTriangular

/-!
# Generic matrix-ring relation patterns

Several `RINGRELATION_<n>` rows are instances of the same four facts about a literal matrix ring
`Mₙ(B) = Matrix (Fin n) (Fin n) B`:

* `Mₙ(B)` **is** a matrix ring of `B` (trivially, `MatrixRingOf`).
* `B` is a **corner ring** of `Mₙ(B)` at the matrix unit `E₀₀` (`CornerOf`, `FullCornerOf`).
* `B` is (isomorphic to) a **subring** of `Mₙ(B)` via the scalar/diagonal embedding
  (`SubringOf`).
* `Mₙ(B)` is **Morita equivalent** to `B` (`MoritaEqTo`), from Mathlib's
  `IsMoritaEquivalent.matrix`.

This file proves each once; `RR_<n>.lean` files instantiate them. -/

@[expose] public section

namespace DartLean

namespace MatrixPatterns

variable {B : Type*} [Ring B]

/-- `Mₙ(B)` is (trivially) a matrix ring of `B`. -/
theorem matrixRingOf {n : ℕ} (hn : 0 < n) : MatrixRingOf (Matrix (Fin n) (Fin n) B) B :=
  ⟨n, hn, ⟨RingEquiv.refl _⟩⟩

/-- `B` is a corner ring of `Mₙ(B)`, at the matrix unit `E₀₀`. -/
theorem cornerOf {n : ℕ} (hn : 0 < n) : CornerOf B (Matrix (Fin n) (Fin n) B) :=
  ⟨_, Corner.matrixUnit_idem (⟨0, hn⟩ : Fin n),
    ⟨(Corner.matrixCornerEquiv (⟨0, hn⟩ : Fin n)).symm⟩⟩

/-- `B` is a **full** corner ring of `Mₙ(B)`, at the matrix unit `E₀₀`. -/
theorem fullCornerOf {n : ℕ} (hn : 0 < n) : FullCornerOf B (Matrix (Fin n) (Fin n) B) :=
  ⟨_, Corner.matrixUnit_idem (⟨0, hn⟩ : Fin n), Corner.matrixUnit_full (⟨0, hn⟩ : Fin n),
    ⟨(Corner.matrixCornerEquiv (⟨0, hn⟩ : Fin n)).symm⟩⟩

/-- `B` is (isomorphic to) a subring of `Mₙ(B)`, via the scalar/diagonal embedding. -/
theorem subringOf {n : ℕ} (hn : 0 < n) : SubringOf B (Matrix (Fin n) (Fin n) B) :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ⟨Matrix.scalar (Fin n), fun _ _ h => Matrix.scalar_inj.mp h⟩

/-- `Mₙ(B)` is Morita equivalent to `B`. -/
theorem moritaEqTo {n : ℕ} (hn : 0 < n) : MoritaEqTo (Matrix (Fin n) (Fin n) B) B :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (IsMoritaEquivalent.matrix (R₀ := ℤ) (R := B) (ι := Fin n)).symm

/-- `B` is (isomorphic to) a subring of `B[X]`, via the constant embedding. -/
theorem subringOfPolynomial : SubringOf B (Polynomial B) :=
  ⟨Polynomial.C, Polynomial.C_injective⟩

/-- The upper triangular matrices `Tₙ(K)` are (isomorphic to) a subring of `Mₙ(K)`, via the
inclusion `UpperTri.UT n K ≤ Matrix (Fin n) (Fin n) K`. -/
theorem subringOfUT {K : Type*} [CommRing K] (n : ℕ) :
    SubringOf (UpperTri.UT n K) (Matrix (Fin n) (Fin n) K) :=
  ⟨(UpperTri.UT n K).subtype, Subtype.coe_injective⟩

end MatrixPatterns

end DartLean
