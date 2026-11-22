module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Radicals.JacobsonKerNil

/-! # Jacobson radical of upper triangular matrices over a field

For `UT m K`: `UpperTri.diagHom_surjective`, `UpperTri.jacobson_eq_ker_diagHom`, and
`UpperTri.mem_jacobson_iff` / `UpperTri.mem_primeRadical_iff` (both radicals are the matrices
with zero diagonal).
-/

@[expose] public section

namespace DartLean

namespace UpperTri

variable {K : Type*} [Field K] {m : ℕ}

theorem diagHom_surjective : Function.Surjective (diagHom m K) := by
  intro d
  refine ⟨⟨Matrix.diagonal d, fun i j hji => Matrix.diagonal_apply_ne _ ?_⟩, ?_⟩
  · intro h
    have : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    omega
  · funext i
    exact Matrix.diagonal_apply_eq d i

/-- **The Jacobson radical of the upper triangular matrix ring over a field** is the ideal of
strictly upper triangular matrices. -/
theorem jacobson_eq_ker_diagHom : Ring.jacobson (UT m K) = RingHom.ker (diagHom m K) := by
  refine jacobson_eq_ker_of_isNilpotent (diagHom m K) diagHom_surjective ?_ fun x hx =>
    isNilpotent_iff_diagHom_eq_zero.mpr hx
  rw [show Ring.jacobson (Fin m → K) = Ring.jacobson (∀ _ : Fin m, K) from rfl,
    PiIdeal.jacobson_pi]
  have h0 : Ring.jacobson K = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  ext x
  rw [Ideal.mem_pi, Ideal.mem_bot, funext_iff]
  simp [h0]

theorem mem_jacobson_iff (x : UT m K) : x ∈ Ring.jacobson (UT m K) ↔ ∀ i, x.val i i = 0 := by
  rw [jacobson_eq_ker_diagHom, RingHom.mem_ker, funext_iff]
  rfl

/-- **The prime radical of the upper triangular matrix ring over a field** is the ideal of
strictly upper triangular matrices (the ring is Artinian, so `J` is nilpotent and equals the prime
radical). -/
theorem mem_primeRadical_iff (x : UT m K) : x ∈ primeRadical (UT m K) ↔ ∀ i, x.val i i = 0 := by
  have : IsArtinianRing (UT m K) := isArtinianRing_UT m K
  have hJ : IsNilpotent (Ring.jacobson (UT m K)) := by
    exact IsArtinianRing.isNilpotent_jacobson (UT m K)
  rw [← mem_jacobson_iff, ← SetLike.mem_coe,
    primeRadical_eq_jacobson_of_isNilpotent hJ, SetLike.mem_coe]

end UpperTri

end DartLean
