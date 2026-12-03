module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Radicals.JacobsonKerNil
public import DartLean.Slop.Radicals.IdempotentConjugacy

/-! # Jacobson radical of upper triangular matrices over a field

For `UT m K`: `UpperTri.diagHom_surjective`, `UpperTri.jacobson_eq_ker_diagHom`, and
`UpperTri.mem_jacobson_iff` / `UpperTri.mem_primeRadical_iff` (both radicals are the matrices
with zero diagonal); `UpperTri.isIdempotentElem_iff_exists_unit_conj_diagUT` (every idempotent is
unit-conjugate to a diagonal `0`/`1` matrix `diagUT d`).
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

/-- The diagonal matrix `diagonal d`, as an element of `UT m K`. -/
def diagUT (d : Fin m → K) : UT m K :=
  ⟨Matrix.diagonal d, fun i j hji => Matrix.diagonal_apply_ne _ fun h => by
    have : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    omega⟩

theorem diagUT_val_apply_self (d : Fin m → K) (i : Fin m) : (diagUT d).val i i = d i :=
  Matrix.diagonal_apply_eq d i

theorem isIdempotentElem_diagUT {d : Fin m → K} (hd : ∀ i, d i = 0 ∨ d i = 1) :
    IsIdempotentElem (diagUT d) := by
  refine Subtype.ext ?_
  change Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rcases hd i with h | h <;> simp [h]

/-- **Idempotents of `T_m(K)`**: exactly the conjugates `u * diagUT d * u⁻¹` by units `u` of the
diagonal `0`/`1` matrices.  The diagonal `d` of an idempotent `x` is `0`/`1`-valued and
`x - diagUT d` is strictly upper triangular, hence in `J`, so `x` and `diagUT d` are conjugate
(`exists_unit_conj_of_sub_mem_jacobson`). -/
theorem isIdempotentElem_iff_exists_unit_conj_diagUT (x : UT m K) :
    IsIdempotentElem x ↔ ∃ (u : (UT m K)ˣ) (d : Fin m → K), (∀ i, d i = 0 ∨ d i = 1) ∧
      x = ↑u * diagUT d * ↑u⁻¹ := by
  constructor
  · intro hx
    have hd : ∀ i, x.val i i = 0 ∨ x.val i i = 1 := fun i =>
      IsIdempotentElem.iff_eq_zero_or_one.mp (congrFun (hx.map (diagHom m K)).eq i)
    have hJ : x - diagUT (fun i => x.val i i) ∈ Ring.jacobson (UT m K) := by
      rw [mem_jacobson_iff]
      intro i
      change x.val i i - (diagUT (fun i => x.val i i)).val i i = 0
      rw [diagUT_val_apply_self, sub_self]
    obtain ⟨u, hu⟩ := exists_unit_conj_of_sub_mem_jacobson hx (isIdempotentElem_diagUT hd) hJ
    exact ⟨u, _, hd, hu⟩
  · rintro ⟨u, d, hd, rfl⟩
    change _ * _ = _
    calc (↑u * diagUT d * ↑u⁻¹) * (↑u * diagUT d * ↑u⁻¹)
        = ↑u * (diagUT d * diagUT d) * ↑u⁻¹ := by simp only [mul_assoc, Units.inv_mul_cancel_left]
      _ = _ := by rw [(isIdempotentElem_diagUT hd).eq]

end UpperTri

end DartLean
