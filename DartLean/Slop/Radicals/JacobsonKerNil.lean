module

public import DartLean.Slop.Radicals.FiniteRingData

/-! # Jacobson radical as a nil kernel

`jacobson_eq_ker_of_isNilpotent`: if `f : R →+* K` has nil kernel and `J(K) = 0` then
`J(R) = ker f`. `mem_primeRadical_iff_mem_jacobson_of_isArtinianRing`: in a left Artinian ring
the prime radical equals the Jacobson radical.
-/

@[expose] public section

namespace DartLean

/-- If `f : R →+* K` has a nil kernel and `J(K) = 0`, then `J(R) = ker f`.

(`⊇`: a nil ideal lies in the radical; `⊆`: `f` maps the radical into the radical of `K`.) -/
theorem jacobson_eq_ker_of_isNilpotent {R K : Type*} [Ring R] [Ring K] (f : R →+* K)
    (hf : Function.Surjective f) (hK : Ring.jacobson K = ⊥) (h : ∀ x, f x = 0 → IsNilpotent x) :
    Ring.jacobson R = RingHom.ker f := by
  have : RingHomSurjective f := ⟨hf⟩
  refine le_antisymm (fun z hz => ?_) ?_
  · have h1 := Ring.le_comap_jacobson (f := f) hz
    rw [hK] at h1
    exact RingHom.mem_ker.mpr (Ideal.mem_bot.mp h1)
  · exact DartLean.CenterTopRegular.le_jacobson_of_forall_isNilpotent fun x hx => h x (RingHom.mem_ker.mp hx)

/-- **In a left Artinian ring the prime radical is the Jacobson radical** (`J` is nilpotent). -/
theorem mem_primeRadical_iff_mem_jacobson_of_isArtinianRing {R : Type*} [Ring R]
    [IsArtinianRing R] (x : R) : x ∈ primeRadical R ↔ x ∈ Ring.jacobson R := by
  have hJ : IsNilpotent (Ring.jacobson R) := by
    exact IsArtinianRing.isNilpotent_jacobson (R := R)
  rw [← SetLike.mem_coe, primeRadical_eq_jacobson_of_isNilpotent hJ, SetLike.mem_coe]

end DartLean
