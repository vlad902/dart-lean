module

public import Mathlib.RingTheory.KrullDimension.Zero
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

namespace DartLean

/-! # Two cheap sufficient conditions for `ringKrullDim R = 0`

DART's `DIM_000001` is *"the supremum of lengths of chains of prime ideals"*, i.e.
`ringKrullDim`.  The value `0` says every prime ideal is maximal, and the two conditions below
are how the commutative `DIM_000001 = 0` rings of the DART table arrive at it:

* `ringKrullDim_eq_zero_of_isUnit_or_isNilpotent` — every element is a unit or nilpotent
  (`RING_000051`, `RING_000071`: local rings with nil maximal ideal);
* `ringKrullDim_eq_zero_of_isVonNeumannRegular` — von Neumann regular (`RING_000182`).

Both go through `isMaximal_of_forall_notMem`, which packages the one step
`Ideal.isMaximal_iff` actually needs.
-/

variable {R : Type*} [CommRing R]

/-- A proper ideal `I` such that every `x ∉ I` generates the unit ideal together with `I` is
maximal. -/
theorem isMaximal_of_forall_notMem {I : Ideal R} (hne : I ≠ ⊤)
    (h : ∀ (J : Ideal R), I ≤ J → ∀ x ∉ I, x ∈ J → (1 : R) ∈ J) : I.IsMaximal :=
  Ideal.isMaximal_iff.mpr ⟨fun hc => hne (Ideal.eq_top_of_isUnit_mem _ hc isUnit_one),
    fun J x hIJ hx hxJ => h J hIJ x hx hxJ⟩

/-- **A commutative ring in which every element is a unit or nilpotent has Krull dimension `0`.**
A prime ideal contains every nilpotent, so an element outside it is a unit. -/
theorem ringKrullDim_eq_zero_of_isUnit_or_isNilpotent [Nontrivial R]
    (h : ∀ x : R, IsUnit x ∨ IsNilpotent x) : ringKrullDim R = 0 := by
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero, Ring.krullDimLE_zero_iff]
  intro I hI
  refine isMaximal_of_forall_notMem hI.ne_top fun J _ x hx hxJ => ?_
  rcases h x with hu | ⟨n, hn⟩
  · exact Ideal.eq_top_iff_one _ |>.mp (Ideal.eq_top_of_isUnit_mem _ hxJ hu)
  · exact absurd (hI.mem_of_pow_mem n (by rw [hn]; exact I.zero_mem)) hx

/-- **A commutative von Neumann regular ring has Krull dimension `0`.**  If `x = x²y` and
`x ∉ I` for a prime `I`, then `x · (1 − xy) = 0 ∈ I` forces `1 − xy ∈ I`, so any ideal
containing `I` and `x` contains `1`. -/
theorem ringKrullDim_eq_zero_of_isVonNeumannRegular [Nontrivial R] (hreg : IsVonNeumannRegular R) :
    ringKrullDim R = 0 := by
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero, Ring.krullDimLE_zero_iff]
  intro I hI
  refine isMaximal_of_forall_notMem hI.ne_top fun J hIJ x hx hxJ => ?_
  obtain ⟨y, hy⟩ := hreg x
  have hzero : x * (1 - y * x) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← hy, sub_self]
  have hmem : x * (1 - y * x) ∈ I := by rw [hzero]; exact I.zero_mem
  have hsub : (1 : R) - y * x ∈ I := (hI.mem_or_mem hmem).resolve_left hx
  have := J.add_mem (hIJ hsub) (J.mul_mem_left y hxJ)
  simpa using this

end DartLean
