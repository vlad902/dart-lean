module

public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace DartLean

/-! # A Bézout domain has a distributive ideal lattice

This is the "Prüfer ⟹ arithmetical" implication in the easiest case, and the proof needs nothing
beyond the definition: given `x ∈ I ⊓ (J ⊔ K)`, write `x = y + z` with `y ∈ J`, `z ∈ K`, and let
`(g) = (y, z)`.  Then `y = a·g`, `z = b·g` and `g = s·y + t·z`, so `g = g(sa + tb)` and — in a
**domain**, once `g ≠ 0` — `sa + tb = 1`.  The two pieces

`x₁ = (s·a)·x = (s·a + s·b)·y ∈ I ⊓ J`,   `x₂ = (t·b)·x = (t·a + t·b)·z ∈ I ⊓ K`

then add up to `x`.  (For `g = 0` both `y` and `z` vanish.) -/

variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]

/-- **A Bézout domain is arithmetical**: its ideal lattice is distributive. -/
theorem inf_sup_le_of_isBezout (I J K : Ideal R) :
    I ⊓ (J ⊔ K) ≤ (I ⊓ J) ⊔ (I ⊓ K) := by
  classical
  rintro x ⟨hxI, hxJK⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxJK
  obtain ⟨g, hg⟩ :=
    (IsBezout.isPrincipal_of_FG (Ideal.span ({y, z} : Set R)) ⟨{y, z}, by simp⟩).principal
  have hyz : Ideal.span ({y, z} : Set R) = Ideal.span ({g} : Set R) := hg
  have hyg : y ∈ Ideal.span ({g} : Set R) := hyz ▸ Ideal.subset_span (by simp)
  have hzg : z ∈ Ideal.span ({g} : Set R) := hyz ▸ Ideal.subset_span (by simp)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hyg
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzg
  have hgmem : g ∈ Ideal.span ({y, z} : Set R) := hyz ▸ Ideal.mem_span_singleton_self g
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hgmem
  by_cases hg0 : g = 0
  · have hy0 : y = 0 := by rw [← ha, hg0, mul_zero]
    have hz0 : z = 0 := by rw [← hb, hg0, mul_zero]
    rw [hy0, hz0, add_zero]
    exact Submodule.zero_mem _
  · have hone : s * a + t * b = 1 := by
      refine mul_left_cancel₀ hg0 ?_
      rw [mul_one]
      calc g * (s * a + t * b) = s * y + t * z := by rw [← ha, ← hb]; ring
        _ = g := hst
    have h1 : (s * a) * (y + z) ∈ I ⊓ Ideal.span ({y} : Set R) := by
      refine ⟨Ideal.mul_mem_left _ _ hxI, ?_⟩
      refine Ideal.mem_span_singleton'.mpr ⟨s * a + s * b, ?_⟩
      calc (s * a + s * b) * y = (s * a) * y + (s * b) * (a * g) := by rw [ha]; ring
        _ = (s * a) * y + (s * a) * (b * g) := by ring
        _ = (s * a) * (y + z) := by rw [hb]; ring
    have h2 : (t * b) * (y + z) ∈ I ⊓ Ideal.span ({z} : Set R) := by
      refine ⟨Ideal.mul_mem_left _ _ hxI, ?_⟩
      refine Ideal.mem_span_singleton'.mpr ⟨t * a + t * b, ?_⟩
      calc (t * a + t * b) * z = (t * a) * (b * g) + (t * b) * z := by rw [hb]; ring
        _ = (t * b) * (a * g) + (t * b) * z := by ring
        _ = (t * b) * (y + z) := by rw [ha]; ring
    have hsum : (s * a) * (y + z) + (t * b) * (y + z) = y + z := by
      rw [← add_mul, hone, one_mul]
    rw [← hsum]
    refine Submodule.add_mem _ ?_ ?_
    · exact Ideal.mem_sup_left ⟨h1.1, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy)) h1.2⟩
    · exact Ideal.mem_sup_right ⟨h2.1, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)) h2.2⟩

/-- The distributive law for the ideal lattice of a Bézout domain. -/
theorem inf_sup_eq_of_isBezout (I J K : Ideal R) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  le_antisymm (inf_sup_le_of_isBezout I J K)
    (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))

end DartLean
