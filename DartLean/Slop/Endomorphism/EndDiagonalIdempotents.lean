module

public import DartLean.Slop.Endomorphism.EndFinsupp
public import DartLean.Slop.RingProperties.P_39.Def

@[expose] public section

namespace DartLean

/-! # Diagonal matrix units in `ω × ω` matrix rings

`DartLean/Slop/Matrix/MatrixUnitRefutations.lean` packages the refutations that come from the *strictly
upper triangular* matrix units `E_{ij}` (`i < j`).  Several of the DART matrix rings
(`RING_000173 = ℚ + FM_ω(ℚ)`, `RING_000174 = RCFM_ω(ℚ)`, …) also contain all the **diagonal**
matrix units `E_{ii} = rankOne i (single i 1)`, and those give the standard infinite family of
pairwise orthogonal nonzero idempotents, refuting `PROP_000039` (orthogonally finite).

Everything is phrased through an injective ring hom `φ : S →+* Module.End K (ι →₀ K)`, as in
`EndFinsupp`, so it applies to a ring *defined* as a subalgebra's coercion to a type. -/

namespace EndFinsupp

section Diag

variable {K ι : Type*} [DivisionRing K]

/-- The diagonal matrix unit `E_{ii}`. -/
noncomputable def diagUnit (i : ι) : Module.End K (ι →₀ K) := rankOne i (Finsupp.single i (1 : K))

theorem diagUnit_isIdempotentElem (i : ι) : IsIdempotentElem (diagUnit (K := K) i) := by
  change diagUnit (K := K) i * diagUnit i = diagUnit i
  rw [diagUnit, rankOne_mul, Finsupp.single_eq_same, one_smul]

theorem diagUnit_mul_of_ne {i j : ι} (h : i ≠ j) :
    diagUnit (K := K) i * diagUnit j = 0 := by
  rw [diagUnit, diagUnit, rankOne_mul, Finsupp.single_eq_of_ne' h.symm, zero_smul,
    rankOne_eq_zero_iff]

theorem diagUnit_ne_zero (i : ι) : diagUnit (K := K) i ≠ 0 := fun h =>
  Finsupp.single_ne_zero.mpr one_ne_zero (rankOne_eq_zero_iff.mp h)

variable {S : Type*} [Ring S] (φ : S →+* Module.End K (ι →₀ K))

/-- **An infinite family of diagonal matrix units refutes orthogonal finiteness.** -/
theorem not_P_39_of_diagUnit [Infinite ι] (hinj : Function.Injective φ)
    (hmem : ∀ i : ι, diagUnit (K := K) i ∈ Set.range φ) : ¬ P_39 S := by
  intro hP
  set f : ℕ ↪ ι := Infinite.natEmbedding ι with hf
  choose e he using fun n : ℕ => hmem (f n)
  refine hP ⟨e, ⟨fun n => ?_, fun m n hmn => ?_⟩, fun n hn => ?_⟩
  · exact hinj (by rw [map_mul, he, (diagUnit_isIdempotentElem (K := K) (f n)).eq])
  · exact hinj (by
      rw [map_mul, he, he, map_zero,
        diagUnit_mul_of_ne (fun hc => hmn (f.injective hc))])
  · exact diagUnit_ne_zero (K := K) (f n) (by rw [← he n, hn, map_zero])

end Diag

end EndFinsupp

end DartLean
