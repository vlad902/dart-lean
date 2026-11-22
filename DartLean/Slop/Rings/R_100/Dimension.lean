module

public import DartLean.Slop.Rings.R_100.Regular
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import MathlibPRs.PR29699.RingTheory.RegularLocalRing.GlobalDimension

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_100

variable (prm : R_100.Param)

/-- `R_100 prm` has chains of primes of every finite length: `|I_n| ≥ n`, and choosing distinct
`j_0, …, j_{n-1} ∈ I_n`, the primes `(x_{j_m} ∣ m < k) ⊆ P_n`, `k = 0, …, n`, survive in
`R_100 prm` and form a strictly increasing chain. -/
theorem exists_ltSeries (n : ℕ) :
    ∃ p : LTSeries (PrimeSpectrum (R_100 prm)), p.length = n := by
  classical
  obtain ⟨emb⟩ : Nonempty (Fin n ↪ prm.I n) := by
    rw [← Cardinal.le_def]
    simpa using natCast_le_card prm n
  let s : Fin (n + 1) → Set ℕ := fun k => {j | ∃ m : Fin n, (m : ℕ) < k ∧ (emb m : ℕ) = j}
  have hs : ∀ k, s k ⊆ prm.I n := by
    rintro k _ ⟨m, -, rfl⟩; exact (emb m).property
  let J : Fin (n + 1) → Ideal R_100Poly := fun k => Ideal.span (X '' s k)
  have hJp : ∀ k, (J k).IsPrime := fun k => isPrime_span_X_image _
  have hJle : ∀ k, J k ≤ R_100P prm n := fun k => Ideal.span_mono (Set.image_mono (hs k))
  have hdisj : ∀ k, Disjoint (S_100 prm : Set R_100Poly) (J k) := fun k =>
    (disjoint_S_P prm n).mono_right (hJle k)
  let f : Fin (n + 1) → PrimeSpectrum (R_100 prm) := fun k =>
    ⟨(J k).map (algebraMap R_100Poly (R_100 prm)),
      IsLocalization.isPrime_of_isPrime_disjoint (S_100 prm) _ _ (hJp k) (hdisj k)⟩
  have hcomap : ∀ k, ((f k).asIdeal).comap (algebraMap R_100Poly (R_100 prm)) = J k := fun k =>
    IsLocalization.under_map_of_isPrime_disjoint (S_100 prm) _ (hJp k) (hdisj k)
  have hmono : StrictMono f := by
    intro k l hkl
    have hkl' : (k : ℕ) < l := hkl
    refine lt_of_le_not_ge ?_ ?_
    · change (f k).asIdeal ≤ (f l).asIdeal
      refine Ideal.map_mono (Ideal.span_mono (Set.image_mono ?_))
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨m, hm.trans hkl', rfl⟩
    · intro hle
      have hle' : (f l).asIdeal ≤ (f k).asIdeal := hle
      have h1 : J l ≤ J k := by
        rw [← hcomap l, ← hcomap k]; exact Ideal.comap_mono hle'
      have hk : (k : ℕ) < n := by have := l.isLt; omega
      let m : Fin n := ⟨k, hk⟩
      have hmem : (X (emb m : ℕ) : R_100Poly) ∈ J l :=
        Ideal.subset_span ⟨_, ⟨m, hkl', rfl⟩, rfl⟩
      obtain ⟨m', hm', he⟩ := mem_of_X_mem_span_X_image (h1 hmem)
      have hmm : m' = m := emb.injective (Subtype.ext he)
      subst hmm
      exact absurd hm' (lt_irrefl _)
  exact ⟨LTSeries.mk n f hmono, rfl⟩

end R_100

/-- **DART's recorded cardinality `ℵ₀` for `RING_000100`.**  `R_100 prm` is a quotient of the
countable `ℚ[x] × S_100` (`IsLocalization.mk'_surjective`), and infinite since `ℚ[x]` embeds. -/
@[dart_ring_fact]
theorem R_100_card_eq (prm : R_100.Param) : Cardinal.mk (R_100 prm) = Cardinal.aleph0 := by
  have hpoly : Countable R_100Poly := Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  have hc : Countable (R_100 prm) :=
    (IsLocalization.mk'_surjective (S_100 prm) (S := R_100 prm)).countable
  have hi : Infinite (R_100 prm) := by
    have hinj : Function.Injective (algebraMap R_100Poly (R_100 prm)) :=
      IsLocalization.injective (R_100 prm) (R_100.S_100_le_nonZeroDivisors prm)
    have : Infinite R_100Poly :=
      Infinite.of_injective (C : ℚ → R_100Poly) (C_injective _ _)
    exact Infinite.of_injective _ hinj
  exact Cardinal.mk_eq_aleph0 _

/-- **DART `DIM_000001` for `RING_000100` is `∞`** (Nagata): `R_100 prm` has prime chains of
every finite length (`R_100.exists_ltSeries`). -/
@[dart_ring_fact]
theorem R_100_krullDim_eq (prm : R_100.Param) : ringClassicalKrullDim (R_100 prm) = ⊤ :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (Order.krullDim_eq_top_iff.mpr ⟨R_100.exists_ltSeries prm⟩)

/-- The right-hand `DIM_000001` cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_100_krullDim_op_eq (prm : R_100.Param) :
    ringClassicalKrullDim (R_100 prm)ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]; exact R_100_krullDim_eq prm

/-- **DART `DIM_000004` for `RING_000100` is `∞`**: for a regular ring the global dimension equals
the Krull dimension (`IsRegularRing.globalDimension_eq_ringKrullDim`, Serre / Auslander–Buchsbaum,
mathlib PR #29699), and `R_100 prm` is regular (`R_100.isRegularRing`) of Krull dimension `∞`. -/
@[dart_ring_fact]
theorem R_100_globalDimension_eq (prm : R_100.Param) : globalDimension.{0} (R_100 prm) = ⊤ := by
  have := R_100.isRegularRing prm
  rw [IsRegularRing.globalDimension_eq_ringKrullDim.{0, 0} (R_100 prm), ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_100_krullDim_eq _))]

/-- The right-hand `DIM_000004` cell: `R_100 prm` is commutative, so `R_100 prm ≃+* (R_100 prm)ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_100_globalDimension_op_eq (prm : R_100.Param) :
    globalDimension.{0} (R_100 prm)ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (R_100 prm) (R_100 prm)ᵐᵒᵖ (RingEquiv.toOpposite _)]
  exact R_100_globalDimension_eq prm

end DartLean
