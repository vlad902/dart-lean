module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.BlockDiagonalEmbedding

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000160`: `RING_000183` (`lim M_{2^n}(ℚ)`) `SUBRING_OF` `RING_000174`
(`RCFM_ω(ℚ)`). `A ∈ M_{2^n}(ℚ)` goes to the block-diagonal matrix `diag(A, A, …)` with respect to
compatible bijections `ℕ ≃ ℕ × {0,…,2^n-1}` (`BlockDiagEmb.Φ183`); this respects the doubling maps,
is injective, and is row-and-column finite. -/
@[dart_ring_rel]
theorem RR_160 : SubringOf R_183 R_174 :=
  ⟨BlockDiagEmb.Φ183.codRestrict R_174Sub.toSubring BlockDiagEmb.Φ183_mem,
    fun _ _ h => BlockDiagEmb.Φ183_injective (congrArg Subtype.val h)⟩

end DartLean
