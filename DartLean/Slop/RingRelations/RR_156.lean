module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.BlockDiagonalEmbedding

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000156`: `RING_000181` (`lim T_{2^n}(ℚ)`) `SUBRING_OF` `RING_000176`
(`T_ω(ℚ)`). `A ∈ T_{2^n}(ℚ)` goes to the block-diagonal matrix `diag(A, A, …)` with consecutive
blocks of size `2^n` (`BlockDiagEmb.Φ181`); this respects the doubling maps, is injective, and is
upper triangular. -/
@[dart_ring_rel]
theorem RR_156 : SubringOf R_181 R_176 :=
  ⟨BlockDiagEmb.Φ181.codRestrict R_176Sub.toSubring BlockDiagEmb.Φ181_mem,
    fun _ _ h => BlockDiagEmb.Φ181_injective (congrArg Subtype.val h)⟩

end DartLean
