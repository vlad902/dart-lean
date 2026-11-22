module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Slop.Rings.R_221.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000224`: `RING_000221` (periodic integer sequences) `IMAGE_OF` `RING_000167`
(`ℤ[x₀, x₁, …]`).  `R_221` is countable, so sending `xₙ` to the `n`-th term of an enumeration
of `R_221` is a surjection. -/
@[dart_ring_rel]
theorem RR_224 : ImageOf R_221 R_167 := by
  obtain ⟨g, hg⟩ := exists_surjective_nat R_221
  refine ⟨(MvPolynomial.aeval g : MvPolynomial ℕ ℤ →ₐ[ℤ] R_221).toRingHom, fun a => ?_⟩
  obtain ⟨n, rfl⟩ := hg a
  exact ⟨MvPolynomial.X n, MvPolynomial.aeval_X g n⟩

end DartLean
