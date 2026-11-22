module

public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.RingProperties.P_101.Def

@[expose] public section

namespace DartLean

namespace PiSocle

/-!
# Essentiality of the socle of a product

`PiSocle.lean` shows every minimal left ideal of `∏ᵢ Rᵢ` lives in a single coordinate.  The same
single-coordinate move settles **essentiality** of the socle, with no finiteness on `ι`:

*if every `soc(Rᵢ)` is essential in `Rᵢ`, then `soc(∏ᵢ Rᵢ)` is essential in `∏ᵢ Rᵢ`.*

Given a nonzero ideal `K` of the product, some coordinate ideal `proj K i` is nonzero, so it meets
`soc(Rᵢ)` in a nonzero `y`; then `Pi.single i y` is a nonzero element of `soc(∏) ⊓ K`
(`piSingle_mem_socle` and `singleI_proj_le`).

Note this is *not* the statement that `soc(∏) = ∏ soc(Rᵢ)`, which fails for infinite `ι` — the
socle of an infinite product is only the finitely supported part.  Essentiality survives anyway.
-/

variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]

/-- **The socle of a product is essential as soon as each factor's socle is.**  No finiteness. -/
theorem isEssential_socle_pi (h : ∀ i, IsEssential (Ring.socle (R i))) :
    IsEssential (Ring.socle (∀ i, R i)) := by
  classical
  intro K hK
  obtain ⟨i, hi⟩ := PiIdeal.exists_proj_ne_bot hK
  obtain ⟨y, hy, hy0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (h i (PiIdeal.proj K i) hi)
  intro hcon
  refine hy0 ?_
  have h1 : (Pi.single i y : ∀ j, R j) ∈ Ring.socle (∀ j, R j) := piSingle_mem_socle i hy.1
  have h2 : (Pi.single i y : ∀ j, R j) ∈ K :=
    singleI_proj_le i K (piSingle_mem_singleI hy.2)
  have h3 : (Pi.single i y : ∀ j, R j) ∈ Ring.socle (∀ j, R j) ⊓ K := ⟨h1, h2⟩
  rw [hcon] at h3
  have h4 : (Pi.single i y : ∀ j, R j) = 0 := by simpa using h3
  simpa using congrFun h4 i

/-- `PROP_000101` for a product of rings each of which has essential socle. -/
theorem P_101_pi (h : ∀ i, P_101.left (R i)) :
    P_101.left (∀ i, R i) :=
  isEssential_socle_pi h

end PiSocle

end DartLean
