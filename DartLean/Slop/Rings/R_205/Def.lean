module

public import Mathlib.Algebra.Field.ULift
public import DartLean.Slop.Rings.R_205.Field

@[expose] public section

/-! # DART `RING_000205`: Cohn's quadratic extension skew field

DaRT: *(Details to be added later) constructed using `p = 2` and `|Γ| = 1`*, citing
P. M. Cohn, *Skew Field Constructions*, LMS Lecture Note Series **27** (1977), just before
Theorem 5.6.1 (`CITE_000735`); the same construction is *Skew Fields* (1995) §5.9 + Th. 3.5.4.
It is the big field of a quadratic extension `K/k` with `[K:k]_R = 2 < [K:k]_L`.  DaRT's cells
record only that it is a noncommutative division ring.

**What is formalized.** `RING_000205` is **Cohn's field `L = E(t; α, δ)`** with `|Λ| = 1`,
`n = 2`, `ω = −1` (Cohn's `p = 2`, `|Γ| = 1`; in characteristic `2` this is Cohn's `m = 1`,
`ω = 1` case):

* `E = 𝔘(F⟨x_{ij} : i, j ∈ ℕ⟩)`, the free field (`FreeField.FullLoc`);
* `α : x_{ij} ↦ (−1)ⁱ x_{i,j+1}`, `δ : x_{ij} ↦ x_{i+1,j}`, extended to `E`, with `δα = −αδ`
  (`R_205.αE_δE`);
* `L` = the division ring of fractions of `E[t; α, δ]`, `c t = t c^α + c^δ` (`R_205.ofE_mul_t`).

**Relation to Cohn 1961.** Cohn's earlier construction of such a field (*Quadratic extensions of
skew fields*, Proc. LMS (3) **11** (1961) 531–556, §6, Theorem 6) starts from the free algebra
`A = F⟨a, b₀, b₁, …⟩` inside a valued field `V`, but does not go through as written: the grade of
p. 545 is not a filtration (`Counterexamples/Issue204/GradeCounterexample.lean`), and any valuation
`w` on a ring receiving `A` that agrees with the grade on the `a`-free part has `w(a) ≤ −1`; in
particular none has `w(a) = 0` (`Counterexamples/Issue204/GradeNoExtension.lean`).  The field `L`
is nonetheless exactly Cohn 1961's own **Theorem 5 + Cor. 5.1** applied to `(E, α, δ)`, and it is
the 1961 field under the dictionary `t = a`, `x_{ij} = [bⱼaⁱ] = bⱼDⁱ` (Cohn's `D` is the inner
`S`-derivation `xD = xa − a·xS`, and indeed `x_{ij} t − t x_{ij}^α = x_{i+1,j}` in `L`): the free
algebra `F⟨a, b₀, b₁, …⟩` *is* `F⟨x_{ij}⟩[t; α, δ]` (`OreDecomp.equivOre`, in the mirrored
convention).  In Lean: `R_205.toL : F⟨a, b₀, b₁, …⟩ →+* L` with `toL a = t` (`R_205.toL_a`),
`toL bⱼ = x_{0j}` (`R_205.toL_b`) is injective (`R_205.toL_injective`), and
`x_{ij} t = t x_{ij}^α + x_{i+1,j}` (`R_205.x_mul_t`), all in `Generators.lean`.

**It is the free field.** `L ≅ 𝔘(F⟨a, b₀, b₁, …⟩)`, the universal field of fractions of the free
algebra on countably many generators, via `toL`: `R_205.equivU` / `R_205.isUniversal_L`
(`FreeFieldIso.lean`). The localization `A_Σ` at the matrices `toL` inverts is local over `L` (Cramer +
Schur complements, `UnivLocSpecialization.lean`), which makes `E[t; α, δ] → 𝔘(A)` injective. Word reversal
then gives the involution `P_163_R_205`. No direct involution of `E(t; α, δ)` with `E* = E` and
`t* ∈ E^× t + E` exists (it would swap `Et + E ⊊ tE + E`).

**Left/right.** Cohn writes operators on the right (`c t = t c^α + c^δ`, `(ab)^δ = a^δ b^α +
a b^δ`).  The repo's `OrePoly` is the mirror image (`t c = σ(c) t + δ(c)`); `L` is built as
`(Eᵐᵒᵖ[t; αᵒᵖ, δᵒᵖ]_{repo})`'s fraction field, opposite-ringed back, so `R_205 prm` is Cohn's `L`
itself, not its opposite (`Field.lean`).  All DaRT cells for this ring are side-symmetric anyway.

`F` is DaRT's only free parameter ("any commutative field"), so `R_205.Param` carries exactly a
field.
-/

namespace DartLean

universe u

/-- DaRT's free parameter for `RING_000205`: Cohn's "any commutative field `F`". -/
structure R_205.Param where
  /-- The ground field. -/
  F : Type u
  [field : Field F]

attribute [instance] R_205.Param.field

/-- Vacuity guard; the witness is `F = ℚ`, lifted into `Type u`. -/
instance R_205.Param.nonempty : Nonempty R_205.Param.{u} := ⟨{ F := ULift.{u} ℚ }⟩

/-- **DART `RING_000205`**, Cohn's quadratic extension skew field: `L = E(t; α, δ)` with
`E = 𝔘(F⟨x_{ij}⟩)`, `x_{ij}^α = (−1)ⁱ x_{i,j+1}`, `x_{ij}^δ = x_{i+1,j}` (Cohn, *Skew Fields*
§5.9 = *Skew Field Constructions* §5.6, `|Λ| = 1`, `n = 2`, `ω = −1`). -/
@[implicit_reducible]
def R_205 (prm : R_205.Param.{u}) : Type u := R_205.L prm.F

noncomputable instance (prm : R_205.Param.{u}) : DivisionRing (R_205 prm) :=
  inferInstanceAs (DivisionRing (R_205.L prm.F))

instance (prm : R_205.Param.{u}) : Nontrivial (R_205 prm) :=
  inferInstanceAs (Nontrivial (R_205.L prm.F))

attribute [dart_ring] R_205

end DartLean
