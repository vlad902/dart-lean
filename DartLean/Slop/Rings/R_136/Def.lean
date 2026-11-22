module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import DartLean.Attributes

@[expose] public section

open Filter Topology

namespace DartLean

/-! # DART `RING_000136`: the ring `O_n` of germs of holomorphic functions on `ℂⁿ`, `n > 1`

DaRT's `description`, verbatim:

> *"The ring of germs (at the origin) of holomorphic functions on `ℂ^n`, where `n > 1`. This can
> also be described as the subring of the power series ring in `n` variables over `ℂ` whose
> members have positive radius of convergence at the origin."*

`n` is a **material** parameter — `RING_000136`'s recorded Krull dimension (`DIM_000001`) is `$n$`
and its display name is `ring of germs of holomorphic functions on $\mathbb C^n$, $n>1$` — so the
ring is an explicit function of `R_136.Param`.

## The model

A *germ at the origin* is an equivalence class of functions that agree on some neighbourhood of
`0`, which is exactly Mathlib's `Filter.Germ (𝓝 (0 : Fin n → ℂ)) ℂ`; `holomorphicGerms n` is the
subring of those germs that are represented by a function holomorphic at the origin
(`AnalyticAt ℂ f 0`, Mathlib's notion of complex analyticity at a point, which for `ℂⁿ → ℂ` is
holomorphy).  That this is a *subring* is the content of `AnalyticAt.add`/`.neg`/`.mul` plus
`analyticAt_const`, and it is well posed on germs because `AnalyticAt` is preserved under
`=ᶠ[𝓝 0]` (`AnalyticAt.congr`).  `ℂⁿ` is `Fin n → ℂ` with its product norm.

**Reading of "holomorphic functions on `ℂⁿ`".**  Taken at face value that phrase says *entire*
functions, whose germs at `0` form a proper subring of `O_n` — a ring that is not local and so
would refute `RING_000136`'s own recorded cells.  DaRT's second sentence arbitrates: the
power-series-with-positive-radius description is `O_n`, the germs of functions holomorphic on
*some neighbourhood of the origin*, which is the standard meaning of "the ring of germs at the
origin" and the reading formalized here.

**The second description is not the one formalized.**  It needs a radius of
convergence for a *multivariate* formal power series, so "the subring of `ℂ⟦x_1,…,x_n⟧` whose
members have positive radius of convergence at the origin" cannot be written down directly.  Per
the repo's rule against substituting an equivalent definition, the primary (germ) description is
the one taken; the Taylor-coefficient isomorphism `O_n ≅ {F ∈ ℂ⟦x⟧ | F converges near 0}` would
be a separate theorem. -/

/-- DaRT's free parameter for `RING_000136`: the number `n > 1` of complex variables. -/
structure R_136.Param where
  /-- The number of complex variables. -/
  n : ℕ
  /-- DaRT: "where `n > 1`". -/
  one_lt_n : 1 < n

/-- Vacuity guard: an empty `Param` would make every cell about `R_136` vacuously true.  This is
the only place a concrete parameter may appear; the witness is `n = 2`. -/
instance R_136.Param.nonempty : Nonempty R_136.Param :=
  ⟨{ n := 2, one_lt_n := Nat.one_lt_two }⟩

/-- The germs at the origin of `ℂⁿ` that are represented by a function holomorphic there: DaRT's
`O_n`, as a subring of all germs of `ℂ`-valued functions at `0`. -/
def holomorphicGerms (n : ℕ) : Subring (Germ (𝓝 (0 : Fin n → ℂ)) ℂ) where
  carrier := {x | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (↑f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = x}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by
    rintro x ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩
  mul_mem' := by
    rintro x y ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

theorem mem_holomorphicGerms_iff {n : ℕ} {x : Germ (𝓝 (0 : Fin n → ℂ)) ℂ} :
    x ∈ holomorphicGerms n ↔
      ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ (↑f : Germ (𝓝 (0 : Fin n → ℂ)) ℂ) = x :=
  Iff.rfl

/-- **DART `RING_000136`**: the ring of germs at the origin of holomorphic functions on `ℂⁿ`. -/
@[implicit_reducible]
def R_136 (prm : R_136.Param) : Type := holomorphicGerms prm.n

noncomputable instance (prm : R_136.Param) : CommRing (R_136 prm) :=
  inferInstanceAs (CommRing (holomorphicGerms prm.n))

instance (prm : R_136.Param) : Nontrivial (R_136 prm) :=
  inferInstanceAs (Nontrivial (holomorphicGerms prm.n))

attribute [dart_ring] R_136

end DartLean
