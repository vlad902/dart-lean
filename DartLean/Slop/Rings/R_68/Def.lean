module

public import DartLean.Slop.Rings.R_68.DowkerNotStronglyZeroDim
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Shrink
public import DartLean.Attributes

@[expose] public section

namespace DartLean

universe u

/-! # DART `RING_000068`: McGovern's commutative Zorn ring that isn't clean

DaRT's description, verbatim:

> Let `X` be a zero-dimensional topological space such that the Stone-Čech compactification `βX`
> is not zero-dimensional. The required ring is `R = C(X)`, the set of continuous functions from
> `X` into `ℝ`.  (A topological space is called zero-dimensional if it has a base of clopen
> sets.)

(Warren Wm. McGovern, *Clean semiprime f-rings with bounded inversion*, Communications in Algebra
**31** (2003), no. 7, 3295–3304 = `CITE_000090`,
**Example 20**, which is the one-line remark that "since there are zero-dimensional spaces `X`
for which `βX` is not zero-dimensional it follows that there are examples of a potent `C(X)`
which is not clean" — **no witness space is named there**.)

`X` is a free parameter, so `R_68` is an explicit function of `R_68.Param`, which transcribes
DaRT's two conditions **exactly** and with nothing added: no Tychonoff/`T35Space` hypothesis
appears, even though `C(X)` is usually studied for completely regular `X` and the witness below
happens to be completely regular.

## The witness

McGovern's Example 20 asserts that such a space exists but names none.  The standard witness is
**Dowker's space** `M` (C. H. Dowker, *Local dimension of normal spaces*, Quart. J. Math. Oxford
(2) **6** (1955), 101–120, §6, pp. 114–117; also Gillman–Jerison, *Rings of Continuous
Functions*, 16M): `M` has a base of clopen sets (Dowker [6.4], p. 116) while `βM` has none
(Dowker [6.2], p. 115, plus the argument in `DartLean.Slop.Rings.R_68.DowkerNotStronglyZeroDim`).

**Universe.**  Dowker's space is built out of the countable ordinals, so `↥DowkerM : Type 1`
(`Ordinal.{0} : Type 1`). It is small, though (it injects into `[0, ω₁) × ℝ`), so
`Shrink.{0} ↥DowkerM` is a homeomorphic copy in `Type`, and the witness is
`ULift.{u} (Shrink.{0} ↥DowkerM)`; both of DaRT's conditions transport along homeomorphisms (the
second one because `StoneCech` is functorial, `DartLean.R_68.homeomorphStoneCech`).  Hence
`Nonempty R_68.Param.{u}` in every universe.
-/

/-- DaRT's free parameter for `RING_000068`: a zero-dimensional space whose Stone–Čech
compactification is not zero-dimensional, "zero-dimensional" being DaRT's own gloss, *has a base
of clopen sets*. -/
structure R_68.Param where
  /-- The underlying topological space. -/
  X : Type u
  [topology : TopologicalSpace X]
  /-- `X` is zero-dimensional: its clopen sets are a base of its topology. -/
  zeroDim : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}
  /-- `βX` is **not** zero-dimensional. -/
  beta_not_zeroDim :
    ¬ TopologicalSpace.IsTopologicalBasis {s : Set (StoneCech X) | IsClopen s}

attribute [instance] R_68.Param.topology

/-- The parameter space is nonempty: the empty space has an empty Stone–Čech compactification
(`stoneCechUnit` has dense range), and an empty space trivially has a base of clopen sets,
contradicting `beta_not_zeroDim`.  This is what makes `C(X)` nontrivial. -/
theorem R_68.Param.nonempty_X (P : R_68.Param.{u}) : Nonempty P.X := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu : (Set.univ : Set (StoneCech P.X)) = ∅ := by
    rw [← (denseRange_stoneCechUnit (α := P.X)).closure_eq, Set.range_eq_empty, closure_empty]
  have hempty : IsEmpty (StoneCech P.X) := Set.univ_eq_empty_iff.1 hu
  exact P.beta_not_zeroDim (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ hs => hs.isOpen) fun a _ _ _ => (hempty.false a).elim)

/-- Vacuity guard: an empty `Param` would make every cell about `R_68` vacuously true.  This is
the only place a concrete parameter may appear; the witness is a `Type` copy of Dowker's space `M`. -/
instance R_68.Param.nonempty : Nonempty R_68.Param.{u} :=
  let e : ULift.{u} (Shrink.{0} ↥R_68.DowkerM) ≃ₜ ↥R_68.DowkerM :=
    Homeomorph.ulift.trans (Shrink.homeomorph ↥R_68.DowkerM).symm
  ⟨{ X := ULift.{u} (Shrink.{0} ↥R_68.DowkerM)
     zeroDim := R_68.isTopologicalBasis_clopens_of_homeomorph e R_68.isTopologicalBasis_clopens
     beta_not_zeroDim := fun h => R_68.not_isTopologicalBasis_clopens_stoneCech
       (R_68.isTopologicalBasis_clopens_of_homeomorph (R_68.homeomorphStoneCech e).symm h) }⟩

instance (prm : R_68.Param.{u}) : Nonempty prm.X := prm.nonempty_X

/-- **DART `RING_000068`**: `C(X)`, the ring of continuous real-valued functions on a
zero-dimensional space whose Stone–Čech compactification is not zero-dimensional. -/
@[implicit_reducible]
def R_68 (prm : R_68.Param.{u}) : Type u := C(prm.X, ℝ)

noncomputable instance (prm : R_68.Param.{u}) : CommRing (R_68 prm) :=
  inferInstanceAs (CommRing C(prm.X, ℝ))

instance (prm : R_68.Param.{u}) : Nontrivial (R_68 prm) :=
  haveI := prm.nonempty_X
  inferInstanceAs (Nontrivial C(prm.X, ℝ))

attribute [dart_ring] R_68

end DartLean
