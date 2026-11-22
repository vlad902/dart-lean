module

public import DartLean.Slop.Annihilators.AWStar
public import DartLean.Slop.Localization.MaximalQuotientRing
public import DartLean.Slop.Annihilators.GroupVonNeumannAlgebra
public import DartLean.Attributes

@[expose] public section

/-! # DART `RING_000162`: Goodearl's simple self-injective operator algebra

DaRT: *Let `S` be an `AW*`-factor of type `II_f`.  The maximal right quotient ring of this
algebra is the required ring.*  Source (`CITE_000459`): K. R. Goodearl, *Simple self-injective
rings need not be artinian*, Comm. Algebra **2** (1974) 83–89, **Theorem 2, p. 87**, which refers
to I. Kaplansky, *Projections in Banach algebras*, Ann. of Math. (2) **53** (1951) 235–249 for the
definitions.

## Parameter (Kaplansky 1951, transcribed in `DartLean/Slop/Annihilators/AWStar.lean`)

* `awstar` — **p. 236**: a C\*-algebra with (A) every orthogonal set of projections has a LUB and
  (B) every maximal commutative self-adjoint subalgebra is the smallest closed subalgebra
  containing its projections.  (Mathlib's `CStarAlgebra` is unital; Kaplansky's Cor. 2 to
  Thm 2.3, p. 237, shows every AW\*-algebra is.)
* `factor` — centre `= ℂ · 1` (Murray–von Neumann; Kaplansky uses the word without defining it).
* `finite` — **p. 240**: the unit is a finite projection (`f ~ 1`, `f ≤ 1` ⇒ `f = 1`).
* `typeII` — **p. 241**: no abelian projection, every non-zero direct summand contains a non-zero
  finite projection.  "Finite and of type II" is Kaplansky's **II₁** = DaRT's/Goodearl's `II_f`.
* `nontrivial` — the zero algebra satisfies all of the above vacuously; DaRT does not consider
  the zero ring (the standing `Nontrivial` exception).

## The ring

`R_162 prm := MaxRightQuotientRing prm.S`, Utumi's maximal **right** quotient ring
`Qʳ_max(S) = lim→ Hom_S(D, S)` over dense right ideals `D` of `S` (as a ring; the C\*-structure
is forgotten).  It is realised as `(MaxLeftQuotientRing Sᵐᵒᵖ)ᵐᵒᵖ`; see
`DartLean/Slop/Localization/MaximalQuotientRing.lean` for the side bookkeeping: right ideals / right-linear
maps of `S` are left ideals / left-linear maps of `Sᵐᵒᵖ`, and composition reverses, so a
`.right` cell of `R_162` is a left-handed statement about `MaxLeftQuotientRing Sᵐᵒᵖ`, to which
the repo's left-handed theory applies directly.

`R_162.Param.nonempty`: the commutant of the right regular representation of the finitary
permutations of `ULift ℕ` (`DartLean/Slop/Annihilators/GroupVonNeumannAlgebra.lean`).
-/

namespace DartLean

universe u

/-- DaRT's parameter for `RING_000162`: an AW\*-factor of type II_f (Kaplansky 1951). -/
structure R_162.Param where
  /-- The AW\*-algebra `S`. -/
  S : Type u
  [cstar : CStarAlgebra S]
  [nontrivial : Nontrivial S]
  /-- Kaplansky p. 236, (A) + (B). -/
  awstar : IsAWStarAlgebra S
  /-- Factor: the centre is `ℂ · 1`. -/
  factor : IsFactor S
  /-- Kaplansky p. 240: `1` is a finite projection. -/
  finite : IsFiniteAWStar S
  /-- Kaplansky p. 241: type II. -/
  typeII : IsTypeII S

attribute [instance] R_162.Param.cstar R_162.Param.nontrivial

/-- Vacuity guard.  Witness: the group von Neumann algebra of the finitary permutations of `ℕ`
(Schwartz, *W\*-Algebras*, 1967, §5 pp. 162–167), realised as `{R_g}'` on `ℓ²(G)`
(`exists_typeII1_factor`). -/
instance R_162.Param.nonempty : Nonempty R_162.Param.{u} := by
  obtain ⟨S, _, _, h1, h2, h3, h4⟩ := exists_typeII1_factor.{u}
  exact ⟨⟨S, h1, h2, h3, h4⟩⟩

/-- `RING_000162`: the maximal right quotient ring `Qʳ_max(S)` of an AW\*-factor `S` of type
II_f. -/
@[implicit_reducible]
def R_162 (prm : R_162.Param.{u}) : Type u := MaxRightQuotientRing prm.S

instance (prm : R_162.Param.{u}) : Ring (R_162 prm) :=
  inferInstanceAs (Ring (MaxRightQuotientRing prm.S))

instance (prm : R_162.Param.{u}) : Nontrivial (R_162 prm) :=
  inferInstanceAs (Nontrivial (MaxRightQuotientRing prm.S))

attribute [dart_ring] R_162

end DartLean
