module

public import DartLean.Slop.RingProperties.P_31.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_61.LocalizationAwayX
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Rings.R_100103.CenterTopRegular
public import DartLean.Slop.Rings.R_1.P_31
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # Hand-written refutations for `P_31` (top regular) -/

namespace DartLean

/-- DaRT-unrecorded: `PROP_000031` does not satisfy `METAPROP_000009` (localization).
`R_61 = ℚ[X, Y]_{(X, Y)}` is local, so it has `P_31`; its localization `T = R_61[1/x]`
(`LocR61.T61`) does not: `J(T) ⊆ ker φ_c` for the surjections `φ_c : T ↠ ℚ(X)`, `X ↦ X`, `Y ↦ cX`; an inner
inverse of `a = y/x` mod `J(T)` gives `1 - ya ∈ ker φ_c` for all `c ≠ 0`, hence (polynomial in `c`)
for `c = 0` too, where `φ_0(a) = 0`.
Engine: `DartLean/Slop/Rings/R_61/LocalizationAwayX.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_31.{u} : ¬ MP_9.{u} P_31 :=
  LocR61.localizationOf.not_MP_9 (P_31.ulift_iff.mpr LocR61.P_31_R_61')
    (fun h => LocR61.not_P_31_T61 (P_31.ulift_iff.mp h))

/-! ### The centre (`MP_10`) — **SETTLED FALSE**

DART-unrecorded (`METAPROP_000010` has no record for `PROP_000031`).  The witness and the whole
argument live in `DartLean/Slop/Rings/R_100103/CenterTopRegular.lean`; `not_MP_10_P_31` below is the statement.

**The witness.**  `RR ⊆ IncidenceAlgebra ℚ ℕ` ("upper triangular `ℕ × ℕ` matrices over `ℚ`"):
the elements whose `n`-th diagonal entry lies in `ℤ_(pₙ)` (`pₙ` = the `n`-th prime) and whose
off-diagonal entries occupy only finitely many columns.  Its strictly-upper part `N` is a nil
ideal, `RR ⧸ N ≅ ∏ₙ ℤ_(pₙ)`, so `J(RR)` is the preimage of `∏ₙ pₙℤ_(pₙ)` and
`RR ⧸ J(RR) ≅ ∏ₚ 𝔽ₚ` is von Neumann regular; but commuting with the matrix units `e_{ij}` forces
a central element to be a *constant* diagonal, so `Z(RR) = ⋂ₚ ℤ_(p) = ℤ`, and `ℤ` is not top
regular (`J(ℤ) = 0`, `2 ∉ 2ℤ·2`).

**Why the standard engines fail**:

* *Square-zero extensions self-defeat.*  For `0 → K → R → B → 0` with `K² = 0` and `B` regular,
  the image of `Z(R)` in `Z(B)` is `ker` of a derivation `D` on `E := {b ∈ Z(B) : bk = kb}`.  The
  group inverse of a commutative ring is unique, so `E` is closed under it, and `D(c) = 0` forces
  `D(c#) = 0` (with `e = c c#`: `e D(e) = 0` hence `D(e) = 0` hence `D(c#) = 2e D(c#) = 0`).  So
  `Z(R) ⧸ J(Z(R))` is regular — this kills the trivial/triangular extension family outright, and
  it is why the construction below needs `N² ≠ 0` (`e₁₂e₂₃ = e₁₃`).
* *Nil radicals self-defeat.*  If `J(R)` is nil and `R ⧸ J(R)` is regular, central idempotents and
  units lift, so `Z(R)/(Z(R) ∩ J(R))` is regular and equals `Z(R) ⧸ J(Z(R))`.  `J(RR)` is not nil
  (it contains `diag(p₀, p₁, …)`).
* *Finitely many blocks self-defeat.*  A semilocal ring has semilocal centre (Camps–Dicks), whose
  radical quotient is semisimple, hence regular; the witness needs infinitely many local diagonal
  blocks with thin intersection, and `⋂ₚ ℤ_(p) = ℤ` is the cheapest such family.
* Hong–Kim–Lee, *Exchange rings and their extensions*, JPAA **179** (2003) 117–126, Example 2.7
  (an AF-algebra with centre `C[0,1]`) is **not**
  a witness: `C*`-algebras are semiprimitive, and a regular ring has regular centre, so that `R`
  is not von Neumann regular and fails `P_31` itself.  Its failure is of idempotent-lifting
  (real-rank-zero) type, not of `VNR`-mod-`J` type.  (Note also that "exchange ⟹ `R ⧸ J` regular"
  is false: AF-algebras are exchange, semiprimitive and not regular.)
-/

open CenterTopRegular in
/-- **`MP_10` is FALSE for `PROP_000031` (top regular).**  The centre of the top-regular ring
`CenterTopRegular.RR` is `ℤ`, which is not top regular.  Full construction and proof in
`DartLean/Slop/Rings/R_100103/CenterTopRegular.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_31 : ¬ MP_10.{u} P_31.{u} := by
  intro h
  have h1 : P_31 (ULift.{u} RR) := P_31_of_ringEquiv ULift.ringEquiv.symm P_31_RR
  have h3 : P_31 (Subring.center RR) :=
    P_31_of_ringEquiv (Subring.centerCongr (ULift.ringEquiv (R := RR))) (h h1)
  exact not_P_31_center h3

/-! ### `MP_11` (locality) is **FALSE** for `P_31` -/

/-- **`MP_11` is FALSE for `P_31` (top regular).**  DART-unrecorded.  Local rings are top regular
(`R ⧸ J` is a field, `P_31_of_isLocalRing`), so every stalk of `ℤ` is; `ℤ` is not
(`not_P_31_R_1`: `J(ℤ) = 0` and `ℤ` is not von Neumann regular).  See
`not_MP_11_of_forall_isLocalRing`. -/
@[dart_metaproperty]
theorem not_MP_11_P_31.{u} : ¬ MP_11.{u} P_31 :=
  not_MP_11_of_forall_isLocalRing (B := ULift.{u} R_1)
    (fun _ _ _ => CenterTopRegular.P_31_of_isLocalRing)
    (fun h => not_P_31_R_1 (P_31.ulift_iff.mp h))

end DartLean
