module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_18.Def
public import DartLean.Slop.RingProperties.P_18.CommutativeQF
public import DartLean.Slop.RingProperties.P_19.Meta
public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Radicals.MatrixJacobson
public import Mathlib.LinearAlgebra.Matrix.Ideal

@[expose] public section

namespace DartLean

/-! ### Localizations (`MP_9`) — **TRUE**, formalized

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000018`).  Nothing is open here (about 150–250 lines of commutative algebra); it is proved by `MP_9_P_18` below.

The reason is a small piece of commutative algebra: **over commutative rings,
"Frobenius" and "quasi-Frobenius" coincide** — `P18.P_18_of_P_19_of_commRing` in
`DartLean/Slop/RingProperties/P_18/CommutativeQF.lean`.  Given that, `MP_9 P_18` is three lines:
`P_18 R → P_19 R` definitionally, `MP_9_P_19` (`P_19/Meta.lean`) gives `P_19 (Localization S)`,
and the commutative implication upgrades it back to `P_18`.  (Nakayama, *On Frobeniusean
algebras II*, Ann. of Math. **42** (1941) 1–21; Lam, *Lectures on Modules and Rings*, GTM **189**,
§16, esp. (16.14) and the discussion of the Nakayama permutation, which is trivial in the
commutative case; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts **158**, §1.)

**What actually closed it** was *not* the textbook route (the
decomposition `R ≅ ∏ Rᵢ` into Artinian local rings via `IsArtinianRing.equivPi`, "a local Artinian
self-injective ring has simple socle", then multiplying back up).  That route was never attempted;
neither was the alternative of transporting the socle isomorphism along the ring direct factor
`Localization S ≅ eR` of `exists_localization_section`.  Instead the whole thing collapses to a
**minimal-annihilator choice**: a module isomorphism `R ⧸ J ≅ soc(R)` is exactly a single element
`x` with `ann(x) = J` and `R x = soc(R)`; picking `x ∈ soc(R)` with `ann(x)` minimal (DCC) forces
`ann(x) = J` — otherwise a maximal ideal `m` misses `ann(x)`, the Kasch condition of a QF ring
gives `y ≠ 0` with `ann(y) = m`, and `ann(x + y) = ann(x) ⊓ m` is strictly smaller — and then
`R x = soc(R)` is the double-annihilator duality `ann(ann(R x)) = R x` applied to
`soc(R) = ann(J)`.  No local decomposition, no CRT, no multiplicity count; the two inputs (Kasch,
duality) were already in `P_19/Def.lean`.  See the module docstring of `CommutativeQF.lean`. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000018`).

`P_18` is `P_19` plus a socle isomorphism, and over a *commutative* ring the second conjunct is
automatic (`P18.P_18_of_P_19_of_commRing`), so this is just `MP_9_P_19` sandwiched between the two
directions of that collapse. -/
@[dart_metaproperty]
theorem MP_9_P_18 : MP_9 P_18 := by
  intro R _ S _ h
  exact P18.P_18_of_P_19_of_commRing (MP_9_P_19 S h.1)

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded for `METAPROP_000005`; DART already records `METAPROP_000006` **false** for
`PROP_000018`.

The socle conjunct of `P_18` is handled through a **single generator**: a left-module isomorphism
`soc(R) ≅ R ⧸ J(R)` is the same datum as an element `x` with `R x = soc(R)` and
`l.ann(x) = J(R)` (`P18.nonempty_socleEquiv_of_generator` and its converse
`P18.exists_generator_of_socleEquiv`).  This is precisely the reformulation the `Def.lean`
docstring uses for Nakayama's left/right symmetry theorem, and it makes the product argument
elementary: pick a generator `xᵢ` in each factor and take the tuple `x = (xᵢ)ᵢ`.

* `R x = ∏ᵢ Rᵢ xᵢ` for **any** index type (`PiIdeal.span_singleton_eq_pi`), and
* `l.ann(x) = ∏ᵢ l.ann(xᵢ) = ∏ᵢ J(Rᵢ) = J(∏ᵢ Rᵢ)` for **any** index type
  (`PiIdeal.jacobson_pi`).

So the socle conjunct alone would survive arbitrary products; finiteness enters only through
`soc(∏ᵢ Rᵢ) = ∏ᵢ soc(Rᵢ)` (`PiSocle.socle_pi`) and through the quasi-Frobenius conjunct, whose
Noetherian half is what actually breaks `MP_6` (`not_MP_6_P_19`). -/

namespace P18

variable {R : Type u} [Ring R]

/-- **A generator gives the Frobenius socle isomorphism.**  If `R x = soc(R)` and the left
annihilator of `x` is `J(R)`, then `a ↦ a x` induces `R ⧸ J(R) ≅ soc(R)`.  (Noncommutative
counterpart of the construction in `P_18/CommutativeQF.lean`.) -/
theorem nonempty_socleEquiv_of_generator {x : R}
    (hspan : Ideal.span {x} = Ring.socle R)
    (hann : ∀ a : R, a * x = 0 ↔ a ∈ Ring.jacobson R) :
    Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R)) := by
  set f : R →ₗ[R] R := LinearMap.toSpanSingleton R R x with hf
  have hkerf : LinearMap.ker f = Ring.jacobson R := by
    ext a
    simpa [hf, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hann a
  have hrangef : LinearMap.range f = Ring.socle R := by
    rw [← hspan]
    ext b
    simp [hf, LinearMap.mem_range, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      Ideal.mem_span_singleton', eq_comm]
  exact ⟨(hkerf ▸ (LinearMap.quotKerEquivRange f).trans (LinearEquiv.ofEq _ _ hrangef)).symm⟩

/-- **Conversely, the Frobenius socle isomorphism produces a generator**: the preimage of the
class of `1` generates the socle and has left annihilator exactly `J(R)`. -/
theorem exists_generator_of_socleEquiv
    (h : Nonempty (↥(Ring.socle R) ≃ₗ[R] (R ⧸ Ring.jacobson R))) :
    ∃ x : R, Ideal.span {x} = Ring.socle R ∧ ∀ a : R, a * x = 0 ↔ a ∈ Ring.jacobson R := by
  obtain ⟨f⟩ := h
  set y : ↥(Ring.socle R) := f.symm (Submodule.Quotient.mk 1) with hy
  have hfy : f y = Submodule.Quotient.mk 1 := by rw [hy, LinearEquiv.apply_symm_apply]
  have hkey : ∀ a : R, f (a • y) = Submodule.Quotient.mk a := by
    intro a
    rw [map_smul, hfy, ← Submodule.Quotient.mk_smul]
    simp
  have hsmul : ∀ a : R, ((a • y : ↥(Ring.socle R)) : R) = a * (y : R) := fun a => rfl
  refine ⟨(y : R), le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact y.property
  · intro z hz
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (f ⟨z, hz⟩)
    have heq : a • y = (⟨z, hz⟩ : ↥(Ring.socle R)) := f.injective (by rw [hkey, ha])
    exact Ideal.mem_span_singleton'.mpr ⟨a, by rw [← hsmul a, heq]⟩
  · intro a
    rw [← hsmul a]
    constructor
    · intro hzero
      have hy0 : a • y = 0 := Subtype.ext (by simpa using hzero)
      refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      rw [← hkey a, hy0, map_zero]
    · intro hmem
      have hf0 : f (a • y) = 0 := by
        rw [hkey a]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hmem
      have hy0 : a • y = 0 := f.injective (by rw [hf0, map_zero])
      simpa using congrArg Subtype.val hy0

end P18

/-- **`MP_5` is TRUE for `P_18`.**  The quasi-Frobenius conjunct is `MP_5_P_19`; the socle
conjunct is the tuple `(xᵢ)ᵢ` of per-coordinate generators. -/
@[dart_metaproperty]
theorem MP_5_P_18 : MP_5.{u} P_18 := by
  dsimp [MP_5, P_18, RingProperty.left]
  intro ι _ _ R _ hR
  refine ⟨MP_5_P_19 R fun i => (hR i).1, ?_⟩
  choose x hspan hann using fun i => P18.exists_generator_of_socleEquiv (hR i).2
  refine P18.nonempty_socleEquiv_of_generator (x := fun i => x i) ?_ ?_
  · rw [PiIdeal.span_singleton_eq_pi, PiSocle.socle_pi]
    exact congrArg Ideal.pi (funext hspan)
  · intro a
    rw [PiIdeal.jacobson_pi, Ideal.mem_pi]
    constructor
    · exact fun h i => (hann i (a i)).mp (congrFun h i)
    · exact fun h => funext fun i => (hann i (a i)).mpr (h i)

/-! ## Matrix rings (`MP_2`) — **TRUE**, formalized

DART-unrecorded (`METAPROP_000002` has no record for `PROP_000018`).

**Consistency with DART's own data.**  DART records `METAPROP_000001` (Morita) **false** for
`PROP_000018` — correctly: "Frobenius" is the classical example of a property that is *not* a
Morita invariant while quasi-Frobenius is (Nakayama, *On Frobeniusean algebras II*, Ann. of Math.
**42** (1941) 1–21; Lam, *Lectures on Modules and Rings*, GTM **189**, §16).  Since
`MP_1 ↔ MP_2 ∧ MP_8` in this repo (`MP_1_of_MP_2_and_MP_8`, `DartLean/Slop/Matrix/Morita.lean`), the
theorem below (`MP_2 = true`) together with DART's recorded `MP_1 = false` is exactly what
**forces `MP_8 = false`** (a full corner of a Frobenius ring need not be Frobenius; derived by
the closure, not proved in Lean).  So all
three legs agree: the Morita failure of Frobenius-ness sits entirely on the *corner* leg.

**Why the matrix leg survives.**  In multiplicity language (a basic quasi-Frobenius algebra
`Λ` with `Λ ⧸ J(Λ) ≅ ⊕ᵢ Tᵢ^{mᵢ}` is Frobenius iff `mᵢ = m_{σ(i)}`, `σ` the Nakayama
permutation), passing from `R` to `Mₙ(R)` multiplies every multiplicity `mᵢ` by the same `n`, so the
Frobenius condition is untouched.  The Lean proof does not use multiplicities at all;
it uses the **single-generator** reformulation of the socle conjunct already
set up for `MP_5` (`P18.nonempty_socleEquiv_of_generator` / `P18.exists_generator_of_socleEquiv`):
a generator `x ∈ R` with `R x = soc(R)` and `l.ann(x) = J(R)` is sent to the **scalar matrix**
`diag(x, …, x)`, and both conditions go up entrywise:

* `l.ann(diag(x)) = Mₙ(l.ann(x)) = Mₙ(J(R)) = J(Mₙ(R))` (`MatrixSocle.mul_diagonal_eq_zero_iff`,
  off `ring_jacobson_matrix`);
* `Mₙ(R)·diag(x) = Mₙ(R x) = Mₙ(soc R) = soc(Mₙ(R))`
  (`MatrixSocle.span_singleton_diagonal` and `MatrixSocle.socle_matrix`).

The one genuinely new ingredient is `MatrixSocle.socle_matrix`, i.e. **`Soc(Mₙ(R)) = Mₙ(Soc R)`**
for any *semilocal* `R` (Lam, *A First Course in Noncommutative Rings*, GTM **131**, §11;
Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §9).  It is obtained by combining
two facts already in the repo: `soc(S) = r.ann(J(S))` whenever `S ⧸ J(S)` is semisimple
(`socle_eq_rightAnnihilatorIdeal_jacobson`, `DartLean/Slop/Socle/Socle.lean`) and
`J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`, `DartLean/Slop/Radicals/MatrixJacobson.lean`); annihilating
`Mₙ(J(R))` is an entrywise condition, tested by the matrix units `E_{ii}·y`.  `Mₙ(R)` is semilocal
because `Mₙ(R) ⧸ J(Mₙ(R)) ≅ Mₙ(R ⧸ J(R))` (`matrixQuotJacobsonEquiv`), and here `R` is semilocal
because a quasi-Frobenius ring is semiprimary (Faith's theorem,
`P19.isSemiprimaryRing_of_injective`).

The quasi-Frobenius conjunct is assembled from `MP_2_P_64` and `MP_2_P_80` directly rather than
taken from `MP_2_P_19`, purely to keep the dependency chain short — the two routes are
mathematically the same and `MP_2_P_19` would serve equally well. -/

namespace MatrixSocle

open Matrix

variable {R : Type u} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **`Soc(Mₙ(R)) = Mₙ(Soc R)`** for a semilocal ring `R` (i.e. `R ⧸ J(R)` semisimple; in
particular for every semiprimary, hence every Artinian or quasi-Frobenius, ring).

Both sides are the right annihilator of the Jacobson radical
(`socle_eq_rightAnnihilatorIdeal_jacobson`), `J(Mₙ(R)) = Mₙ(J(R))` (`ring_jacobson_matrix`), and
annihilating `Mₙ(J(R))` is entrywise: `(E_{ii}·y) · X` has `y · Xᵢⱼ` in position `(i,j)`.

Lam, *A First Course in Noncommutative Rings*, GTM **131**, §11; Anderson–Fuller, *Rings and
Categories of Modules*, GTM **13**, §9. -/
theorem socle_matrix (R : Type u) [Ring R] (n : Type*) [Fintype n] [DecidableEq n]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    Ring.socle (Matrix n n R) = (Ring.socle R).matrix n := by
  have : IsSemisimpleRing (Matrix n n R ⧸ Ring.jacobson (Matrix n n R)) :=
    matrixQuotJacobsonEquiv.symm.isSemisimpleRing
  rw [socle_eq_rightAnnihilatorIdeal_jacobson (Matrix n n R),
    socle_eq_rightAnnihilatorIdeal_jacobson R]
  ext X
  rw [Ideal.mem_matrix]
  simp only [mem_rightAnnihilatorIdeal]
  constructor
  · intro h i j y hy
    have hY : Matrix.single i i y ∈ Ring.jacobson (Matrix n n R) := by
      rw [ring_jacobson_matrix, Ideal.mem_matrix]
      intro a b
      rw [Matrix.single_apply]
      split
      · exact hy
      · exact zero_mem _
    have hzero := congrFun (congrFun (h _ hY) i) j
    rwa [Matrix.single_mul_apply_same, Matrix.zero_apply] at hzero
  · intro h Y hY
    rw [ring_jacobson_matrix, Ideal.mem_matrix] at hY
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun c _ => h c b _ (hY a c)

/-- **The left ideal generated by a scalar matrix is the matrix ideal of the generated left
ideal**: `Mₙ(R)·diag(x, …, x) = Mₙ(R x)`, because `(A · diag x)ᵢⱼ = Aᵢⱼ · x` entrywise. -/
theorem span_singleton_diagonal (x : R) :
    Ideal.span {(diagonal (fun _ : n => x))} = (Ideal.span {x}).matrix n := by
  ext M
  rw [Ideal.mem_span_singleton', Ideal.mem_matrix]
  constructor
  · rintro ⟨A, rfl⟩ i j
    rw [Matrix.mul_diagonal]
    exact Ideal.mem_span_singleton'.2 ⟨A i j, rfl⟩
  · intro h
    choose a ha using fun i j => Ideal.mem_span_singleton'.1 (h i j)
    exact ⟨Matrix.of a, by ext i j; rw [Matrix.mul_diagonal]; exact ha i j⟩

/-- **The left annihilator of a scalar matrix is the matrix ideal of the left annihilator.**
Stated in the form needed for the Frobenius generator: if `l.ann(x) = J(R)` then
`l.ann(diag(x, …, x)) = Mₙ(J(R)) = J(Mₙ(R))` (`ring_jacobson_matrix`). -/
theorem mul_diagonal_eq_zero_iff {x : R}
    (hann : ∀ a : R, a * x = 0 ↔ a ∈ Ring.jacobson R) (A : Matrix n n R) :
    A * diagonal (fun _ => x) = 0 ↔ A ∈ Ring.jacobson (Matrix n n R) := by
  rw [ring_jacobson_matrix, Ideal.mem_matrix]
  constructor
  · intro h i j
    refine (hann _).1 ?_
    have hzero := congrFun (congrFun h i) j
    rwa [Matrix.mul_diagonal, Matrix.zero_apply] at hzero
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.zero_apply]
    exact (hann _).2 (h i j)

end MatrixSocle

/-- **`MP_2` is TRUE for `P_18`**: a matrix ring over a Frobenius ring is Frobenius.
DART-unrecorded (`METAPROP_000002` has no record for `PROP_000018`).

The quasi-Frobenius conjunct is `MP_2_P_64` + `MP_2_P_80` (assembled directly rather than via
`MP_2_P_19`, which would serve equally well — see the note on the section docstring above).
For the socle conjunct, a Frobenius generator
`x` — `R x = soc(R)`, `l.ann(x) = J(R)` — is sent to the scalar matrix `diag(x, …, x)`, which is a
Frobenius generator of `Mₙ(R)` because both conditions are entrywise
(`MatrixSocle.span_singleton_diagonal` + `MatrixSocle.socle_matrix`, and
`MatrixSocle.mul_diagonal_eq_zero_iff`).  Equivalently, in multiplicity language, `R ↦ Mₙ(R)`
scales every multiplicity by `n` and so cannot break `mᵢ = m_{σ(i)}` for the Nakayama permutation
`σ`.  (Nakayama, *On Frobeniusean algebras II*, Ann. of Math. **42** (1941) 1–21; Lam, *Lectures on
Modules and Rings*, GTM **189**, §16; Nicholson–Yousif, *Quasi-Frobenius Rings*, CUP Tracts
**158**, §1.2 and Ch. 6.)

Together with DART's recorded `MP_1 = false` this forces `MP_8 P_18 = false` via
`MP_1_of_MP_2_and_MP_8`. -/
@[dart_metaproperty]
theorem MP_2_P_18 : MP_2.{u} P_18 := by
  dsimp [MP_2, P_18, RingProperty.left]
  intro R _ n hn hR
  have hnoeth : IsNoetherianRing R := hR.1.1
  have hinj : Module.Injective R R := hR.1.2
  refine ⟨⟨MP_2_P_64 n hn hnoeth, MP_2_P_80 n hn hinj⟩, ?_⟩
  have : IsSemiprimaryRing R := P19.isSemiprimaryRing_of_injective hnoeth hinj
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := IsSemiprimaryRing.isSemisimpleRing
  obtain ⟨x, hspan, hann⟩ := P18.exists_generator_of_socleEquiv hR.2
  refine P18.nonempty_socleEquiv_of_generator
    (x := Matrix.diagonal fun _ : Fin n => x) ?_ (fun A => ?_)
  · rw [MatrixSocle.span_singleton_diagonal, hspan, ← MatrixSocle.socle_matrix R (Fin n)]
  · exact MatrixSocle.mul_diagonal_eq_zero_iff hann A

end DartLean
