module

public import DartLean.RingMetaProperty

/-! # `Matrix (Fin 2) (Fin 2) R` is noncommutative

`Matrix (Fin 2) (Fin 2) R` is non-commutative; `not_MP_1`/`not_MP_2` for commutative-only
properties.
-/

@[expose] public section

universe u

namespace DartLean

/-- `Matrix (Fin 2) (Fin 2) R` is never multiplicatively commutative once `R` is nontrivial: the
matrix units `E₁₂` and `E₂₁` don't commute (`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`, using `1 ≠ 0` in
`R`). This is the single obstruction behind every "commutative-only property fails `MP_1`/`MP_2`"
result below: a commutative-only `P` forces `IsMulCommutative R` on any ring it holds of, and
`P (Matrix (Fin n) (Fin n) R)` for `n ≥ 2` (which `MP_2`, and `MP_1` via `IsMoritaEquivalent.matrix`,
would have to produce) can never satisfy that. -/
theorem not_isMulCommutative_matrix_two {R : Type u} [Ring R] [Nontrivial R] :
    ¬ IsMulCommutative (Matrix (Fin 2) (Fin 2) R) := by
  intro h
  have hcomm := h.is_comm.comm (Matrix.single (0 : Fin 2) 1 (1 : R)) (Matrix.single 1 0 (1 : R))
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at hcomm
  have := congrFun (congrFun hcomm 0) 0
  simp at this

/-- If a `RingProperty` `P` forces multiplicative commutativity on every ring it holds of (as
every commutative-only property built via `RingProperty.ofCommRingProperty`/`ofFieldProperty`
does, by projecting the `IsMulCommutative`/`IsField` witness), then `P` fails `MP_2`: a witness
ring `R` with `P.left R` shows `Matrix (Fin 2) (Fin 2) R` can't have the property, since it's
never commutative once `R` is nontrivial. -/
theorem not_MP_2_of_forces_mulComm {P : RingProperty}
    (hcomm : ∀ {R : Type u} [Ring R], P.left R → IsMulCommutative R)
    {R : Type u} [Ring R] [Nontrivial R] (hR : P.left R) : ¬ MP_2 P := by
  intro h2
  dsimp [MP_2] at h2
  exact not_isMulCommutative_matrix_two (R := R) (hcomm (h2 2 (by norm_num) hR))

/-- Same obstruction for `MP_1`: `R` is Morita equivalent to `Matrix (Fin 2) (Fin 2) R`
(`IsMoritaEquivalent.matrix`), so `MP_1` would again have to produce a commutative
`Matrix (Fin 2) (Fin 2) R`, impossible once `R` is nontrivial. -/
theorem not_MP_1_of_forces_mulComm {P : RingProperty}
    (hcomm : ∀ {R : Type u} [Ring R], P.left R → IsMulCommutative R)
    {R : Type u} [Ring R] [Nontrivial R] (hR : P.left R) : ¬ MP_1 P := by
  intro h1
  dsimp [MP_1] at h1
  exact not_isMulCommutative_matrix_two (R := R) (hcomm (h1 (IsMoritaEquivalent.matrix R ℤ) hR))

/-- **`MP_2` for a property that forces `IsField`** — the `ofFieldProperty` companion of
`not_MP_2_of_forces_mulComm`, saving each field property from re-deriving commutativity from its
`IsField` witness.  Mirrors `MP_4_of_isField`/`MP_10_of_isField`. -/
theorem not_MP_2_of_isField {P : RingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.left R → IsField R)
    {R : Type u} [Ring R] [Nontrivial R] (hR : P.left R) : ¬ MP_2 P :=
  not_MP_2_of_forces_mulComm
    (fun h => by let _ := (hfield h).toField; exact CommMagma.to_isCommutative) hR

/-- **`MP_1` for a property that forces `IsField`** — the `ofFieldProperty` companion of
`not_MP_1_of_forces_mulComm`. -/
theorem not_MP_1_of_isField {P : RingProperty}
    (hfield : ∀ {R : Type u} [Ring R], P.left R → IsField R)
    {R : Type u} [Ring R] [Nontrivial R] (hR : P.left R) : ¬ MP_1 P :=
  not_MP_1_of_forces_mulComm
    (fun h => by let _ := (hfield h).toField; exact CommMagma.to_isCommutative) hR

/- **How to use this for a commutative-only `P_<n>`** (built via `ofCommRingProperty` or
`ofFieldProperty`): `hcomm` is free — `fun h => h.choose` for `ofCommRingProperty`
(`P.left R` unfolds to `∃ _ : IsMulCommutative R, pred R`), or
`fun h => h.choose.toIsField.mul_comm` / `IsField`'s own commutativity for `ofFieldProperty`.
The remaining work is a **universe-polymorphic** witness ring `R` with `P.left R`:

```
@[dart_metaproperty]
theorem not_MP_1_P_131 : ¬ MP_1 P_131.toRingProperty :=
  not_MP_1_of_forces_mulComm (fun h => h.choose) catenary_int   -- catenary_int : P_131.left IntWitness.{u}
```

**Do not** pass a concrete witness like `ℤ` (fixed at `Type 0`) directly — since `P_<n>` and
`MP_1`/`MP_2` are themselves universe-polymorphic (`Type u`), a theorem statement `¬ MP_1 P_<n>`
generalizes its own `u` into a *rigid* parameter before the proof runs, so a `Type 0`-fixed term
can't unify with it (`Application type mismatch: ... Type 0 ... expected Type u_1`). Instead use
a `ULift.{u}`-wrapped witness, exactly like `IntWitness : Type u := ULift.{u} ℤ`
(`DartLean/Slop/Rings/R_1/ULift.lean`) or `BooleanWitness`
(`DartLean/Slop/Rings/R_57/ULift.lean`) elsewhere in this repo, and transport the concrete fact
along `ULift.ringEquiv : ULift R ≃+* R` via `P.well_defined`. -/

end DartLean
