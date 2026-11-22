module

public import DartLean.Slop.Rings.R_190.Def

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-! # DART `RING_000191`: `M₂(R_190)`, a non-strongly-π-regular matrix ring

Sources: L. H. Rowen, *Examples of semiperfect rings*, Israel J. Math. **65** (1989) 273–283,
Example 2.4 (`CITE_000637`), corrected in F. Cedó and L. H. Rowen, *Addendum to "Examples of
semiperfect rings"*, Israel J. Math. **107** (1998) 343–348 (`CITE_000664`).

`R_190` is local with locally nilpotent Jacobson radical, hence strongly π-regular
(`PROP_000045`); `M₂(R_190)` is not.  So strong π-regularity is not a Morita invariant.  DART's
directly-input facts for this ring are `PROP_000022` (nil radical, **true**), `PROP_000025`
(semiperfect, **true**) and `PROP_000045` (strongly π-regular, **false**); the two recorded
subsets (left and right socle `{0}`) are derived entries.

The witness for the failure is a `2 × 2` matrix over `R_190` built from the images of `A`, `B` and
the negative powers of `X`, for which the chain `Mⁿ M₂(R_190)` never stabilises; the exponents
`n_k = 2ᵏ + 2` in `P_190` are what make the radical of `R_190` locally nilpotent *with unbounded
index*, which is exactly the room the matrix ring needs.  The witness is Cedó–Rowen's
`r = !![x, a; b, 0]`; see `P_45.lean` in this directory for the full formalization. -/

/-- `R_191` is indexed by `R_190`'s parameters. -/
abbrev R_191.Param := R_190.Param

/-- DART `RING_000191`: `M₂(R_190)`.  Like `R_190`, a family over DaRT's free basis choice
`R_190.Param`; every fact is proved for every member. -/
@[implicit_reducible]
noncomputable def R_191 (prm : R_191.Param) : Type := Matrix (Fin 2) (Fin 2) (R_190 prm)

noncomputable instance : Ring (R_191 prm) :=
  inferInstanceAs (Ring (Matrix (Fin 2) (Fin 2) (R_190 prm)))

instance : Nontrivial (R_191 prm) :=
  inferInstanceAs (Nontrivial (Matrix (Fin 2) (Fin 2) (R_190 prm)))

/-- The matrix unit `e₀₁`. -/
noncomputable def R_191_e01 (prm : R_190.Param) : (R_191 prm) := !![0, 1; 0, 0]

/-- The diagonal idempotent `e₀₀`, a non-central idempotent. -/
noncomputable def R_191_e00 (prm : R_190.Param) : (R_191 prm) := !![1, 0; 0, 0]

theorem R_191_e01_sq (prm : R_190.Param) : R_191_e01 prm * R_191_e01 prm = 0 := by
  change (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (R_190 prm)) * !![0, 1; 0, 0]
      = (0 : Matrix (Fin 2) (Fin 2) (R_190 prm))
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem R_191_not_forall_mul_comm (prm : R_190.Param) : ¬ ∀ p q : (R_191 prm), p * q = q * p := by
  intro h
  have h01 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) (R_190 prm)) * !![0, 1; 0, 0]
      = !![0, 1; 0, 0] * !![1, 0; 0, 0] := h (R_191_e00 prm) (R_191_e01 prm)
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two] at h01
  have := congrFun (congrFun h01 0) 1
  simp at this

attribute [dart_ring] R_191

end DartLean
