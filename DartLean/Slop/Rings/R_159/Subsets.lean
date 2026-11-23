module

public import DartLean.Slop.Rings.R_159.Properties
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_159.NormalForm
public import DartLean.Slop.Radicals.JacobsonKerNil
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the Grassmann algebra `⋀(V)`, `dim V = ℵ₀`: the augmentation ideal, i.e. the
elements with zero constant term. -/
@[dart_ring_fact]
theorem R_159_nilpotents_eq : nilpotents R_159 = {x | ε159 x = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have : ε159 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · exact isNilpotent_of_ε159_eq_zero

/-- **The Jacobson radical of the Grassmann algebra** `⋀(V)`, `dim V = ℵ₀`: the augmentation ideal
(the kernel of the constant-term map `ε159 : ⋀(V) → ℚ` is nil and `ℚ` is a field). -/
@[dart_ring_fact]
theorem R_159_jacobson_eq : Ring.jacobson R_159 = RingHom.ker ε159 :=
  jacobson_eq_ker_of_isNilpotent ε159 (fun q => ⟨algebraMap ℚ R_159 q, by simp ⟩)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le) fun x hx =>
      isNilpotent_of_ε159_eq_zero hx

theorem R_159_mem_units_iff (x : R_159) : x ∈ units R_159 ↔ ε159 x ≠ 0 :=
  have : IsLocalRing R_159 := P_23_R_159
  isUnit_iff_ne_zero_of_jacobson_le_ker ε159 fun x hx => by
    rw [R_159_jacobson_eq] at hx; exact hx

/-- `units R_159` as a set (`R_159_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_159_units_eq :
    (units R_159 : Set R_159) = {x : R_159 | ε159 x ≠ 0} :=
  Set.ext fun y => R_159_mem_units_iff (x := y)


/-! ### The singular ideals (`SUB_5`, `SUB_6`)

Both are the augmentation ideal.  For `ε x = 0` let `T` be the union of the monomials of `x`;
every monomial of `x` is a nonempty subset of `T`, so `E W · x = x · E W = 0` once `T ⊆ W`.  And
every nonzero `y` has a left (resp. right) multiple `E W` with `W ⊇ T`: pick a monomial `s₁` of
`y` minimal for `⊆`, and multiply by `E u`, `u = (T ∪ supp y) \ s₁`; only the `s₁`-term of `y`
survives. -/

/-- **`SUBSET_000010` for `RING_000159`**: the unique maximal left ideal (the nonunits) is the
Jacobson radical (`T_100031`), `R_159_jacobson_eq`. -/
@[dart_ring_fact]
theorem R_159_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_159 = RingHom.ker ε159 := by
  rw [← IsLocalRing.jacobson_eq_nonunitsIdeal]; exact R_159_jacobson_eq

end DartLean
