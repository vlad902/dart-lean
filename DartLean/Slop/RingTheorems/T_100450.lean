module

public import DartLean.Slop.Injectivity.PInjectiveSingular
public import DartLean.Slop.RingTheorems.T_90

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100450` — a P-injective ring has singular ideal = Jacobson radical (same side)

All four are `symmetric: true`: DaRT's mirroring rewrites only side codes, not subset type numbers,
so `symmetric: false` on a left row would assert "right P-injective ⟹ *left* singular ideal = J",
which is not what is proved (cf. `T_100037`).

**Citation.** W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*, Cambridge Tracts in
Mathematics 158, Cambridge University Press (2003) (DaRT `PUB_000034`), **Theorem 5.14, p. 100**:
*"If `R` is a right P-injective ring then `J = Z_r`."* The left-handed reading is
`singularIdeal_eq_jacobson_of_pInjective` (`DartLean/Slop/Injectivity/PInjectiveSingular.lean`); the right-
handed one is that lemma applied to `Rᵐᵒᵖ`.

**Strengthening.** T_100450 was proposed with *self-injective* (`PROP_000080`) as the hypothesis
(Utumi's theorem, T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Theorem (13.1)). The rule
proved and recorded here assumes only *principally* injective (`PROP_000095`) on the same side,
which DaRT's `LOG_000090` already derives from self-injective; the self-injective form is the
corollary `T_100450_of_P_80_left`/`_right`. Each theorem is an equation of the two sets, which
covers both DaRT rows at once.

**Side convention.** `P_95.left R` is P-injectivity of `R` as a left module over itself and
`singularIdeal R` is the left singular ideal `{x | l(x) essential}` (`SUBSET_000006`); the right
singular ideal (`SUBSET_000005`) is `singularIdeal Rᵐᵒᵖ`, a subset of `Rᵐᵒᵖ`, seen in `R` as
`op ⁻¹' singularIdeal Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- **T_100450, left side.** In a left P-injective ring the Jacobson radical is the left singular
ideal. -/
@[dart_ring_theorem]
theorem T_100450 : P_95.left R → (Ring.jacobson R : Set R) = singularIdeal R :=
  fun h => (singularIdeal_eq_jacobson_of_pInjective h).symm

/-- **T_100450, right side (the mirror row).** In a right P-injective ring the Jacobson radical is the
right singular ideal `singularIdeal Rᵐᵒᵖ`, seen in `R`. -/
theorem T_100450_right (h : P_95.right R) :
    (Ring.jacobson R : Set R) = op ⁻¹' (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) := by
  rw [singularIdeal_eq_jacobson_of_pInjective (R := Rᵐᵒᵖ) h]
  ext x
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.symm

/-- T_100450 as originally proposed (Utumi): left self-injective. -/
theorem T_100450_of_P_80_left (h : P_80.left R) :
    (Ring.jacobson R : Set R) = singularIdeal R :=
  T_100450 (T_90_mirror h)

/-- T_100450 as originally proposed (Utumi): right self-injective. -/
theorem T_100450_of_P_80_right (h : P_80.right R) :
    (Ring.jacobson R : Set R) = op ⁻¹' (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) :=
  T_100450_right (T_90 h)

end DartLean
