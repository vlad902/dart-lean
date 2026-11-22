module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.WeakGlobalDimLocalValuation
public import DartLean.Slop.Dimension.KrullDimZero
public import DartLean.Slop.Rings.R_103.Localizations

@[expose] public section

/-! # The Krull dimension of `RING_000103` is `1`

Hochster's ring `R = ℚ[M]` has Krull dimension (`DIM_000001`, *"the supremum of lengths of chains
of prime ideals in the ring"*) exactly `1`.

## Why

The classification in `DartLean/Slop/Rings/R_103/Localizations.lean` computes every localization
of `R` at a prime: it is either `ℚ` or a localization of `ℚ[X]` at a prime.  Hence every
localization has dimension `≤ 1`, i.e. every maximal ideal has height `≤ 1`, i.e.
`ringKrullDim R ≤ 1`.

Concretely, `Spec R` looks like this.  For a prime `𝔭`, the set `P = {x | t_x ∈ 𝔭}` is a downward
closed subset of `ℚ` (a cut), because `t_x t_y = t_x` for `x < y`.

* If the cut is at an **irrational** place, or is all of `ℚ`, or is empty, then `𝔭` is a maximal
  ideal with `R/𝔭 = ℚ` and `R_𝔭 = ℚ`: an isolated point of `Spec R`.
* If the cut is at a **rational** `c`, then `𝔭` contains `ker Ψ_c` and the primes above `ker Ψ_c`
  are exactly the primes of `ℚ[X]`: one generic point `ker Ψ_c` and its closed points.

So the components of `Spec R` are a copy of `Spec ℚ[X]` for each rational `c` together with the
isolated points above; distinct rational cuts give **incomparable** primes (for `c < y < c'`,
`t_y - 1 ∈ ker Ψ_c` while `t_y ∈ 𝔭'` for every prime `𝔭'` with cut `c'`, so a containment either
way would put `1` in a prime).  Chains therefore never exceed length `1`.

## What is proved here

* `R_103_krullDim_eq : ringKrullDim R_103 = 1`;
* `R_103_krullDim_eq` / `..._mop_eq`, the same statement in the repo's
  `ringClassicalKrullDim` packaging used for the other rings' Krull dimensions, on both sides;
* `R_103_ringKrullDim_ne_top`.
-/

namespace DartLean

section

namespace R_103

open Polynomial R_103.Reduced R_103

/-- The generic point of the level-`0` component: `ker Ψ₀`. -/
noncomputable def p0 : Ideal (MonoidAlgebra ℚ M_103) :=
  Ideal.comap ((Psi 0 : MonoidAlgebra ℚ M_103 →ₐ[ℚ] ℚ[X]) :
    MonoidAlgebra ℚ M_103 →+* ℚ[X]) ⊥

/-- A closed point of the level-`0` component: `Ψ₀⁻¹ (X)`. -/
noncomputable def p1 : Ideal (MonoidAlgebra ℚ M_103) :=
  Ideal.comap ((Psi 0 : MonoidAlgebra ℚ M_103 →ₐ[ℚ] ℚ[X]) :
    MonoidAlgebra ℚ M_103 →+* ℚ[X]) (Ideal.span {X})

instance : p0.IsPrime := by
  have : (⊥ : Ideal ℚ[X]).IsPrime := Ideal.isPrime_bot
  exact Ideal.IsPrime.comap _

instance : p1.IsPrime := by
  have : (Ideal.span {(X : ℚ[X])}).IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  exact Ideal.IsPrime.comap _

theorem p0_lt_p1 : p0 < p1 := by
  refine lt_of_le_of_ne (Ideal.comap_mono bot_le) ?_
  intro heq
  have hmem : t 0 ∈ p1 := by
    change Psi 0 (t 0) ∈ Ideal.span {(X : ℚ[X])}
    rw [Psi_t_self]
    exact Ideal.mem_span_singleton_self _
  have hmem0 : t 0 ∈ p0 := heq ▸ hmem
  have : Psi 0 (t 0) = 0 := by
    have := hmem0
    change Psi 0 (t 0) ∈ (⊥ : Ideal ℚ[X]) at this
    simpa using this
  rw [Psi_t_self] at this
  exact Polynomial.X_ne_zero this

theorem one_le_ringKrullDim : (1 : WithBot ℕ∞) ≤ ringKrullDim (MonoidAlgebra ℚ M_103) := by
  have h1 : (1 : ℕ∞) ≤ p1.height :=
    le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime p0_lt_p1)
  calc (1 : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ ((p1.height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h1
    _ ≤ ringKrullDim (MonoidAlgebra ℚ M_103) :=
        Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

theorem ringKrullDim_le_one : ringKrullDim (MonoidAlgebra ℚ M_103) ≤ 1 := by
  refine (ringKrullDim_le_iff_isMaximal_height_le 1).mpr fun m hm => ?_
  have : m.IsPrime := hm.isPrime
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact R_103.ringKrullDim_localization_le_one m

end R_103

end

open Cardinal

/-- DART records cardinality `ℵ₀`. -/
@[dart_ring_fact]
theorem R_103_card_eq : #R_103 = ℵ₀ := Cardinal.mk_eq_aleph0 R_103

/-- **DART's `DIM_000001` for `RING_000103` is wrong**: the classical Krull dimension of
Hochster's ring is `1`, not `∞`.  See the module docstring above for the shape of `Spec R_103`. -/
@[dart_ring_fact]
theorem R_103_krullDim_eq : ringClassicalKrullDim R_103 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  unfold R_103
  exact le_antisymm R_103.ringKrullDim_le_one R_103.one_le_ringKrullDim

/-- The right-hand cell: `ringClassicalKrullDim` is left/right symmetric. -/
@[dart_ring_fact]
theorem R_103_krullDim_op_eq : ringClassicalKrullDim R_103ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]
  exact R_103_krullDim_eq

/-- Explicit refutation of DART's recorded value `DIM_000001 = ∞` for `RING_000103`. -/
theorem R_103_ringKrullDim_ne_top : ringKrullDim R_103 ≠ ⊤ := by
  rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_103_krullDim_eq)]
  decide

/-- **`DIM_000005` for `RING_000103`: weak global dimension `1`.**  Every localization of
Hochster's ring at a prime is a valuation domain (`R_103.isDomain_localization`,
`R_103.ideal_total_localization`), so `w.gl.dim ≤ 1`
(`weakGlobalDim_le_one_of_localization_valuation`); it is not `0` because a von Neumann regular
ring has Krull dimension `0`, while `R_103` has Krull dimension `1`. -/
@[dart_ring_fact]
theorem R_103_weakGlobalDim_eq : weakGlobalDim R_103 = 1 := by
  refine weakGlobalDim_eq_one R_103 ?_ fun h0 => ?_
  · exact weakGlobalDim_le_one_of_localization_valuation
      (fun P _ => R_103.isDomain_localization P)
      (fun P _ => R_103.ideal_total_localization P)
  · have h := ringKrullDim_eq_zero_of_isVonNeumannRegular
      ((weakGlobalDim_eq_zero_iff R_103).mp h0)
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_103_krullDim_eq)] at h
    exact one_ne_zero h

end DartLean
