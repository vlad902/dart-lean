module

public import DartLean.Slop.Rings.R_210.Properties
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Divisibility.AtomicClosureWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

open Cardinal

namespace DartLean

namespace R_210

/-- The coefficient field `K` inside `R_210`, through `T`. -/
noncomputable def ofK (prm : R_210.Param.{u}) : prm.K →+* R_210 prm :=
  (ofT prm).comp ((R_210.coeHom prm).codRestrict (R_210.baseSubring prm) (R_210.coeHom_mem prm))

/-- `#T ≤ max ℵ₀ #K`: `T` is a subring of `Frac (K[X, Y, Z])`. -/
theorem mk_T_le (prm : R_210.Param.{u}) : #(R_210.T prm) ≤ max ℵ₀ #prm.K := by
  refine (mk_subtype_le _).trans ?_
  rw [IsFractionRing.cardinalMk (R := R_210.Poly prm)]
  exact CardFam.mk_mvPolynomial_le₀

end R_210

/-- **`RING_000210` has cardinality `max ℵ₀ #K`** (`DIM_000003`).  `T` lies in
`Frac (K[X, Y, Z])`, so `#T ≤ max ℵ₀ #K`, and the atomic closure `𝒜^∞(T)` is a countable union
of stages each of cardinality at most `max ℵ₀ #T` (`CardFam.mk_atomicClosure_le`).  Conversely `K`
embeds, and `R_210` is infinite, being a domain that is not local (`not_P_23_R_210`). -/
@[dart_ring_fact]
theorem R_210_card_eq (prm : R_210.Param.{u}) : Cardinal.mk (R_210 prm) = max ℵ₀ (#prm.K) := by
  have : Infinite (R_210 prm) :=
    CardFam.infinite_of_not_isLocalRing fun h => not_P_23_R_210 prm h
  refine CardFam.mk_eq_max_of_le (R_210.ofK prm) ?_
  exact (CardFam.mk_atomicClosure_le _).trans (max_le (le_max_left _ _) (R_210.mk_T_le prm))

/-- **`ringKrullDim R_210 = ⊤`** (`DIM_000001`): the primes `Q₀ ⊊ Q₁ ⊊ ⋯` of
`R_210` (pulled back along `A → K'[B₀, B₁, …]_{(B)}`, `Bₖ` in the image) form an infinite
strictly increasing chain. -/
@[dart_ring_fact]
theorem R_210_krullDim_eq (prm : R_210.Param.{u}) : ringClassicalKrullDim (R_210 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R_210.T prm)
  let := Ideal.Quotient.field m
  set χ : Roitman.Stage (R_210.T prm) 0 →+* (R_210.T prm ⧸ m) := Ideal.Quotient.mk m
  set r : Roitman.Stage (R_210.T prm) 0 := R_210.Zelt prm
  have hr0 : r ≠ 0 := R_210.Zelt_ne_zero prm
  have hru : ¬ IsUnit r := R_210.Zelt_not_isUnit prm
  let q : ℕ → PrimeSpectrum (R_210 prm) := fun k ↦
    ⟨R_210.Q χ r k, R_210.Q_isPrime χ r k⟩
  have hq : StrictMono q := strictMono_nat_of_lt_succ fun k ↦ R_210.Q_lt_succ χ hr0 hru k
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun N => ?_
  exact Order.le_krullDim_iff.mpr
    ⟨LTSeries.mk N (fun i : Fin (N + 1) => q i) fun i j hij => hq (show (i : ℕ) < j from hij), rfl⟩

/-- **`DIM_000005` for `RING_000210`: weak global dimension `∞`.**  `A = 𝒜^∞(T)` with `Z ∈ T` a
nonzero nonunit: in the first stage `U = X_{Z²}`, `V = Z² / U` satisfy `(U) : Z = (U, Z)`, which
persists to `A` (each step is free over the previous one on Laurent monomials), and `(U, Z, V) ≠ A`
makes `(U, Z)` non-flat; the colon loop `A ⧸ (U, Z) ≅ (U, Z) ⧸ (U)` then has infinite flat
dimension (`Roitman.weakGlobalDim_atomicClosure_eq_top`). -/
@[dart_ring_fact]
theorem R_210_weakGlobalDim_eq (prm : R_210.Param.{u}) : weakGlobalDim (R_210 prm) = ⊤ :=
  Roitman.weakGlobalDim_atomicClosure_eq_top (R_210.T prm) (R_210.Zelt_ne_zero prm)
    (R_210.Zelt_not_isUnit prm)

/-- **`DIM_000004` (left) for `RING_000210`: global dimension `∞`** (`wgd ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_210_globalDimension_eq (prm : R_210.Param.{u}) :
    globalDimension.{u} (R_210 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_210_weakGlobalDim_eq prm)

/-- **`DIM_000004` (right) for `RING_000210`**: `R_210` is commutative. -/
@[dart_ring_fact]
theorem R_210_globalDimension_op_eq (prm : R_210.Param.{u}) :
    globalDimension.{u} (R_210 prm)ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite (R_210 prm))]
  exact R_210_globalDimension_eq prm

end DartLean
