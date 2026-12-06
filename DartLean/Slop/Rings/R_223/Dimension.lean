module

public import DartLean.Slop.Rings.R_223.P_94
public import DartLean.Slop.Rings.R_223.P_72
public import DartLean.Slop.Rings.R_222.Properties
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation

@[expose] public section

/-! # `R_223 = R_222⟦X⟧`: dimensions

* **Cardinality `𝔠`**: `#R_222⟦X⟧ = #R_222 ^ ℵ₀ = 𝔠 ^ ℵ₀ = 𝔠`.
* **Classical Krull dimension `⊤`**: reading `t ∈ R_223` as an upper triangular matrix over
  `ℚ⟦X⟧`, the diagonal `δ t = (t₀₀, t₁₁, …)` is a ring map `R_223 → ∏ₙ ℚ⟦X⟧` (the diagonal of a
  product of upper triangular matrices is the product of the diagonals).  Its image `S` is a
  commutative ring, and `R_223 ↠ S` gives `dim S ≤ dim R_223` (primes pull back along
  surjections).  On `S` the coordinatewise `X`-adic orders `n ↦ ord (sₙ)` behave like a family of
  valuations, and the elements `diag(X^{n^k})` (`k ≥ 1`; `X·1` for `k = 0`) lie in `S`, since
  every `X`-degree of `diag(X^{n^k})` has only finitely many nonzero rows.  The ultrafilter
  argument of `ringKrullDim_eq_top_of_orderValuation` (Henriksen's proof for entire functions)
  then gives an infinite strictly decreasing chain of primes in `S`, hence in `R_223`.
  Note that these primes do not contain `J(R_223) ∋ X`. -/

namespace DartLean

open PowerSeries R_223 R_222

namespace R_223.Dim

/-- The diagonal of `t ∈ R_223`, as a ring map to `∏ₙ ℚ⟦X⟧`. -/
noncomputable def diagHom : R_223 →+* (ℕ → ℚ⟦X⟧) where
  toFun t i := ent t i i
  map_one' := funext fun i => by rw [ent_one, ite_eq_left rfl]; rfl
  map_mul' t u := funext fun i => P72.ent_mul_diag t u i
  map_zero' := funext fun i => ent_zero i i
  map_add' t u := funext fun i => ent_add t u i i

theorem diagHom_apply (t : R_223) (i : ℕ) : diagHom t i = ent t i i := rfl

/-- The (commutative) image of the diagonal map. -/
noncomputable abbrev S := diagHom.range

/-- Order profile on `S`. -/
noncomputable def v (s : S) (n : ℕ) : ℕ∞ := ((s : ℕ → ℚ⟦X⟧) n).order

theorem exists_profile (k : ℕ) : ∃ s : S, ∀ n, v s n = ((n ^ k : ℕ) : ℕ∞) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⟨diagHom Xt, Xt, rfl⟩, fun n => ?_⟩
    have : diagHom Xt n = X := by
      rw [diagHom_apply, show Xt = Xt * 1 from (mul_one _).symm, ent_X_mul, ent_one, ite_eq_left rfl,
        mul_one]
    simp only [v, this, pow_zero, Nat.cast_one]
    exact order_X
  · let p : ℕ → ℚ⟦X⟧ := fun n => X ^ (n ^ k)
    have hp : ∀ d, ∃ m, ∀ i, m ≤ i → coeff d (p i) = 0 := fun d =>
      ⟨d + 1, fun i hi => by
        rw [coeff_X_pow, ite_eq_right]
        have : i ≤ i ^ k := Nat.le_self_pow (by omega) i
        omega⟩
    refine ⟨⟨diagHom (P94.diag p hp), _, rfl⟩, fun n => ?_⟩
    have : diagHom (P94.diag p hp) n = X ^ (n ^ k) := by
      rw [diagHom_apply, P94.ent_diag, ite_eq_left rfl]
    simp only [v, this]
    exact order_X_pow _

theorem ringKrullDim_S : ringKrullDim S = ⊤ :=
  ringKrullDim_eq_top_of_orderValuation v
    (fun n => by simp [v])
    (fun n => by simp [v])
    (fun x y n => by simp only [v, Subring.coe_mul, Pi.mul_apply]; exact order_mul _ _)
    (fun x y n => by simp only [v, Subring.coe_add, Pi.add_apply]; exact min_order_le_order_add _ _)
    exists_profile

end R_223.Dim

open R_223.Dim

/-- `DIM_000003` for `RING_000223`: `#R_222⟦X⟧ = 𝔠 ^ ℵ₀ = 𝔠`. -/
@[dart_ring_fact]
theorem R_223_card_eq : Cardinal.mk R_223 = Cardinal.continuum := by
  change Cardinal.mk (PowerSeries R_222) = _
  rw [CardFam.mk_powerSeries, R_222.mk_eq_continuum, Cardinal.continuum_power_aleph0]

/-- `DIM_000001` for `RING_000223`: infinite.  The diagonal map `R_223 ↠ S ⊆ ∏ₙ ℚ⟦X⟧` onto a
commutative ring of infinite Krull dimension (coordinatewise `X`-adic orders compared along a free
ultrafilter); primes of `S` pull back to a chain of primes of `R_223`. -/
@[dart_ring_fact]
theorem R_223_krullDim_eq : ringClassicalKrullDim R_223 = ⊤ := by
  refine eq_top_iff.mpr ?_
  have h := ringClassicalKrullDim_le_of_surjective (Dim.diagHom.rangeRestrict)
    Dim.diagHom.rangeRestrict_surjective
  rwa [ringClassicalKrullDim_eq_ringKrullDim, ringKrullDim_S] at h

end DartLean
