module

public import DartLean.Slop.EventuallyToeplitz.SterSSymbol
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace DartLean

namespace SterS

universe u v

/-! # A clean decomposition of the shift forces `A^h ≅ A^{h+1}`

J. Šter, *The clean property is not a Morita invariant*, J. Algebra **420** (2014) 15–38, §4–§6.
Šter shows that `S(A, F)` is not clean when `[A_A]` has nonzero order in `K₀(A)` by lifting the
symbol `X⁻¹` through Perera's unit-lifting theorem.  This file contains the elementary half of
that argument, which needs no `K`-theory:

* `toepL (X⁻¹)` is the forward shift `σ = shiftUp` (`toepL_xInvL`);
* if `toepS (X⁻¹) = e + u` with `e` idempotent and `u` a unit of `S(A, F)`, then there is a unit
  `U` of `M_ℕ(A)` agreeing with `σ` from some row on (`exists_isUnit_rowsVanish_sub_shiftUp`) —
  the symbol of `e` is `0` or `1`, and in the second case `u` is corrected by the Toeplitz unit
  of `(1 − X)⁻¹`;
* such a unit gives an isomorphism of right `A`-modules `A^h ≅ A^{h+1}`
  (`nonempty_linearEquiv_of_rowsVanish_sub_shiftUp`): with `Q` the projection onto the
  coordinates `≥ h + 1`, `Q ∘ U = Q ∘ σ`, and the common kernel is `U⁻¹(A^{h+1}) ≅ A^{h+1}` on
  one side and `σ⁻¹(A^{h+1}) = A^h` on the other.

Hence (`nonempty_linearEquiv_of_clean_xInvL`): **if `toepS (X⁻¹)` is clean in `S(A, F)` then
`A^h ≅ A^{h+1}` as right `A`-modules for some `h`.**
-/

variable {A : Type u} [Ring A] {F : Type v} [Field F] [Algebra F A]

/-! ### `X⁻¹` and the shift -/

/-- The Laurent monomial `X⁻¹`. -/
noncomputable def xInvL (F : Type v) [Field F] : LaurentSeries F := HahnSeries.single (-1 : ℤ) 1

/-- **`toepL (X⁻¹)` is the forward shift** `σ : eⱼ ↦ e_{j+1}`. -/
theorem toepL_xInvL : toepL A (xInvL F) = shiftUp := by
  refine ext_entry fun i j => ?_
  rw [entry_toepL, xInvL, HahnSeries.coeff_single, entry_def, e, shiftUp_single,
    Finsupp.single_apply]
  by_cases h : j + 1 = i
  · simp [h, show ((j : ℤ) - i) = -1 by omega]
  · simp [h, show ((j : ℤ) - i) ≠ -1 by omega]

/-! ### The Toeplitz unit of `(1 − X)⁻¹` -/

theorem isPS_ofPowerSeries' (b : PowerSeries F) : IsPS (HahnSeries.ofPowerSeries ℤ F b) := by
  intro n hn
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

/-- `(1 − X)⁻¹ = ∑ Xᵏ`. -/
noncomputable def geomL (F : Type v) [Field F] : LaurentSeries F :=
  HahnSeries.ofPowerSeries ℤ F (PowerSeries.invUnitsSub 1)

/-- `1 − X`. -/
noncomputable def oneSubXL (F : Type v) [Field F] : LaurentSeries F :=
  HahnSeries.ofPowerSeries ℤ F (PowerSeries.C (1 : F) - PowerSeries.X)

theorem isPS_geomL : IsPS (geomL F) := isPS_ofPowerSeries' _

theorem isPS_oneSubXL : IsPS (oneSubXL F) := isPS_ofPowerSeries' _

theorem geomL_mul_oneSubXL : geomL F * oneSubXL F = 1 := by
  rw [geomL, oneSubXL, ← map_mul]
  have h := PowerSeries.invUnitsSub_mul_sub (1 : Fˣ)
  rw [Units.val_one] at h
  rw [h, map_one]

theorem xInvL_mul_oneSubXL : xInvL F * oneSubXL F = xInvL F - 1 := by
  rw [oneSubXL, map_sub, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, map_one,
    mul_sub, mul_one, xInvL, HahnSeries.single_mul_single, one_mul]
  norm_num

theorem xInvL_sub_one_mul_geomL : (xInvL F - 1) * geomL F = xInvL F := by
  rw [← xInvL_mul_oneSubXL, mul_assoc, mul_comm (oneSubXL F), geomL_mul_oneSubXL, mul_one]

theorem isUnit_toepS_geomL : IsUnit (toepS (A := A) (geomL F)) := by
  have h1 : toepS (A := A) (geomL F) * toepS (oneSubXL F) = 1 := by
    rw [← toepS_mul_of_isPS isPS_geomL, geomL_mul_oneSubXL, toepS_one]
  have h2 : toepS (A := A) (oneSubXL F) * toepS (geomL F) = 1 := by
    rw [← toepS_mul_of_isPS isPS_oneSubXL, mul_comm, geomL_mul_oneSubXL, toepS_one]
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

/-! ### From a clean decomposition of `toepS (X⁻¹)` to a unit that is eventually the shift -/

theorem exists_isUnit_rowsVanish_sub_shiftUp [Nontrivial A] {e u : ↥(sub A F)}
    (he : IsIdempotentElem e) (hu : IsUnit u) (hsum : toepS (xInvL F) = e + u) :
    ∃ U : E A, IsUnit U ∧ ∃ n, RowsVanish n (U - shiftUp) := by
  -- the symbol of a unit `u'` with `symbol u' = X⁻¹` does the job
  have key : ∀ u' : ↥(sub A F), IsUnit u' → symbol A F u' = xInvL F →
      ∃ U : E A, IsUnit U ∧ ∃ n, RowsVanish n (U - shiftUp) := by
    intro u' hu' hsym
    have h0 : symbol A F (u' - toepS (xInvL F)) = 0 := by
      rw [map_sub, hsym, symbol_toepS, sub_self]
    obtain ⟨n, hn⟩ := (symbol_eq_zero_iff _).1 h0
    refine ⟨u', hu'.map (sub A F).subtype, n, ?_⟩
    have : ((u' - toepS (xInvL F) : ↥(sub A F)) : E A) = (u' : E A) - shiftUp := by
      rw [← toepL_xInvL (A := A) (F := F)]
      rfl
    rwa [this] at hn
  have hse : symbol A F e = 0 ∨ symbol A F e = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.1 (he.map (symbol A F))
  have hsu : symbol A F u = xInvL F - symbol A F e := by
    rw [eq_sub_iff_add_eq, add_comm, ← map_add, ← hsum, symbol_toepS]
  rcases hse with h | h
  · exact key u hu (by rw [hsu, h, sub_zero])
  · refine key (u * toepS (geomL F)) (hu.mul isUnit_toepS_geomL) ?_
    rw [map_mul, hsu, h, symbol_toepS, xInvL_sub_one_mul_geomL]

/-! ### The coordinate submodules `A^m ⊆ A^{(ℕ)}` -/

/-- The columns supported on the first `m` coordinates, a copy of `A^m`. -/
def lowSub (A : Type u) [Ring A] (m : ℕ) : Submodule Aᵐᵒᵖ (W A) where
  carrier := {w | ∀ i, m ≤ i → w i = 0}
  add_mem' {w w'} hw hw' i hi := by
    rw [Finsupp.add_apply, hw i hi, hw' i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c w hw i hi := by
    rw [Finsupp.smul_apply, hw i hi, smul_zero]

theorem mem_lowSub {m : ℕ} {w : W A} : w ∈ lowSub A m ↔ ∀ i, m ≤ i → w i = 0 := Iff.rfl

/-- The inverse of `lowEquiv`: extend by zero. -/
noncomputable def lowOfFun (m : ℕ) (x : Fin m → A) : W A :=
  Finsupp.onFinset (Finset.range m) (fun k => if h : k < m then x ⟨k, h⟩ else 0)
    (fun k hk => by
      rw [Finset.mem_range]
      by_contra hc
      exact hk (by simp [hc]))

theorem lowOfFun_apply (m : ℕ) (x : Fin m → A) (k : ℕ) :
    lowOfFun m x k = if h : k < m then x ⟨k, h⟩ else 0 := by
  rw [lowOfFun, Finsupp.onFinset_apply]

theorem lowOfFun_mem (m : ℕ) (x : Fin m → A) : lowOfFun m x ∈ lowSub A m := fun i hi => by
  rw [lowOfFun_apply]
  simp [show ¬ i < m by omega]

/-- `lowSub A m ≅ A^m` as right `A`-modules. -/
noncomputable def lowEquiv (A : Type u) [Ring A] (m : ℕ) : lowSub A m ≃ₗ[Aᵐᵒᵖ] (Fin m → A) where
  toFun w i := (w : W A) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨lowOfFun m x, lowOfFun_mem m x⟩
  left_inv w := by
    refine Subtype.ext (Finsupp.ext fun k => ?_)
    change lowOfFun m (fun i : Fin m => (w : W A) i) k = (w : W A) k
    rw [lowOfFun_apply]
    by_cases hk : k < m
    · simp [hk]
    · simp [hk, w.property k (by omega)]
  right_inv x := by
    funext i
    change lowOfFun m x (i : ℕ) = x i
    simp [lowOfFun_apply, i.isLt]

/-! ### A unit that is eventually the shift -/

/-- **The module count.**  If a unit `U` of `M_ℕ(A)` agrees with the forward shift `σ` in all rows
`≥ h + 1`, then `U` maps `A^h` onto `A^{h+1}`, so `A^h ≅ A^{h+1}` as right `A`-modules. -/
theorem nonempty_linearEquiv_of_rowsVanish_sub_shiftUp {U : E A} (hU : IsUnit U) {h : ℕ}
    (hrows : RowsVanish (h + 1) (U - shiftUp)) :
    Nonempty ((Fin h → A) ≃ₗ[Aᵐᵒᵖ] (Fin (h + 1) → A)) := by
  have hbij : Function.Bijective U := (Module.End.isUnit_iff U).1 hU
  let eU : W A ≃ₗ[Aᵐᵒᵖ] W A := LinearEquiv.ofBijective U hbij
  have hUσ : ∀ v : W A, ∀ i, h + 1 ≤ i → U v i = (shiftUp : E A) v i := fun v i hi => by
    have := hrows v i hi
    rwa [LinearMap.sub_apply, Finsupp.sub_apply, sub_eq_zero] at this
  have hmap : (lowSub A h).map (eU : W A →ₗ[Aᵐᵒᵖ] W A) = lowSub A (h + 1) := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩ i hi
      change U v i = 0
      rw [hUσ v i hi]
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [shiftUp_apply]
      exact hv k (by omega)
    · intro hw
      refine ⟨eU.symm w, fun k hk => ?_, eU.apply_symm_apply w⟩
      have h1 : U (eU.symm w) = w := eU.apply_symm_apply w
      rw [← shiftUp_apply (A := A), ← hUσ _ _ (by omega), h1]
      exact hw _ (by omega)
  exact ⟨(lowEquiv A h).symm.trans ((LinearEquiv.ofSubmodules eU _ _ hmap).trans
    (lowEquiv A (h + 1)))⟩

/-- **If `X⁻¹` has a clean lift in `S(A, F)`, then `A^h ≅ A^{h+1}` as right `A`-modules** for some
`h`. -/
theorem nonempty_linearEquiv_of_clean_xInvL [Nontrivial A] {e u : ↥(sub A F)}
    (he : IsIdempotentElem e) (hu : IsUnit u) (hsum : toepS (xInvL F) = e + u) :
    ∃ h : ℕ, Nonempty ((Fin h → A) ≃ₗ[Aᵐᵒᵖ] (Fin (h + 1) → A)) := by
  obtain ⟨U, hU, n, hn⟩ := exists_isUnit_rowsVanish_sub_shiftUp he hu hsum
  exact ⟨n, nonempty_linearEquiv_of_rowsVanish_sub_shiftUp hU (hn.mono (Nat.le_succ n))⟩

end SterS

end DartLean
