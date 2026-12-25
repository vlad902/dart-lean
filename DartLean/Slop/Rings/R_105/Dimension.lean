module

public import DartLean.Slop.Rings.R_105.Def
public import DartLean.Slop.Framework.CardinalityTools
public import Mathlib.CategoryTheory.Category.Init
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

/-! # Dimensions of `R_105 = Ẑ = ∏_p ℤ_p` -/

namespace DartLean

section

/-- **`#R_105 = 𝔠`** (DART `DIM_000003`): a countably infinite product of copies of rings of
cardinality `𝔠`. -/
@[dart_ring_fact]
theorem R_105_card_eq : Cardinal.mk R_105 = Cardinal.continuum :=
  mk_pi_eq_continuum (ι := Nat.Primes) (fun p : Nat.Primes => PadicInt (p : ℕ))
    (fun p => (mk_padicInt (p : ℕ)).le)

end

section

/-!
## `R_105 = Ẑ = ∏_p ℤ_p`: the Osofsky data for `gl.dim`

`x = (p)_p` is a non-zero-divisor and `Ẑ / xẐ = ∏_p 𝔽_p` carries the Boolean family of coordinate
indicators, whose singletons avoid `xẐ`.  `GlobalDim.lean` turns this into
`gl.dim Ẑ = alephIndex 𝔠 + 2` (`R_105_globalDimension_eq`).
-/

namespace R_105

/-- The non-zero-divisor `x = (p)_p`. -/
noncomputable def xp : R_105 := fun p ↦ ((p : ℕ) : ℤ_[(p : ℕ)])

theorem xp_mem : xp ∈ nonZeroDivisors R_105 := by
  refine mem_nonZeroDivisors_iff_right.mpr fun a ha ↦ funext fun p ↦ ?_
  have h := congrFun ha p
  change a p * ((p : ℕ) : ℤ_[(p : ℕ)]) = 0 at h
  exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr p.property.ne_zero)

/-- An enumeration of infinitely many primes. -/
noncomputable def φ : ℕ ↪ Nat.Primes := Infinite.natEmbedding Nat.Primes

/-- The Boolean family: indicators of sets of primes. -/
noncomputable def ind (T : Set ℕ) : R_105 := by
  classical
  exact fun p ↦ if p ∈ φ '' T then 1 else 0

theorem ind_apply (T : Set ℕ) (p : Nat.Primes) [Decidable (p ∈ φ '' T)] :
    ind T p = if p ∈ φ '' T then 1 else 0 := by
  unfold ind; congr

theorem ind_inter (S T : Set ℕ) : ind (S ∩ T) = ind S * ind T := by
  classical
  funext p
  change ind (S ∩ T) p = ind S p * ind T p
  rw [ind_apply, ind_apply, ind_apply, Set.image_inter φ.injective]
  by_cases hS : p ∈ φ '' S <;> by_cases hT : p ∈ φ '' T <;> simp [hS, hT]

theorem ind_empty : ind ∅ = 0 := by
  classical
  funext p
  change ind ∅ p = 0
  rw [ind_apply]
  simp

theorem ind_singleton_notMem (i : ℕ) : ind {i} ∉ Ideal.span {xp} := by
  classical
  intro h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp h
  have h1 := congrFun ha (φ i)
  change a (φ i) * (((φ i : ℕ)) : ℤ_[((φ i : ℕ))]) = ind {i} (φ i) at h1
  have hm : φ i ∈ φ '' {i} := ⟨i, rfl, rfl⟩
  rw [ind_apply, ite_eq_left_of_eq_true _ _ (eq_true hm)] at h1
  exact PadicInt.p_nonunit (p := (φ i : ℕ)) (IsUnit.of_mul_eq_one_right _ h1)

end R_105

end

end DartLean
