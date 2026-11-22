module

public import DartLean.Slop.Rings.R_181.P_33
public import DartLean.Slop.Rings.R_181.Nilpotent
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

namespace DartLean

open BlockDoubling

/-! # The Jacobson radical of `RING_000181`

`J(⟶lim T_{2^n}(ℚ))` is exactly the set of **nilpotent** elements, i.e. the strictly upper
triangular part of the tower.

* `⊇` is `P_33_R_181` (`R_181` is an NI ring) plus `1 + y·a` being a unit for `a` nilpotent.
* `⊆` uses the diagonal ring hom `utDiag`.  If `A ∈ T_{2^n}(ℚ)` has a nonzero diagonal entry
  `A_{ii} = d`, then multiplying by the diagonal matrix `d⁻¹E_{ii}` produces `1 - D A`, whose
  `(i,i)` entry is `0`; and an element of the limit represented by a matrix with a vanishing
  diagonal entry is never a unit, because the doubling map **duplicates the diagonal**
  (`diag_dblUT`) and `utDiag` is a ring hom. -/

namespace R_181

theorem ι_triHom (n m : ℕ) (h : n ≤ m) (A : Tri n) : ι m (triHom n m h A) = ι n A :=
  DirectLimit.mk_apply n m A h

theorem exists_level_ge (a : R_181) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∃ A : Tri m, a = ι m A := by
  obtain ⟨k, A, rfl⟩ := exists_ι a
  exact ⟨max n k, le_max_left _ _,
    triHom k (max n k) (le_max_right _ _) A, (ι_triHom _ _ _ A).symm⟩

/-- **Every nilpotent element of `R_181` is in the radical.** -/
theorem mem_jacobson_of_isNilpotent {a : R_181} (ha : IsNilpotent a) :
    a ∈ Ring.jacobson R_181 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  exact IsNilpotent.isUnit_one_add (P_33_R_181.2.1 a y ha)

/-- Doubling duplicates the diagonal. -/
theorem diag_dblUT (n : ℕ) (A : Tri n) (i : I n) (k : Fin 2) :
    ((dblUT n A : Tri (n + 1)) : Mat (n + 1)) (i, k) (i, k) = (A : Mat n) i i := by
  change dbl n (A : Mat n) (i, k) (i, k) = _
  rw [dbl_apply, ite_eq_left rfl]

theorem triHom_succ (n m : ℕ) (h : n ≤ m) (A : Tri n) :
    triHom n (m + 1) (h.trans (Nat.le_succ m)) A = dblUT m (triHom n m h A) := by
  change (tower dblUT n (m + 1) _) A = _
  rw [tower_succ dblUT n m h]
  rfl

/-- Every diagonal entry survives, at some index, all the way up the tower. -/
theorem exists_diag_eq (n m : ℕ) (h : n ≤ m) (A : Tri n) (i : I n) :
    ∃ j : I m, ((triHom n m h A : Tri m) : Mat m) j j = (A : Mat n) i i := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨i, by rw [show triHom n n le_rfl A = A by rw [triHom, tower_self]; rfl]⟩
  | succ m hm ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨(j, 0), by rw [triHom_succ n m hm, diag_dblUT, hj]⟩

/-- A unit of the limit is represented by a matrix with nowhere-vanishing diagonal. -/
theorem diag_ne_zero_of_isUnit {n : ℕ} {C : Tri n} (h : IsUnit (ι n C)) (i : I n) :
    (C : Mat n) i i ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨m, hm, D, hD⟩ := exists_level_ge (↑u⁻¹ : R_181) n
  have h1 : ι m (triHom n m hm C * D) = ι m 1 := by
    rw [map_mul, ι_triHom, ← hD, ← hu, map_one]
    exact u.mul_inv
  have h2 : triHom n m hm C * D = 1 := ι_injective m h1
  obtain ⟨j, hj⟩ := exists_diag_eq n m hm C i
  have h4 : utDiag m (triHom n m hm C) * utDiag m D = 1 := by
    rw [← map_mul, h2, map_one]
  have h3 : ((triHom n m hm C : Tri m) : Mat m) j j * ((D : Tri m) : Mat m) j j = 1 := by
    have h5 := congrFun h4 j
    simpa using h5
  rw [hj] at h3
  intro hc
  rw [hc, zero_mul] at h3
  exact zero_ne_one h3

/-- The diagonal matrix with a single entry `c` at `i`, as an upper triangular matrix. -/
noncomputable def diagUnitTri (n : ℕ) (i : I n) (c : ℚ) : Tri n :=
  ⟨fun p q => if p = i ∧ q = i then c else 0, by
    intro p q hqp
    by_contra hc
    have : p = i ∧ q = i := by
      by_contra hpq
      exact hc (ite_eq_right hpq)
    rw [this.1, this.2] at hqp
    exact absurd hqp (lt_irrefl _)⟩

/-- **The radical is contained in the nilpotent part**: an element of the radical is represented
by a matrix with vanishing diagonal. -/
theorem utDiag_eq_zero_of_mem_jacobson {n : ℕ} {A : Tri n}
    (h : ι n A ∈ Ring.jacobson R_181) : utDiag n A = 0 := by
  funext i
  change (A : Mat n) i i = 0
  by_contra hne
  set d : ℚ := (A : Mat n) i i with hd
  set D : Tri n := diagUnitTri n i (-d⁻¹) with hD
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at h
  have hu : IsUnit (ι n (1 + D * A)) := by
    have := h (ι n D)
    rwa [← map_mul, ← map_one (ι n), ← map_add] at this
  have hDdiag : utDiag n D i = -d⁻¹ := by
    change (if i = i ∧ i = i then (-d⁻¹) else 0) = -d⁻¹
    rw [ite_eq_left ⟨rfl, rfl⟩]
  have hAdiag : utDiag n A i = d := rfl
  have hdiag : ((1 + D * A : Tri n) : Mat n) i i = 0 := by
    have hprod : utDiag n (1 + D * A) = utDiag n 1 + utDiag n D * utDiag n A := by
      rw [map_add, map_mul]
    have h6 := congrFun hprod i
    simp only [Pi.add_apply, Pi.mul_apply, map_one, Pi.one_apply] at h6
    have h7 : utDiag n (1 + D * A) i = 0 := by
      rw [h6, hDdiag, hAdiag, neg_mul, inv_mul_cancel₀ hne, add_neg_cancel]
    exact h7
  exact diag_ne_zero_of_isUnit hu i hdiag

/-- **`J(R_181)` is exactly the set of nilpotent elements.** -/
theorem mem_jacobson_iff_isNilpotent (a : R_181) :
    a ∈ Ring.jacobson R_181 ↔ IsNilpotent a := by
  refine ⟨fun h => ?_, mem_jacobson_of_isNilpotent⟩
  obtain ⟨n, A, rfl⟩ := exists_ι a
  exact (isNilpotent_ι_iff n A).mpr
    (isNilpotent_of_utDiag_eq_zero (utDiag_eq_zero_of_mem_jacobson h))

end R_181

/-- `Ring.jacobson R_181` as a set: the nilpotent elements (`R_181.mem_jacobson_iff_isNilpotent`). -/
@[dart_ring_fact]
theorem R_181_jacobson_eq : (Ring.jacobson R_181 : Set R_181) = {a : R_181 | IsNilpotent a} :=
  Set.ext R_181.mem_jacobson_iff_isNilpotent

end DartLean
