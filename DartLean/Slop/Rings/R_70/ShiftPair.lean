module

public import DartLean.Slop.Rings.R_70.Def

@[expose] public section

namespace DartLean

/-! # `PROP_000041` (Dedekind finite) fails for `RING_000070`

DART records `has_on_left = false` for the symmetric property `PROP_000041` on `RING_000070`.

Bergman/Šter's ring is the subring of `CF_ℕ(ℚ)` of eventually-Toeplitz matrices, and it contains
*both* shift operators: `shiftUp : eⱼ ↦ e_{j+1}` is Toeplitz from row `0` on (its matrix is the
constant subdiagonal), and `shiftDown : e_{j+1} ↦ eⱼ`, `e₀ ↦ e₀` is Toeplitz from row `1` on
(the `(0,0)` entry is the only place the superdiagonal pattern is broken).  Since
`shiftDown * shiftUp = 1` (`shiftDown_mul_shiftUp`, proved in `Def.lean`) while
`shiftUp * shiftDown` kills nothing and sends `e₀ ↦ e₁`, the ring is not Dedekind finite.

This proof does **not** use `R_70_jacobson_eq`. -/

open Finsupp

universe u

variable {F : Type u} [Field F]

/-- `shiftUp` is Toeplitz from row `0`: its `(i,j)` entry is `[i = j+1]`, so
`a_{i+1,j+1} = [i+1 = j+2] = [i = j+1] = a_{i,j}`. -/
theorem toeplitz_70_shiftUp : Toeplitz_70 (shiftUp : E_70 F) := by
  have hentry : ∀ i j : ℕ, entry_70 (shiftUp : E_70 F) i j = if j + 1 = i then 1 else 0 := by
    intro i j
    simp [entry_70, e_70, Finsupp.single_apply]
  refine ⟨0, fun i j _ => ?_⟩
  rw [hentry, hentry]
  by_cases h : j + 1 = i
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun hc : j + 1 + 1 = i + 1 => h (by omega))]

/-- `shiftDown` is Toeplitz from row `1`: its `(i,j)` entry is `[j.pred = i]`, which is the
superdiagonal pattern except at `(0,0)`; from row `1` on the recursion holds. -/
theorem toeplitz_70_shiftDown : Toeplitz_70 (shiftDown : E_70 F) := by
  have hentry : ∀ i j : ℕ, entry_70 (shiftDown : E_70 F) i j = if j.pred = i then 1 else 0 := by
    intro i j
    simp [entry_70, e_70, Finsupp.single_apply]
  refine ⟨1, fun i j hi => ?_⟩
  rw [hentry, hentry]
  match j with
  | 0 => simp only [Nat.pred_zero, Nat.pred_succ]; rw [ite_eq_right (by omega : ¬ (0 = i + 1)), ite_eq_right (by omega : ¬ (0 = i))]
  | (j + 1) => simp only [Nat.pred_succ]; congr 1; simp only [eq_iff_iff]; omega

/-- `shiftUp` as an element of Bergman's ring over `F`. -/
noncomputable def u_70 (F : Type u) [Field F] : ↥(R_70sub F) :=
  ⟨shiftUp, toeplitz_70_shiftUp⟩

/-- `shiftDown` as an element of Bergman's ring over `F`. -/
noncomputable def v_70 (F : Type u) [Field F] : ↥(R_70sub F) :=
  ⟨shiftDown, toeplitz_70_shiftDown⟩

theorem v_mul_u_70 : v_70 F * u_70 F = 1 := Subtype.ext shiftDown_mul_shiftUp

theorem u_mul_v_70 : u_70 F * v_70 F ≠ 1 := by
  intro h
  have h' : (shiftUp : E_70 F) * shiftDown = (1 : E_70 F) := congrArg Subtype.val h
  have hz : entry_70 ((shiftUp : E_70 F) * shiftDown) 1 0 = entry_70 (1 : E_70 F) 1 0 := by
    rw [h']
  rw [entry_70_one] at hz
  have hone : entry_70 ((shiftUp : E_70 F) * shiftDown) 1 0 = (1 : F) := by
    change (shiftUp : E_70 F) (shiftDown (e_70 0)) 1 = 1
    rw [e_70, shiftDown_single, Nat.pred_zero, shiftUp_single, Finsupp.single_eq_same]
  rw [hone] at hz
  exact one_ne_zero hz

/-- **Bergman's ring over any field is not Dedekind finite**: the two shifts witness
`vu = 1 ≠ uv`. -/
theorem not_isDedekindFiniteMonoid_R_70sub :
    ¬ IsDedekindFiniteMonoid ↥(R_70sub F) := fun _h =>
  u_mul_v_70 (mul_eq_one_comm.mp (v_mul_u_70 (F := F)))

end DartLean
