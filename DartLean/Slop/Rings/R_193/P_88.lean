module

public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.Rings.R_193.Def
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000193 = Int(ℤ)` satisfies ACC on principal ideals (`PROP_000088`)

`Int(ℤ)` is **not** Noetherian (`P_64.lean`) and not a UFD, but it does satisfy ACCP.  The reason
is a two-step measure.

Suppose `g = f · c` with `c` a nonzero non-unit (`DvdNotUnit f g`).

* **Degrees.** `deg g = deg f + deg c ≥ deg f`, with equality only when `c` is a constant.
* **Constants.** The constants of `Int(ℤ)` are exactly `ℤ` (`R_193_isUnit_iff` pins the units down
  to `±1`), so a constant non-unit `c ≠ 0` is an integer `a` with `|a| ≥ 2`.
* **Values.** For such a `c`, `g(z) = a · f(z)` for every `z : ℤ`, so the integer
  `ν_d(f) = Σ_{z=0}^{d} |f(z)|` satisfies `ν_d(g) = |a| · ν_d(f) ≥ 2 ν_d(f)`.  And `ν_d(f) > 0`
  when `deg f = d` and `f ≠ 0`, because a nonzero polynomial of degree `d` cannot vanish at the
  `d+1` distinct points `0, 1, …, d`.

So `f ↦ (deg f, ν_{deg f}(f))` strictly increases along `DvdNotUnit`, lexicographically, giving
`WfDvdMonoid Int(ℤ)`; `Ideal.setOfPred_isPrincipal_wellFoundedOn_gt` converts that into
`P_88`'s `WellFoundedGT` on the principal ideals.

(The measure is *not* bounded on any fixed degree: `Int(ℤ)` is genuinely non-Noetherian.  ACCP is
strictly weaker.) -/

namespace R_193

/-- `ν_d(f) = Σ_{z=0}^{d} |f(z)|`, a natural number because `f` is integer-valued. -/
noncomputable def nu (d : ℕ) (f : R_193) : ℕ :=
  ∑ z ∈ Finset.range (d + 1), (evalInt (z : ℤ) f).natAbs

theorem nu_pos {d : ℕ} {f : R_193} (hf : f ≠ 0) (hd : (f : Polynomial ℚ).natDegree = d) :
    0 < nu d f := by
  by_contra hcon
  have hzero : ∀ z ∈ Finset.range (d + 1), (evalInt (z : ℤ) f).natAbs = 0 := by
    intro z hz
    have := Nat.eq_zero_of_le_zero (le_of_not_gt hcon)
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := fun z : ℕ => (evalInt (z : ℤ) f).natAbs)
        (fun _ _ => Nat.zero_le _) hz).trans_eq this)
  have heval : ∀ i : Fin (d + 1), (f : Polynomial ℚ).eval ((i : ℕ) : ℚ) = 0 := by
    intro i
    have hz := hzero (i : ℕ) (Finset.mem_range.mpr i.isLt)
    have h0 : evalInt ((i : ℕ) : ℤ) f = 0 := Int.natAbs_eq_zero.mp hz
    have := evalInt_apply ((i : ℕ) : ℤ) f
    rw [h0] at this
    simpa using this.symm
  have hinj : Function.Injective (fun i : Fin (d + 1) => ((i : ℕ) : ℚ)) := by
    intro a b hab
    have hab' : ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) := hab
    have : (a : ℕ) = (b : ℕ) := by exact_mod_cast hab'
    exact Fin.ext this
  have : (f : Polynomial ℚ) = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj heval
      (by simp [hd])
  exact hf (Subtype.ext this)

/-- The measure: `⊤` at `0`, and `(deg f, ν_{deg f} f)` otherwise. -/
noncomputable def meas (f : R_193) : WithTop (ℕ ×ₗ ℕ) :=
  if f = 0 then ⊤
  else ((toLex ((f : Polynomial ℚ).natDegree, nu (f : Polynomial ℚ).natDegree f) : ℕ ×ₗ ℕ) :
    WithTop (ℕ ×ₗ ℕ))

theorem meas_ne_top {f : R_193} (hf : f ≠ 0) : meas f ≠ ⊤ := by
  simp [meas, hf]

/-- A nonzero non-unit of `Int(ℤ)` of degree `0` is an integer of absolute value `≥ 2`. -/
theorem two_le_natAbs_of_constant {c : R_193} (hc0 : c ≠ 0) (hcu : ¬ IsUnit c)
    (hdeg : (c : Polynomial ℚ).natDegree = 0) : 2 ≤ (evalInt 0 c).natAbs := by
  set a : ℤ := evalInt 0 c with ha
  have hCa : (c : Polynomial ℚ) = C ((a : ℚ)) := by
    have h1 : (c : Polynomial ℚ) = C ((c : Polynomial ℚ).coeff 0) :=
      (Polynomial.eq_C_of_natDegree_eq_zero hdeg)
    rw [h1]
    congr 1
    have := evalInt_apply 0 c
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [ha]
  by_contra hlt
  have : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  rcases this with h | h | h
  · exact hc0 (Subtype.ext (by rw [hCa, h]; simp))
  · exact hcu (by
      have : c = 1 := Subtype.ext (by rw [hCa, h]; simp)
      rw [this]; exact isUnit_one)
  · exact hcu (by
      have : c = -1 := Subtype.ext (by rw [hCa, h]; push_cast; simp)
      rw [this]; exact (isUnit_one (M := R_193)).neg)

theorem meas_lt_of_dvdNotUnit {f g : R_193} (h : DvdNotUnit f g) : meas f < meas g := by
  obtain ⟨hf0, c, hcu, rfl⟩ := h
  by_cases hg0 : f * c = 0
  · have : meas (f * c) = ⊤ := by simp [meas, hg0]
    rw [this]
    exact lt_of_le_of_ne le_top (meas_ne_top hf0)
  have hc0 : c ≠ 0 := by rintro rfl; exact hg0 (by ring)
  have hfQ : (f : Polynomial ℚ) ≠ 0 := fun h => hf0 (Subtype.ext h)
  have hcQ : (c : Polynomial ℚ) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcoe : ((f * c : R_193) : Polynomial ℚ) = (f : Polynomial ℚ) * (c : Polynomial ℚ) := rfl
  have hdeg : ((f * c : R_193) : Polynomial ℚ).natDegree
      = (f : Polynomial ℚ).natDegree + (c : Polynomial ℚ).natDegree := by
    rw [hcoe, Polynomial.natDegree_mul hfQ hcQ]
  rw [meas, meas, ite_eq_right hf0, ite_eq_right hg0]
  rcases Nat.eq_zero_or_pos (c : Polynomial ℚ).natDegree with hdc | hdc
  · -- constant case: same degree, `ν` grows by a factor `≥ 2`
    have hdeq : ((f * c : R_193) : Polynomial ℚ).natDegree = (f : Polynomial ℚ).natDegree := by
      rw [hdeg, hdc]
      omega
    set d := (f : Polynomial ℚ).natDegree with hd
    have ha := two_le_natAbs_of_constant hc0 hcu hdc
    have hnu : nu d (f * c) = (evalInt 0 c).natAbs * nu d f := by
      rw [nu, nu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hev : evalInt (z : ℤ) (f * c) = evalInt (z : ℤ) f * evalInt (z : ℤ) c := map_mul _ _ _
      have hcz : evalInt (z : ℤ) c = evalInt 0 c := by
        have h1 := evalInt_apply (z : ℤ) c
        have h2 := evalInt_apply 0 c
        have hC : (c : Polynomial ℚ) = C (((evalInt 0 c : ℤ)) : ℚ) := by
          have h3 : (c : Polynomial ℚ) = C ((c : Polynomial ℚ).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hdc
          rw [h3]; congr 1
          rw [Polynomial.coeff_zero_eq_eval_zero]
          simp
        rw [hC] at h1
        simp only [eval_C] at h1
        exact_mod_cast h1
      rw [hev, hcz, Int.natAbs_mul, mul_comm]
    rw [hdeq, hnu]
    refine WithTop.coe_lt_coe.mpr ?_
    refine Prod.Lex.right _ ?_
    have hpos := nu_pos hf0 hd.symm
    calc nu d f = 1 * nu d f := (one_mul _).symm
      _ < (evalInt 0 c).natAbs * nu d f := by
          exact (Nat.mul_lt_mul_right hpos).mpr (by omega)
  · refine WithTop.coe_lt_coe.mpr (Prod.Lex.left _ _ ?_)
    rw [hdeg]
    omega

end R_193

open R_193 in
/-- **`Int(ℤ)` is a `WfDvdMonoid`**: the ascending chain condition on principal ideals. -/
instance R_193_wfDvdMonoid : WfDvdMonoid R_193 :=
  RelHomClass.wellFounded
    (⟨meas, fun {_ _} h => meas_lt_of_dvdNotUnit h⟩ : DvdNotUnit →r ((· < ·) : WithTop (ℕ ×ₗ ℕ) → _ → Prop))
    wellFounded_lt

/-- `RING_000193 = Int(ℤ)` **has** `PROP_000088` (ACC on principal ideals), on the left. -/
@[dart_ring_property]
theorem P_88_left_R_193 : P_88.left R_193 := Ideal.setOfPred_isPrincipal_wellFoundedOn_gt

/-- `RING_000193 = Int(ℤ)` **has** `PROP_000088` (ACC on principal ideals), on the right. -/
@[dart_ring_property]
theorem P_88_right_R_193 : P_88.right R_193 :=
  have hcomm : IsMulCommutative R_193 := inferInstance
  RingProperty.right_of_isMulCommutative hcomm P_88_left_R_193

end DartLean
