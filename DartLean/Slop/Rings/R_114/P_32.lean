module

public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.Rings.R_114.Filtration
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import DartLean.Slop.Framework.ZMod

@[expose] public section

namespace DartLean

namespace R_114T

/-! # `RING_000114` is semicommutative

Huh, Lee and Smoktunowicz, *Armendariz rings and semicommutative rings*, Comm. Algebra **30**
(2002) 751–761.  The argument, in the form used here:

* `A = ker ε` is nilpotent (`A⁴ = 0`), so any `u` with `ε u = 1` is a unit; if `u v = 0` and
  either factor has `ε = 1` the other is `0` and there is nothing to prove.
* Otherwise `u, v ∈ A`, and after subtracting `ε w` from `w` we may take `w ∈ A` too.  Writing
  each of `u, w, v` as `(linear) + (deep)` (`exists_decomp`), every term of `u w v` containing a
  deep factor lies in `A⁴ = 0`, so `u w v = Lc x · Lc z · Lc y` with `x, y, z` the linear
  coordinates.
* `u v = 0` forces `nut x y = 0` in the truncation `BB`.  Off the `a⊗b` block `nut x y i j` is
  just `xᵢ yⱼ`, so (unless `x` or `y` vanishes) `x` is supported on `a₀,a₁,a₂` and `y` on
  `b₀,b₁,b₂`; on that block the four surviving entries say the rank-one matrix `(xᵢ yⱼ)` is
  **Hankel**, and over `𝔽₂` the only such pairs are `(a₀, b₀)`, `(a₂, b₂)` and
  `(a₀+a₁+a₂, b₀+b₁+b₂)` — which are exactly the three cubic relators.
-/

/-- Over `𝔽₂` a rank-one `3×3` Hankel matrix is `0` or one of the three relator patterns. -/
theorem hankel_cases (x0 x1 x2 y0 y1 y2 : ZMod 2)
    (h1 : x1 * y0 + x0 * y1 = 0) (h2 : x1 * y1 + x0 * y2 = 0)
    (h3 : x2 * y0 + x0 * y2 = 0) (h4 : x2 * y1 + x1 * y2 = 0) :
    (x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∨ (y0 = 0 ∧ y1 = 0 ∧ y2 = 0) ∨
    (x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ y0 = 1 ∧ y1 = 0 ∧ y2 = 0) ∨
    (x0 = 0 ∧ x1 = 0 ∧ x2 = 1 ∧ y0 = 0 ∧ y1 = 0 ∧ y2 = 1) ∨
    (x0 = 1 ∧ x1 = 1 ∧ x2 = 1 ∧ y0 = 1 ∧ y1 = 1 ∧ y2 = 1) := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases x0 with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases x1 with rfl | rfl <;>
    rcases DartLean.SemiArtinianCompletion.zmod2_cases x2 with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases y0 with rfl | rfl <;>
    rcases DartLean.SemiArtinianCompletion.zmod2_cases y1 with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases y2 with rfl | rfl <;>
    revert h1 h2 h3 h4 <;> decide

theorem Lc_expand (x : Fin 7 → ZMod 2) :
    Lc x = x 0 • DartLean.R_114.W.gen 0 + x 1 • DartLean.R_114.W.gen 1 + x 2 • DartLean.R_114.W.gen 2 + x 3 • DartLean.R_114.W.gen 3 + x 4 • DartLean.R_114.W.gen 4 + x 5 • DartLean.R_114.W.gen 5
      + x 6 • DartLean.R_114.W.gen 6 := by
  rw [Lc, Fin.sum_univ_seven]

theorem Deep.eps {d : R_114} (hd : Deep d) : R_114.eps d = 0 := by
  rw [← lam_theta]; exact hd.1

/-- The combinatorial heart: if `nut x y = 0` then `Lc x · z · Lc y = 0` for every linear `z`. -/
theorem triple_zero_of_nut {x y : Fin 7 → ZMod 2} (h : ∀ i j, nut x y i j = 0)
    (z : Fin 7 → ZMod 2) : Lc x * Lc z * Lc y = 0 := by
  classical
  by_cases hx : ∀ i, x i = 0
  · have hL : Lc x = 0 := by
      rw [Lc]; exact Finset.sum_eq_zero fun i _ => by rw [hx i, zero_smul]
    rw [hL, zero_mul, zero_mul]
  by_cases hy : ∀ j, y j = 0
  · have hL : Lc y = 0 := by
      rw [Lc]; exact Finset.sum_eq_zero fun i _ => by rw [hy i, zero_smul]
    rw [hL, mul_zero]
  push Not at hx hy
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨j₀, hj₀⟩ := hy
  have hcol : ∀ (i j : Fin 7), (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 6) → x i * y j = 0 := by
    intro i j hj
    have hn := h i j
    rcases hj with rfl | rfl | rfl | rfl <;> simpa [nut] using hn
  have hrow : ∀ (i j : Fin 7), (i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) → x i * y j = 0 := by
    intro i j hi
    have hn := h i j
    rcases hi with rfl | rfl | rfl | rfl <;> simpa [nut] using hn
  have hyv : ∀ j : Fin 7, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 6) → y j = 0 := by
    intro j hj
    rcases mul_eq_zero.1 (hcol i₀ j hj) with h' | h'
    · exact absurd h' hi₀
    · exact h'
  have hxv : ∀ i : Fin 7, (i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) → x i = 0 := by
    intro i hi
    rcases mul_eq_zero.1 (hrow i j₀ hi) with h' | h'
    · exact h'
    · exact absurd h' hj₀
  have e1 : x 1 * y 3 + x 0 * y 4 = 0 := by simpa [nut] using h 1 3
  have e2 : x 1 * y 4 + x 0 * y 5 = 0 := by simpa [nut] using h 1 4
  have e3 : x 2 * y 3 + x 0 * y 5 = 0 := by simpa [nut] using h 2 3
  have e4 : x 2 * y 4 + x 1 * y 5 = 0 := by simpa [nut] using h 2 4
  have hLx : Lc x = x 0 • R_114.a 0 + x 1 • R_114.a 1 + x 2 • R_114.a 2 := by
    rw [Lc_expand, hxv 3 (by tauto), hxv 4 (by tauto), hxv 5 (by tauto), hxv 6 (by tauto)]
    simp [gen_zero, gen_one, gen_two]
  have hLy : Lc y = y 3 • R_114.b 0 + y 4 • R_114.b 1 + y 5 • R_114.b 2 := by
    rw [Lc_expand, hyv 0 (by tauto), hyv 1 (by tauto), hyv 2 (by tauto), hyv 6 (by tauto)]
    simp [gen_three, gen_four, gen_five]
  rcases hankel_cases (x 0) (x 1) (x 2) (y 3) (y 4) (y 5) e1 e2 e3 e4 with
    ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r, s, t, w⟩ | ⟨p, q, r, s, t, w⟩ | ⟨p, q, r, s, t, w⟩
  · rw [hLx, p, q, r]; simp
  · rw [hLy, p, q, r]; simp
  · rw [hLx, hLy, p, q, r, s, t, w]
    simp only [one_smul, zero_smul, add_zero]
    exact R_114.rel_a0rb0 (Lc z) (eps_Lc z)
  · rw [hLx, hLy, p, q, r, s, t, w]
    simp only [one_smul, zero_smul, zero_add, add_zero]
    exact R_114.rel_a2rb2 (Lc z) (eps_Lc z)
  · rw [hLx, hLy, p, q, r, s, t, w]
    simp only [one_smul]
    exact R_114.rel_asumrbsum (Lc z) (eps_Lc z)

theorem semicomm (u v : R_114) (huv : u * v = 0) (w : R_114) : u * w * v = 0 := by
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (R_114.eps u) with hu0 | hu1
  swap
  · obtain ⟨U, rfl⟩ := R_114.isUnit_of_eps_eq_one hu1
    have hv : v = 0 := by
      have h : ((U⁻¹ : R_114ˣ) : R_114) * ((U : R_114) * v) = 0 := by rw [huv, mul_zero]
      rwa [Units.inv_mul_cancel_left] at h
    rw [hv, mul_zero]
  rcases DartLean.SemiArtinianCompletion.zmod2_cases (R_114.eps v) with hv0 | hv1
  swap
  · obtain ⟨V, rfl⟩ := R_114.isUnit_of_eps_eq_one hv1
    have hu : u = 0 := by
      have h : u * (V : R_114) * ((V⁻¹ : R_114ˣ) : R_114) = 0 := by rw [huv, zero_mul]
      rwa [Units.mul_inv_cancel_right] at h
    rw [hu, zero_mul, zero_mul]
  -- both factors in the augmentation ideal
  set w' := w - algebraMap (ZMod 2) R_114 (R_114.eps w) with hw'def
  have hw'e : R_114.eps w' = 0 := by simp [hw'def]
  have hsplit : u * w * v = u * w' * v := by
    have hw : w = algebraMap (ZMod 2) R_114 (R_114.eps w) + w' := by rw [hw'def]; abel
    rw [hw, mul_add, add_mul]
    have hz : u * algebraMap (ZMod 2) R_114 (R_114.eps w) * v = 0 := by
      rw [← Algebra.commutes, mul_assoc, huv, mul_zero]
    rw [hz, zero_add]
  obtain ⟨lu, xu, du, hdu, heu⟩ := exists_decomp u
  obtain ⟨lv, xv, dv, hdv, hev⟩ := exists_decomp v
  obtain ⟨lw, xw, dw, hdw, hew⟩ := exists_decomp w'
  have hlu : lu = 0 := by
    have := congrArg R_114.eps heu
    rw [map_add, map_add, eps_Lc, hdu.eps, AlgHom.commutes, hu0] at this
    simpa using this.symm
  have hlv : lv = 0 := by
    have := congrArg R_114.eps hev
    rw [map_add, map_add, eps_Lc, hdv.eps, AlgHom.commutes, hv0] at this
    simpa using this.symm
  have hlw : lw = 0 := by
    have := congrArg R_114.eps hew
    rw [map_add, map_add, eps_Lc, hdw.eps, AlgHom.commutes, hw'e] at this
    simpa using this.symm
  rw [hlu, map_zero, zero_add] at heu
  rw [hlv, map_zero, zero_add] at hev
  rw [hlw, map_zero, zero_add] at hew
  -- reduce `u w' v` to the linear parts
  have s1 : u * w' * v = Lc xu * w' * v := by
    conv_lhs => rw [heu]
    rw [add_mul, add_mul, (hdu.2.2 w' v hw'e hv0).1, add_zero]
  have s2 : Lc xu * w' * v = Lc xu * Lc xw * v := by
    conv_lhs => rw [hew]
    rw [mul_add, add_mul, (hdw.2.2 (Lc xu) v (eps_Lc _) hv0).2.1, add_zero]
  have s3 : Lc xu * Lc xw * v = Lc xu * Lc xw * Lc xv := by
    conv_lhs => rw [hev]
    rw [mul_add, (hdv.2.2 (Lc xu) (Lc xw) (eps_Lc _) (eps_Lc _)).2.2, add_zero]
  -- the coordinates of `u` and `v`
  have hlamu : (theta u).lam = 0 := by rw [lam_theta, hu0]
  have hlamv : (theta v).lam = 0 := by rw [lam_theta, hv0]
  have hlinu : (theta u).lin = xu := by
    funext k
    rw [heu, map_add, BB.add_lin, Pi.add_apply, theta_Lc_lin, hdu.2.1 k, add_zero]
  have hlinv : (theta v).lin = xv := by
    funext k
    rw [hev, map_add, BB.add_lin, Pi.add_apply, theta_Lc_lin, hdv.2.1 k, add_zero]
  have hnut : ∀ i j, nut xu xv i j = 0 := by
    intro i j
    have h1 : theta u * theta v = 0 := by rw [← map_mul, huv, map_zero]
    have h2 := congrArg (fun b : BB => b.qd i j) h1
    simp only [BB.mul_qd, BB.zero_qd, Pi.zero_apply, hlamu, hlamv, hlinu, hlinv,
      zero_mul, zero_add] at h2
    exact h2
  rw [hsplit, s1, s2, s3]
  exact triple_zero_of_nut hnut xw

end R_114T

/-- **`PROP_000032` (semicommutative) is `true` for `RING_000114`** — Huh–Lee–Smoktunowicz. -/
@[dart_ring_property]
theorem P_32_R_114 : P_32 R_114 := fun u v huv w => R_114T.semicomm u v huv w

end DartLean
