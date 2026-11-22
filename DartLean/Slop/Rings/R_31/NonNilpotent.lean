module

public import DartLean.Slop.Rings.R_31.BergmanBumpGenerator
public import DartLean.Slop.Rings.R_31.Basis

@[expose] public section

namespace DartLean

universe u

/-! # Non-nilpotent basis elements of `RING_000031` with value at `p` arbitrarily high

Chatters–Hajarnavis, *Rings with Chain Conditions*, Research Notes in Mathematics **44**, Pitman
(1980), Example 1.36, **p. 30**, open the primitivity argument with

> Because `G` is dense in `W` there exists `g ∈ G` such that `p < g(p) < g(p + ½) ≤ p + ½`.  Thus
> `g ∈ T*` and `gⁿ(p) ≤ p + ½` for each positive integer `n`.  Therefore `g` is not a nilpotent
> element of `R`.

An element `v ∈ T` with `vᵐ ∈ T` for every `m` is exactly a **non-nilpotent** basis element of
`R`: `basisElem v ^ m = basisElem (vᵐ) ≠ 0`.  This file produces such elements with `valP v`
arbitrarily close to `p + 1`, which is what the Jacobson-radical computation needs, and it does so
**without any density statement**: the explicit generator
`bump x = x + (1 + cos 2πx)/7` of `DartLean/Slop/Rings/R_31/BergmanBumpGenerator.lean` satisfies
`bump x ≥ x` with fixed points exactly `ℤ + ½`, its rational conjugates `bumpAt q` have fixed
points `ℤ + ½ + q` (a dense set), and iterating one of them pushes `p` up towards — but never
past — the fixed point just above `p`.
-/

namespace R_31

open AnalyticTrans

/-- **Non-nilpotent elements of `T` with value at `p` above any prescribed bound `a < p + 1`.**

Pick a rational `r` with `z = ½ + r` strictly between `max a p` and `p + 1`; then `z` is a fixed
point of `w = bumpAt r`, and `w` moves every point of `(z - 1, z) ∋ p` strictly up.  The orbit
`wⁿ(p)` is a strictly increasing sequence inside `(p, z)` converging to `z`, so some `wⁿ(p)`
exceeds `a`; that `wⁿ` is the required `v`, and all of its powers stay below `z < p + 1`. -/
theorem exists_nonnilpotent_mem_T (prm : Param.{u}) {a : ℝ} (ha : a < prm.p + 1) :
    ∃ v : S prm, (∀ m : ℕ, v ^ m ∈ T prm) ∧ a < valP v ∧
      StrictMono (fun m : ℕ => valP (v ^ m)) := by
  classical
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, max a prm.p - 1 / 2 < (r : ℝ) ∧ (r : ℝ) < prm.p + 1 - 1 / 2 := by
    refine exists_rat_btwn ?_
    have h1 : max a prm.p < prm.p + 1 := max_lt ha (by linarith)
    linarith
  set z : ℝ := 1 / 2 + (r : ℝ) with hz
  have hza : a < z := by
    have : a ≤ max a prm.p := le_max_left _ _
    rw [hz]; linarith
  have hzp : prm.p < z := by
    have : prm.p ≤ max a prm.p := le_max_right _ _
    rw [hz]; linarith
  have hzp1 : z < prm.p + 1 := by rw [hz]; linarith
  set w : AnalyticTrans := bumpAt r with hw
  have hfix : w z = z := bumpAt_fixed r
  have hmove : ∀ x, z - 1 < x → x < z → x < w x := fun x h1 h2 =>
    lt_bumpAt_of_mem_Ioo (by rw [← hz]; linarith) (by rw [← hz]; linarith)
  have hp1 : z - 1 < prm.p := by linarith
  obtain ⟨n, hn⟩ := exists_pow_apply_gt hfix hmove hp1 hzp (a := max a prm.p) (by
    exact max_lt hza hzp)
  have hmono : StrictMono (fun m : ℕ => (w ^ m) prm.p) := pow_apply_strictMono hfix hmove hp1 hzp
  -- `v = wⁿ`, an element of `S`
  have hvG : (w ^ n) ∈ BergmanG := pow_mem (bumpAt_mem_bergmanG r) n
  have hvp : prm.p ≤ (w ^ n) prm.p := le_of_lt (lt_of_le_of_lt (le_max_right a prm.p) hn)
  refine ⟨⟨w ^ n, mem_S_of hvp hvG⟩, ?_, ?_, ?_⟩
  · -- every power stays inside `T`
    intro m
    refine mem_T_iff_valP.2 ?_
    have hcoe : ((⟨w ^ n, mem_S_of hvp hvG⟩ ^ m : S prm) : AnalyticTrans) = w ^ (n * m) := by
      rw [SubmonoidClass.coe_pow, pow_mul]
    have : valP ((⟨w ^ n, mem_S_of hvp hvG⟩ : S prm) ^ m) = (w ^ (n * m)) prm.p := by
      rw [valP_def, hcoe]
    rw [this]
    exact lt_trans (pow_apply_lt hfix hzp (n * m)) hzp1
  · exact lt_of_le_of_lt (le_max_left a prm.p) hn
  · -- `n ≥ 1`, so `m ↦ w^(n*m) p` is strictly monotone
    have hn0 : n ≠ 0 := by
      intro h
      rw [h, pow_zero] at hn
      exact absurd (lt_of_le_of_lt (le_max_right a prm.p) hn) (by simp)
    have hfun : ∀ m : ℕ, valP ((⟨w ^ n, mem_S_of hvp hvG⟩ : S prm) ^ m) = (w ^ (n * m)) prm.p := by
      intro m
      rw [valP_def, SubmonoidClass.coe_pow, pow_mul]
    intro i j hij
    change valP ((⟨w ^ n, mem_S_of hvp hvG⟩ : S prm) ^ i)
      < valP ((⟨w ^ n, mem_S_of hvp hvG⟩ : S prm) ^ j)
    rw [hfun i, hfun j]
    exact hmono ((Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hn0)).2 hij)

end R_31

end DartLean
