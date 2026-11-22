module

public import DartLean.Slop.Annihilators.McCoyTools
public import DartLean.Slop.Rings.R_113.NormalForm

@[expose] public section

namespace DartLean

namespace R_113

open Polynomial Coord

/-! # `RING_000113` is left McCoy but not right McCoy

Nielsen, *Semi-commutativity and the McCoy condition*, Claims 7 and 8.  Both halves are
computations in the coordinate algebra `Coord` (`NormalForm.lean`).

The **left** half: `b₀ · v = 0` for every `v` in the augmentation ideal (`gen4_mul`), so if every
coefficient of `g` has `f₀ = 0` we may take `r = b₀`.  Otherwise some `g_k` has `f₀ = 1`; then
`Q` (a ring map onto the domain `F₂[x]`) does not kill `g`, so it kills `f`, and after that the
leading-coefficient lemma `McCoy.coeff_vanish` — applied once per coordinate, with
`χ = C ∘ f₀` — kills every coordinate of every `f_i`, contradicting `f ≠ 0`.

The **right** half is Nielsen's pair `F = a₀ + a₁x + a₂x² + a₃x³`, `G = b₀ + b₁x`: `F G = 0` is
literally the first row of relators, and `a₂ r = 0` forces `r = 0` (`gen2_mul_eq_zero`), so the
coefficients of `F` have no common nonzero right annihilator. -/

/-! ### The two ring homomorphisms `f₀` and `Q` -/

/-- `f₀ : Coord → F₂`, the augmentation. -/
def f0Hom : Coord →+* ZMod 2 where
  toFun := Coord.f0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `Q : Coord → F₂[x]`, a ring homomorphism onto a domain. -/
noncomputable def qqHom : Coord →+* Polynomial (ZMod 2) where
  toFun := Coord.qq
  map_one' := qq_one
  map_mul' := qq_mul
  map_zero' := qq_zero
  map_add' := qq_add

/-- `χ = C ∘ f₀ : Coord → F₂[x]`. -/
noncomputable def chiHom : Coord →+* Polynomial (ZMod 2) := (Polynomial.C : ZMod 2 →+* _).comp f0Hom

@[simp] theorem chiHom_apply (u : Coord) : chiHom u = C u.f0 := rfl
@[simp] theorem qqHom_apply (u : Coord) : qqHom u = qq u := rfl

/-- The additive coordinate maps. -/
def gH : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.g
  map_zero' := rfl
  map_add' _ _ := rfl
def f1H : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.f1
  map_zero' := rfl
  map_add' _ _ := rfl
def f2H : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.f2
  map_zero' := rfl
  map_add' _ _ := rfl
def hH : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.h
  map_zero' := rfl
  map_add' _ _ := rfl
def n0H : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.n0
  map_zero' := rfl
  map_add' _ _ := rfl
def n1H : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.n1
  map_zero' := rfl
  map_add' _ _ := rfl
def n3H : Coord →+ Polynomial (ZMod 2) where
  toFun := Coord.n3
  map_zero' := rfl
  map_add' _ _ := rfl
noncomputable def s0H : Coord →+ Polynomial (ZMod 2) where
  toFun u := C u.s0
  map_zero' := by simp
  map_add' _ _ := by simp

/-! ### `b₀` annihilates the augmentation ideal -/

theorem gen4_ne_zero : gen 4 ≠ (0 : Coord) := by
  intro h
  have := congrArg Coord.n0 h
  simp [gen] at this

theorem gen4_mul (v : Coord) (hv : v.f0 = 0) : gen 4 * v = 0 := by
  refine eq_zero_of_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [gen, qq, tau, r0, hv]

/-! ### `a₂` is a left non-zero-divisor -/

theorem gen2_mul_eq_zero {c : Coord} (h : gen 2 * c = 0) : c = 0 := by
  have hq : qq (gen 2) = X := by simp [gen, qq]
  have g2g : (gen 2).g = 0 := by simp [gen]
  have g2f1 : (gen 2).f1 = 0 := by simp [gen]
  have g2h : (gen 2).h = 0 := by simp [gen]
  have g2f2 : (gen 2).f2 = 1 := by simp [gen]
  have g2n0 : (gen 2).n0 = 0 := by simp [gen]
  have g2n1 : (gen 2).n1 = 0 := by simp [gen]
  have g2n3 : (gen 2).n3 = 0 := by simp [gen]
  have cancelX : ∀ p : Polynomial (ZMod 2), X * p = 0 → p = 0 := by
    intro p hp
    refine mul_left_cancel₀ (X_ne_zero (R := ZMod 2)) ?_
    rw [mul_zero]; exact hp
  have hg : c.g = 0 := cancelX _ (by
    have h' := ez_g h; rwa [hq, g2g, mul_zero, add_zero] at h')
  have h1 : c.f1 = 0 := cancelX _ (by
    have h' := ez_f1 h; rwa [hq, g2f1, mul_zero, add_zero] at h')
  have hh : c.h = 0 := cancelX _ (by
    have h' := ez_h h; rwa [hq, g2h, mul_zero, add_zero] at h')
  have hf2' : X * c.f2 + C c.f0 = 0 := by
    have h' := ez_f2 h; rwa [hq, g2f2, mul_one] at h'
  have hf0 : c.f0 = 0 := by
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hf2'
    simpa [mul_coeff_zero] using hc
  have h2 : c.f2 = 0 := cancelX _ (by rwa [hf0, map_zero, add_zero] at hf2')
  have hn0 : c.n0 = 0 := cancelX _ (by
    have h' := ez_n0 h; rwa [hq, g2f1, mul_zero, zero_mul, add_zero, g2n0, mul_zero,
      add_zero] at h')
  have hn1 : c.n1 = 0 := cancelX _ (by
    have h' := ez_n1 h
    rwa [hq, g2f1, zero_mul, add_zero, g2g, zero_mul, add_zero, g2n1, mul_zero,
      add_zero] at h')
  have hn3' : X * c.n3 + C c.s0 = 0 := by
    have h' := ez_n3 h
    rwa [hq, g2h, zero_mul, add_zero, g2f2, one_mul, g2n3, mul_zero, add_zero] at h'
  have hs0 : c.s0 = 0 := by
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hn3'
    simpa [mul_coeff_zero] using hc
  have hn3 : c.n3 = 0 := cancelX _ (by rwa [hs0, map_zero, add_zero] at hn3')
  exact eq_zero_of_coords hf0 hs0 hg h1 h2 hh hn0 hn1 hn3

/-! ### The left-hand cell -/

theorem coord_mccoy_left : P_156.left Coord := by
  intro f g hf hg hfg
  classical
  by_cases hall : ∀ j, (g.coeff j).f0 = 0
  · refine ⟨gen 4, gen4_ne_zero, ?_⟩
    refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, gen4_mul _ (hall n)]
  exfalso
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have hchi : chiHom (g.coeff k) ≠ 0 := by
    rw [chiHom_apply]
    simpa using hk
  -- Step 1: `Q` kills every coefficient of `f`.
  have hmapg : Polynomial.map qqHom g ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial (Polynomial (ZMod 2)) => p.coeff k) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, qqHom_apply] at hc
    have := qq_coeff_zero (g.coeff k)
    rw [hc, coeff_zero] at this
    exact hk this.symm
  have hprod : Polynomial.map qqHom f * Polynomial.map qqHom g = 0 := by
    rw [← Polynomial.map_mul, hfg, Polynomial.map_zero]
  have hmapf : Polynomial.map qqHom f = 0 := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact h
    · exact absurd h hmapg
  have hqq : ∀ i, qq (f.coeff i) = 0 := by
    intro i
    have hc := congrArg (fun p : Polynomial (Polynomial (ZMod 2)) => p.coeff i) hmapf
    simpa [Polynomial.coeff_map] using hc
  have hf0 : ∀ i, (f.coeff i).f0 = 0 := by
    intro i
    have := qq_coeff_zero (f.coeff i)
    rw [hqq i, coeff_zero] at this
    exact this.symm
  -- Step 2: coordinate by coordinate.
  have hg0 : ∀ i, (f.coeff i).g = 0 :=
    McCoy.coeff_vanish gH chiHom (fun u => qq u = 0)
      (fun u s hu => by simp [gH, hu]) hqq hfg hchi
  have hff1 : ∀ i, (f.coeff i).f1 = 0 :=
    McCoy.coeff_vanish f1H chiHom (fun u => qq u = 0)
      (fun u s hu => by simp [f1H, hu]) hqq hfg hchi
  have hff2 : ∀ i, (f.coeff i).f2 = 0 :=
    McCoy.coeff_vanish f2H chiHom (fun u => qq u = 0)
      (fun u s hu => by simp [f2H, hu]) hqq hfg hchi
  have hfh : ∀ i, (f.coeff i).h = 0 :=
    McCoy.coeff_vanish hH chiHom (fun u => qq u = 0)
      (fun u s hu => by simp [hH, hu]) hqq hfg hchi
  have hs0' : ∀ i, C (f.coeff i).s0 = 0 :=
    McCoy.coeff_vanish s0H chiHom (fun u => u.f0 = 0)
      (fun u s hu => by simp [s0H, hu]) hf0 hfg hchi
  have hs0 : ∀ i, (f.coeff i).s0 = 0 := by
    intro i; simpa using congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) (hs0' i)
  have hn0 : ∀ i, (f.coeff i).n0 = 0 :=
    McCoy.coeff_vanish n0H chiHom (fun u => qq u = 0 ∧ u.f1 = 0)
      (fun u s hu => by simp [n0H, hu.1, hu.2]) (fun i => ⟨hqq i, hff1 i⟩) hfg hchi
  have hn1 : ∀ i, (f.coeff i).n1 = 0 :=
    McCoy.coeff_vanish n1H chiHom (fun u => qq u = 0 ∧ u.f1 = 0 ∧ u.g = 0)
      (fun u s hu => by simp [n1H, hu.1, hu.2.1, hu.2.2])
      (fun i => ⟨hqq i, hff1 i, hg0 i⟩) hfg hchi
  have hn3 : ∀ i, (f.coeff i).n3 = 0 :=
    McCoy.coeff_vanish n3H chiHom (fun u => qq u = 0 ∧ u.h = 0 ∧ u.f2 = 0)
      (fun u s hu => by simp [n3H, hu.1, hu.2.1, hu.2.2])
      (fun i => ⟨hqq i, hfh i, hff2 i⟩) hfg hchi
  exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun n => by
    exact eq_zero_of_coords (hf0 n) (hs0 n) (hg0 n) (hff1 n) (hff2 n) (hfh n) (hn0 n) (hn1 n)
      (hn3 n))

/-! ### The right-hand cell: Nielsen's Claim 7 -/

theorem a2_mul_eq_zero {r : R_113} (h : R_113.a 2 * r = 0) : r = 0 := by
  have hc : gen 2 * toCoord r = 0 := by
    have h' := congrArg toCoord h
    rwa [map_mul, toCoord_a, genA_two, map_zero] at h'
  refine toCoord_bijective.1 ?_
  rw [gen2_mul_eq_zero hc, map_zero]

theorem polyR113_add_self (p : Polynomial R_113) : p + p = 0 := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h := R_113.neg_eq (p.coeff n)
  calc p.coeff n + p.coeff n = -(p.coeff n) + p.coeff n := by rw [h]
    _ = 0 := neg_add_cancel _

/-- Nielsen's `F(x) = a₀ + a₁x + a₂x² + a₃x³`. -/
noncomputable def FF : Polynomial R_113 :=
  C (R_113.a 0) * X ^ 0 + C (R_113.a 1) * X ^ 1 + C (R_113.a 2) * X ^ 2
    + C (R_113.a 3) * X ^ 3

/-- Nielsen's `G(x) = b₀ + b₁x`. -/
noncomputable def GG : Polynomial R_113 :=
  C (R_113.b 0) * X ^ 0 + C (R_113.b 1) * X ^ 1

theorem FF_mul_GG : FF * GG = 0 := by
  have e04 : R_113.a 0 * R_113.b 0 = 0 := R_113.a_mul_b_zero
  have e35 : R_113.a 3 * R_113.b 1 = 0 := R_113.rel_a3b1
  have e05 : R_113.a 0 * R_113.b 1 = R_113.a 1 * R_113.b 0 := R_113.rel_a1b0.symm
  have e15 : R_113.a 1 * R_113.b 1 = R_113.a 2 * R_113.b 0 := R_113.rel_a2b0.symm
  have e25 : R_113.a 2 * R_113.b 1 = R_113.a 3 * R_113.b 0 := R_113.rel_a3b0.symm
  have expand : FF * GG =
      C (R_113.a 0 * R_113.b 0) * X ^ 0
      + (C (R_113.a 0 * R_113.b 1) * X ^ 1 + C (R_113.a 1 * R_113.b 0) * X ^ 1)
      + (C (R_113.a 1 * R_113.b 1) * X ^ 2 + C (R_113.a 2 * R_113.b 0) * X ^ 2)
      + (C (R_113.a 2 * R_113.b 1) * X ^ 3 + C (R_113.a 3 * R_113.b 0) * X ^ 3)
      + C (R_113.a 3 * R_113.b 1) * X ^ 4 := by
    simp only [FF, GG, add_mul, mul_add, McCoy.cmul]
    abel
  rw [expand, e04, e05, e15, e25, e35]
  simp only [map_zero, zero_mul, add_zero, polyR113_add_self]

theorem a0_ne_zero : R_113.a 0 ≠ 0 := by
  intro h
  have := congrArg toCoord h
  rw [toCoord_a, genA_zero, map_zero] at this
  have := congrArg Coord.g this
  simp [gen] at this

theorem b0_ne_zero : R_113.b 0 ≠ 0 := by
  intro h
  have := congrArg toCoord h
  rw [toCoord_b, genB_zero, map_zero] at this
  exact gen4_ne_zero this

theorem FF_coeff_two : FF.coeff 2 = R_113.a 2 := by
  simp [FF, Polynomial.coeff_X_pow]

theorem FF_ne_zero : FF ≠ 0 := by
  intro h
  refine a0_ne_zero ?_
  have := congrArg (fun p : Polynomial R_113 => p.coeff 0) h
  simpa [FF, Polynomial.coeff_X_pow] using this

theorem GG_ne_zero : GG ≠ 0 := by
  intro h
  refine b0_ne_zero ?_
  have := congrArg (fun p : Polynomial R_113 => p.coeff 0) h
  simpa [GG, Polynomial.coeff_X_pow] using this

end R_113

/-- **`PROP_000156` (McCoy) is `true` on the left for `RING_000113`** — Nielsen's Claim 8. -/
@[dart_ring_property]
theorem P_156_left_R_113 : P_156.left R_113 :=
  P_156.well_defined (R := R_113.Coord) (S := R_113)
    R_113.coordEquiv.symm.toRingEquiv R_113.coord_mccoy_left

/-- **`PROP_000156` (McCoy) is `false` on the right for `RING_000113`** — Nielsen's Claim 7.
`F(x) G(x) = 0` with `F = a₀ + a₁x + a₂x² + a₃x³` and `G = b₀ + b₁x`, and `a₂ r = 0` forces
`r = 0`, so no nonzero `r` has `F(x) r = 0`. -/
@[dart_ring_property]
theorem not_P_156_right_R_113 : ¬ P_156.right R_113 :=
  McCoy.not_right_of_no_right_annihilator R_113.FF_ne_zero R_113.GG_ne_zero
    R_113.FF_mul_GG
    (fun r hr => R_113.a2_mul_eq_zero (by
      have := hr 2
      rwa [R_113.FF_coeff_two] at this))

end DartLean
