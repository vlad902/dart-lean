module

public import DartLean.Slop.Annihilators.McCoyCornerTriangular
public import DartLean.Slop.Rings.R_113.P_156
public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

/-! # `R_100156`: a right McCoy ring with a corner that is not right McCoy

`W = R_100156 := [[R_113, 𝔽₂], [0, 𝔽₂[t]/(t²)]]`, where `R_113` (Nielsen's semicommutative ring
that is not right McCoy) acts on `𝔽₂` through its augmentation `ε` and `𝔽₂[t]/(t²)` acts through
`t ↦ 0`.  The corner `E₁₁ W E₁₁ ≅ R_113` is not right McCoy, but `W` is.

**Proof that `W` is right McCoy.**  Let `F G = 0` in `W[X]`, `F, G ≠ 0`, with blocks
`F_A, F_N, F_B` etc.  A witness `r = [[a, n], [0, b]]` needs `F_A a = 0`, `F_A n + F_N b = 0`,
`F_B b = 0` coefficientwise.
* If every coefficient of `F_B` lies in `(t)`, take `r = [[0, 0], [0, t]]`.
* Otherwise some `F_B`-coefficient is a unit, so `G_B = 0` (leading-coefficient argument twice).
  If `ε(F_A) = 0` coefficientwise, take `r = [[0, 1], [0, 0]]`.  Otherwise `ε(F_A) ≠ 0`, and
  the leading-coefficient argument (`coeff_vanish_right`), run on `G_N` and then on each normal
  form coordinate of `G_A` (Nielsen's normal form of `R_113`, `R_113.Coord`), gives `G = 0`.

The key input is that in `R_113`, an element of the augmentation ideal is multiplied on the
left by `u` through the ring map `Q : R_113 → 𝔽₂[x]` on each normal-form coordinate, up to a
triangular correction — and `Q(u)` has constant term `ε(u)`.

This answers `MP_7` for `P_156` negatively (right-handed witness). -/

namespace DartLean

namespace R_100156

open Polynomial R_113 Coord Triangular McCoyCorner

/-! ### The ring `W` -/

/-- The augmentation `ε : R_113 → 𝔽₂`. -/
noncomputable def epsA : R_113 →+* ZMod 2 := f0Hom.comp toCoord.toRingHom

/-- `𝔽₂[t]/(t²)`. -/
abbrev DB : Type := TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- `𝔽₂[t]/(t²)ᵒᵖ → 𝔽₂`, `t ↦ 0`. -/
noncomputable def epsB : DBᵐᵒᵖ →+* ZMod 2 :=
  (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom.comp
    (RingEquiv.toOpposite DB).symm.toRingHom

/-- The off-diagonal bimodule `𝔽₂`. -/
def AugN : Type := ZMod 2

instance : AddCommGroup AugN := inferInstanceAs (AddCommGroup (ZMod 2))
instance : Module (ZMod 2) AugN := inferInstanceAs (Module (ZMod 2) (ZMod 2))
noncomputable instance : Module R_113 AugN := Module.compHom AugN epsA
noncomputable instance : Module DBᵐᵒᵖ AugN := Module.compHom AugN epsB
instance : SMulCommClass R_113 DBᵐᵒᵖ AugN where
  smul_comm a b n := by
    change epsA a * (epsB b * (show ZMod 2 from n)) = epsB b * (epsA a * (show ZMod 2 from n))
    ring

end R_100156

/-- `R_100156 = [[R_113, 𝔽₂], [0, 𝔽₂[t]/(t²)]]`. -/
abbrev R_100156 : Type := Triangular R_113 R_100156.DB R_100156.AugN

namespace R_100156

open Polynomial R_113 Coord Triangular McCoyCorner


theorem W_fst1_mul (p q : R_100156) : (p * q).fst.1 = p.fst.1 * q.fst.1 := by
  rw [Triangular.fst_mul]; rfl

theorem W_fst2_mul (p q : R_100156) : (p * q).fst.2 = p.fst.2 * q.fst.2 := by
  rw [Triangular.fst_mul]; rfl

/-- The off-diagonal entry of an element of `R_100156`, as an element of `𝔽₂`. -/
def nv (p : R_100156) : ZMod 2 := p.snd.val

theorem W_snd_mul (p q : R_100156) :
    nv (p * q) = epsA p.fst.1 * nv q + q.fst.2.fst * nv p := by
  unfold nv; rw [Triangular.snd_mul]; rfl

theorem W_eq_zero {p : R_100156} (h1 : p.fst.1 = 0) (h2 : p.fst.2 = 0) (h3 : nv p = 0) : p = 0 :=
  Triangular.ext (Prod.ext h1 h2) (TriBimod.val_injective h3)

theorem nv_mk (a : R_113) (b : DB) (n : AugN) :
    nv (Triangular.mk a b n) = (show ZMod 2 from n) := by
  rw [nv, Triangular.snd_mk]; rfl

/-! ### Coordinate maps on `R_100156` -/

/-- `R_100156 → R_113`, the top-left entry. -/
noncomputable def pA : R_100156 →+* R_113 where
  toFun p := p.fst.1
  map_one' := rfl
  map_mul' := W_fst1_mul
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `R_100156 → Coord`, the top-left entry in normal-form coordinates. -/
noncomputable def κ : R_100156 →+* Coord := toCoord.toRingHom.comp pA

/-- `R_100156 → 𝔽₂`, the residue of the bottom-right entry. -/
noncomputable def bfst : R_100156 →+* ZMod 2 where
  toFun p := p.fst.2.fst
  map_one' := rfl
  map_mul' p q := by rw [W_fst2_mul]; rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `R_100156 → 𝔽₂`, the `t`-component of the bottom-right entry. -/
noncomputable def bsnd : R_100156 →+ ZMod 2 where
  toFun p := p.fst.2.snd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `R_100156 → 𝔽₂`, the off-diagonal entry. -/
noncomputable def nvH : R_100156 →+ ZMod 2 where
  toFun := nv
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `r₀ : Coord → 𝔽₂`, additively. -/
noncomputable def r0H : Coord →+ ZMod 2 where
  toFun := Coord.r0
  map_zero' := by simp [Coord.r0]
  map_add' _ _ := by simp [Coord.r0]

theorem epsA_eq (x : R_113) : epsA x = (toCoord x).f0 := rfl

theorem κ_apply (p : R_100156) : κ p = toCoord p.fst.1 := rfl

/-! ### `R_100156` is right McCoy -/

theorem W_right_mccoy (f g : R_100156[X]) (_hf : f ≠ 0) (hg : g ≠ 0) (hfg : f * g = 0) :
    ∃ r : R_100156, r ≠ 0 ∧ ∀ i, f.coeff i * r = 0 := by
  classical
  by_cases hB : ∀ i, (f.coeff i).fst.2.fst = 0
  · refine ⟨Triangular.mk 0 (TrivSqZeroExt.inr 1) 0, fun h => ?_, fun i => ?_⟩
    · have := congrArg (fun p : R_100156 => p.fst.2.snd) h
      simp at this
    · refine W_eq_zero ?_ ?_ ?_
      · rw [W_fst1_mul]; simp
      · rw [W_fst2_mul]
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [TrivSqZeroExt.snd_mul, hB i]
      · rw [W_snd_mul, nv_mk]
        change epsA _ * (0 : ZMod 2) + (0 : ZMod 2) * _ = 0
        ring
  push Not at hB
  obtain ⟨i₀, hi₀⟩ := hB
  have hgb1 : ∀ j, bfst (g.coeff j) = 0 :=
    coeff_vanish_right bfst.toAddMonoidHom bfst (fun _ => True)
      (fun s u _ => by simp [map_mul]) (fun _ => trivial) hfg (i₁ := i₀) hi₀
  have hgb2 : ∀ j, bsnd (g.coeff j) = 0 :=
    coeff_vanish_right bsnd bfst (fun u => bfst u = 0)
      (fun s u hu => by
        change (s * u).fst.2.snd = s.fst.2.fst * u.fst.2.snd
        change u.fst.2.fst = 0 at hu
        rw [W_fst2_mul, TrivSqZeroExt.snd_mul]
        simp [hu])
      hgb1 hfg (i₁ := i₀) hi₀
  by_cases hε : ∀ i, epsA (f.coeff i).fst.1 = 0
  · refine ⟨Triangular.mk 0 0 (show AugN from (1 : ZMod 2)), fun h => ?_, fun i => ?_⟩
    · have := congrArg nv h
      rw [nv_mk] at this
      exact absurd this (by decide)
    · refine W_eq_zero ?_ ?_ ?_
      · rw [W_fst1_mul, Triangular.fst_mk]; exact mul_zero _
      · rw [W_fst2_mul, Triangular.fst_mk]; exact mul_zero _
      · rw [W_snd_mul, hε i, nv_mk]
        change (0 : ZMod 2) * 1 + (0 : ZMod 2) * _ = 0
        ring
  exfalso
  push Not at hε
  obtain ⟨i₁, hi₁⟩ := hε
  have hi₁' : (κ (f.coeff i₁)).f0 ≠ 0 := hi₁
  have hgN : ∀ j, nvH (g.coeff j) = 0 :=
    coeff_vanish_right nvH (epsA.comp pA) (fun u => bfst u = 0)
      (fun s u hu => by
        change nv (s * u) = epsA s.fst.1 * nv u
        change u.fst.2.fst = 0 at hu
        rw [W_snd_mul, hu, zero_mul, add_zero])
      hgb1 hfg (i₁ := i₁) hi₁
  have hf0 : ∀ j, (κ (g.coeff j)).f0 = 0 :=
    coeff_vanish_right (f0Hom.comp κ).toAddMonoidHom (f0Hom.comp κ) (fun _ => True)
      (fun s u _ => by simp [map_mul]) (fun _ => trivial) hfg (i₁ := i₁) hi₁'
  have hqq : qqHom (κ (f.coeff i₁)) ≠ 0 := by
    intro h
    have := qq_coeff_zero (κ (f.coeff i₁))
    rw [qqHom_apply] at h
    rw [h, coeff_zero] at this
    exact hi₁' this.symm
  have hchi : chiHom (κ (f.coeff i₁)) ≠ 0 := by
    rw [chiHom_apply]; simpa using hi₁'
  have hg0 : ∀ j, (κ (g.coeff j)).g = 0 :=
    coeff_vanish_right (gH.comp κ.toAddMonoidHom) (qqHom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by simp [gH, map_mul, hu]) hf0 hfg (i₁ := i₁) hqq
  have hg1 : ∀ j, (κ (g.coeff j)).f1 = 0 :=
    coeff_vanish_right (f1H.comp κ.toAddMonoidHom) (qqHom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by simp [f1H, map_mul, hu]) hf0 hfg (i₁ := i₁) hqq
  have hg2 : ∀ j, (κ (g.coeff j)).f2 = 0 :=
    coeff_vanish_right (f2H.comp κ.toAddMonoidHom) (qqHom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by simp [f2H, map_mul, hu]) hf0 hfg (i₁ := i₁) hqq
  have hgh : ∀ j, (κ (g.coeff j)).h = 0 :=
    coeff_vanish_right (hH.comp κ.toAddMonoidHom) (qqHom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by simp [hH, map_mul, hu]) hf0 hfg (i₁ := i₁) hqq
  have hgs' : ∀ j, C (κ (g.coeff j)).s0 = 0 :=
    coeff_vanish_right (s0H.comp κ.toAddMonoidHom) (chiHom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by simp [s0H, map_mul, hu]) hf0 hfg (i₁ := i₁) hchi
  have hgs : ∀ j, (κ (g.coeff j)).s0 = 0 := fun j => by simpa using hgs' j
  have hgr : ∀ j, (κ (g.coeff j)).r0 = 0 :=
    coeff_vanish_right (r0H.comp κ.toAddMonoidHom) (f0Hom.comp κ) (fun u => (κ u).f0 = 0)
      (fun s u hu => by
        change r0 (κ (s * u)) = (κ s).f0 * r0 (κ u)
        rw [map_mul, r0_mul, hu, zero_mul, add_zero]) hf0 hfg (i₁ := i₁) hi₁'
  have hn0 : ∀ j, (κ (g.coeff j)).n0 = 0 :=
    coeff_vanish_right (n0H.comp κ.toAddMonoidHom) (qqHom.comp κ)
      (fun u => (κ u).f0 = 0 ∧ tau (κ u) = 0)
      (fun s u hu => by simp [n0H, map_mul, hu.1, hu.2])
      (fun j => ⟨hf0 j, by simp [tau, hgr j, hgs j]⟩) hfg (i₁ := i₁) hqq
  have hn1 : ∀ j, (κ (g.coeff j)).n1 = 0 :=
    coeff_vanish_right (n1H.comp κ.toAddMonoidHom) (qqHom.comp κ)
      (fun u => (κ u).f0 = 0 ∧ r0 (κ u) = 0 ∧ (κ u).s0 = 0)
      (fun s u hu => by simp [n1H, map_mul, hu.1, hu.2.1, hu.2.2])
      (fun j => ⟨hf0 j, hgr j, hgs j⟩) hfg (i₁ := i₁) hqq
  have hn3 : ∀ j, (κ (g.coeff j)).n3 = 0 :=
    coeff_vanish_right (n3H.comp κ.toAddMonoidHom) (qqHom.comp κ)
      (fun u => (κ u).f0 = 0 ∧ r0 (κ u) = 0 ∧ (κ u).s0 = 0)
      (fun s u hu => by simp [n3H, map_mul, hu.1, hu.2.1, hu.2.2])
      (fun j => ⟨hf0 j, hgr j, hgs j⟩) hfg (i₁ := i₁) hqq
  refine hg (AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_)
  rw [coeff_zero]
  refine W_eq_zero ?_ ?_ (hgN j)
  · have hκ : κ (g.coeff j) = 0 :=
      eq_zero_of_coords (hf0 j) (hgs j) (hg0 j) (hg1 j) (hg2 j) (hgh j) (hn0 j) (hn1 j) (hn3 j)
    exact toCoord_bijective.1 (by rw [← κ_apply, hκ, map_zero])
  · exact TrivSqZeroExt.ext (hgb1 j) (hgb2 j)

end R_100156

open McCoyCorner in
theorem P_156_right_R_100156 : P_156.right R_100156 :=
  P_156_right_of R_100156.W_right_mccoy

end DartLean
