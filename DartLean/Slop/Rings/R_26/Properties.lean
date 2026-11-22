module

public import DartLean.Slop.Rings.R_26.Iso
public import DartLean.Slop.Rings.R_30.P_156
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Rings.R_26.Def
public import Mathlib.Algebra.Field.ZMod
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.Rings.R_30.P_27
public import DartLean.Slop.Rings.R_30.P_38
public import DartLean.Slop.Rings.R_30.P_51
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Rings.R_30.P_73
public import DartLean.Slop.Rings.R_30.P_94
public import DartLean.Slop.Rings.R_30.P_96
public import DartLean.Slop.Rings.R_30.P_98

@[expose] public section

/-! # `R_26`: ring-property facts

Proofs of `P_m` facts about `R_26` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### The Jacobson radical of `RING_000026`

`R_26 = D(ℤ, T)` has two natural surjections onto semiprimitive rings:

* `R_26.fstHom : R_26 →+* ℤ`, `(n, u) ↦ n` — the Dorroh projection;
* `R_26.psi : R_26 →+* F₂`, `(n, u) ↦ n + ε u` — the augmentation of the whole ring
  (multiplicative because `ε (u * v) = ε u * ε v` and `ε (n • u) = n * ε u`).

`J(ℤ) = 0` and `J(F₂) = 0`, so `J(R_26)` is contained in
`N := {(0, u) : ε u = 0} = {0, a + b}`.  Since `u * v = ε v • u` in `T`, the product of any two
elements of `N` vanishes, so `J(R_26)² = 0` and the radical is nilpotent — DART's `PROP_000021`.

(In fact `J(R_26) = N` exactly, `N² = 0`, and `R_26 / N ≅ ℤ × F₂`; only the inclusion
`J ≤ N` is needed here and for `PROP_000024`.)
-/

namespace R_26

/-- The Dorroh projection `(n, u) ↦ n`. -/
noncomputable def fstHom : R_26 →+* ℤ :=
  (Unitization.fstHom (R := ℤ) (A := R_26T) : Unitization ℤ R_26T →ₐ[ℤ] ℤ).toRingHom

@[simp] theorem fstHom_apply (x : R_26) :
    fstHom x = (x : Unitization ℤ R_26T).fst := rfl

theorem fstHom_surjective : Function.Surjective fstHom := fun n =>
  ⟨(Unitization.inl n : Unitization ℤ R_26T), Unitization.fst_inl R_26T n⟩

/-- The augmentation `(n, u) ↦ n + ε u` of the whole Dorroh extension. -/
noncomputable def psi : R_26 →+* ZMod 2 where
  toFun x := ((x : Unitization ℤ R_26T).fst : ZMod 2)
    + R_26T.eps (x : Unitization ℤ R_26T).snd
  map_one' := by
    change (((1 : Unitization ℤ R_26T).fst : ZMod 2)) + R_26T.eps (1 : Unitization ℤ R_26T).snd = 1
    rw [Unitization.fst_one, Unitization.snd_one, map_zero, add_zero, Int.cast_one]
  map_zero' := by
    change (((0 : Unitization ℤ R_26T).fst : ZMod 2)) + R_26T.eps (0 : Unitization ℤ R_26T).snd = 0
    rw [Unitization.fst_zero, Unitization.snd_zero, map_zero, add_zero, Int.cast_zero]
  map_add' x y := by
    change ((((x + y : R_26) : Unitization ℤ R_26T).fst : ZMod 2))
      + R_26T.eps ((x + y : R_26) : Unitization ℤ R_26T).snd = _
    rw [Unitization.fst_add, Unitization.snd_add, map_add, Int.cast_add]
    ring
  map_mul' x y := by
    change ((((x * y : R_26) : Unitization ℤ R_26T).fst : ZMod 2))
      + R_26T.eps ((x * y : R_26) : Unitization ℤ R_26T).snd = _
    rw [Unitization.fst_mul, Unitization.snd_mul, map_add, map_add, map_zsmul, map_zsmul,
      R_26T.eps_mul, Int.cast_mul, zsmul_eq_mul, zsmul_eq_mul]
    ring

@[simp] theorem psi_apply (x : R_26) :
    psi x = ((x : Unitization ℤ R_26T).fst : ZMod 2)
      + R_26T.eps (x : Unitization ℤ R_26T).snd := rfl

theorem psi_surjective : Function.Surjective psi := fun r => by
  refine ⟨(Unitization.inr (MonoidAlgebra.single R_26S.a r) : Unitization ℤ R_26T), ?_⟩
  rw [psi_apply, Unitization.fst_inr, Unitization.snd_inr, R_26T.eps_single, Int.cast_zero,
    zero_add]

end R_26

/-- Every element of `J(R_26)` has zero `ℤ`-coordinate, because `J(ℤ) = 0`. -/
theorem R_26_jacobson_fst_eq_zero {x : R_26} (hx : x ∈ Ring.jacobson R_26) :
    (x : Unitization ℤ R_26T).fst = 0 := by
  have : RingHomSurjective R_26.fstHom := ⟨R_26.fstHom_surjective⟩
  have := Ring.le_comap_jacobson R_26.fstHom hx
  rw [Ideal.mem_comap, jacobson_int_eq_bot, Ideal.mem_bot] at this
  exact this

/-- Every element of `J(R_26)` is killed by the augmentation, because `J(F₂) = 0`. -/
theorem R_26_jacobson_psi_eq_zero {x : R_26} (hx : x ∈ Ring.jacobson R_26) :
    R_26.psi x = 0 := by
  have : RingHomSurjective R_26.psi := ⟨R_26.psi_surjective⟩
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Ring.le_comap_jacobson R_26.psi hx
  rw [Ideal.mem_comap, jacobson_eq_bot_of_divisionRing (ZMod 2), Ideal.mem_bot] at this
  exact this

theorem R_26_jacobson_eps_eq_zero {x : R_26} (hx : x ∈ Ring.jacobson R_26) :
    R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  have h1 := R_26_jacobson_fst_eq_zero hx
  have h2 := R_26_jacobson_psi_eq_zero hx
  rw [R_26.psi_apply, h1, Int.cast_zero, zero_add] at h2
  exact h2

/-- The augmentation vanishes on `ker fstHom ∩ ker psi` — the square-zero ideal
`N = {(0, u) : ε u = 0} = {0, a + b}`. -/
theorem R_26_eps_snd_eq_zero {x : R_26} (h1 : (x : Unitization ℤ R_26T).fst = 0)
    (h2 : R_26.psi x = 0) : R_26T.eps (x : Unitization ℤ R_26T).snd = 0 := by
  rw [R_26.psi_apply, h1, Int.cast_zero, zero_add] at h2
  exact h2

/-- `N * N = 0`, where `N = {(0, u) : ε u = 0}`: `u * v = ε v • u` in `T`. -/
theorem R_26_mul_eq_zero_of_fst_eq_zero {x y : R_26}
    (hx : (x : Unitization ℤ R_26T).fst = 0) (hy : (y : Unitization ℤ R_26T).fst = 0)
    (hye : R_26T.eps (y : Unitization ℤ R_26T).snd = 0) : x * y = 0 := by
  refine Unitization.ext (R := ℤ) (A := R_26T) ?_ ?_
  · rw [Unitization.fst_mul, hx, zero_mul, Unitization.fst_zero]
  · rw [Unitization.snd_mul, hx, hy, zero_smul, zero_smul, zero_add, zero_add,
      R_26T.mul_eq_zero_of_eps_eq_zero hye, Unitization.snd_zero]

/-- `J(R_26)² = 0`: any two radical elements multiply to zero. -/
theorem R_26_jacobson_mul_eq_zero {x y : R_26} (hx : x ∈ Ring.jacobson R_26)
    (hy : y ∈ Ring.jacobson R_26) : x * y = 0 :=
  R_26_mul_eq_zero_of_fst_eq_zero (R_26_jacobson_fst_eq_zero hx)
    (R_26_jacobson_fst_eq_zero hy) (R_26_jacobson_eps_eq_zero hy)

/-- **DART's `PROP_000021` for `RING_000026`**: the Jacobson radical is nilpotent — indeed it
squares to zero. -/
theorem R_26_isNilpotent_jacobson : IsNilpotent (Ring.jacobson R_26) := by
  refine ⟨2, le_antisymm ?_ bot_le⟩
  rw [Submodule.pow_succ, Submodule.pow_one]
  exact Ideal.mul_le.2 fun x hx y hy => by
    rw [R_26_jacobson_mul_eq_zero hx hy]; exact Ideal.zero_mem _

/-- `PROP_000021` (nilpotent radical) holds for `RING_000026`. -/
@[dart_ring_property]
theorem P_21_R_26 : P_21 R_26 := by
  dsimp [P_21]
  exact R_26_isNilpotent_jacobson

end

section

/-! ### `RING_000026` is not semilocal

`J(R_26)` is contained in the kernel of the Dorroh projection `R_26 ↠ ℤ`
(`R_26_jacobson_fst_eq_zero`), so that projection factors through `R_26 ⧸ J(R_26)`, which
therefore surjects onto `ℤ`.  `ℤ` is not Artinian (`⊥` is prime but not maximal), so
`R_26 ⧸ J(R_26)` is not Artinian either — DART's `has_on_left = has_on_right = false` for
`PROP_000024`.

(Indeed `R_26 ⧸ J(R_26) ≅ ℤ × F₂`.)
-/

/-- The Dorroh projection descends to `R_26 ⧸ J(R_26) ↠ ℤ`. -/
noncomputable def R_26.quotJacobsonToInt : (R_26 ⧸ Ring.jacobson R_26) →+* ℤ :=
  Ideal.Quotient.lift _ R_26.fstHom fun _ ha => R_26_jacobson_fst_eq_zero ha

theorem R_26.quotJacobsonToInt_surjective : Function.Surjective R_26.quotJacobsonToInt :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ R_26.fstHom_surjective

/-- `PROP_000024` (semilocal) fails for `RING_000026`. -/
@[dart_ring_property]
theorem not_P_24_R_26 : ¬ P_24 R_26 := by
  dsimp [P_24]
  intro h
  have hz : IsArtinianRing ℤ := R_26.quotJacobsonToInt_surjective.isArtinianRing (H := h)
  have hb : (⊥ : Ideal ℤ).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal (R := ℤ) ⊥).mp inferInstance
  exact Ring.ne_bot_of_isMaximal_of_not_isField hb Int.not_isField rfl

end

section

/-- `RING_000026` does not have `PROP_000027`: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem not_P_27_R_26 : ¬ P_27 R_26 :=
  fun h => not_P_27_R_30 (P_27.well_defined R_26_ringEquiv_R_30 h)

end

section

/-- `RING_000026` has `PROP_000038`: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_38_R_26 : P_38 R_26 :=
  P_38.well_defined R_26_ringEquiv_R_30.symm P_38_R_30

end

section

/-- `RING_000026` has `PROP_000051`: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_51_R_26 : P_51 R_26 :=
  P_51.well_defined R_26_ringEquiv_R_30.symm P_51_R_30

end

section

/-! ### `RING_000026` is left and right Noetherian

`R_26 = D(ℤ, T)` is, as an abelian group, `ℤ × T` with `T = F₂[S]` finite; the copy of `ℤ` sits
in the centre (`(n, 0) * (m, v) = (nm, n • v) = (m, v) * (n, 0)`), so `R_26` is a `ℤ`-algebra
which is finitely generated as a `ℤ`-module.  `ℤ` is Noetherian, so `IsNoetherianRing.of_finite`
applies — and equally to `R_26ᵐᵒᵖ`, which is the same finite-rank `ℤ`-module. -/

instance : Module.Finite ℤ R_26 :=
  Module.Finite.equiv (M := ℤ × R_26T) (N := R_26)
    (Unitization.linearEquiv ℤ ℤ R_26T).symm

instance : Module.Finite ℤ R_26ᵐᵒᵖ :=
  Module.Finite.equiv (M := R_26) (N := R_26ᵐᵒᵖ) (MulOpposite.opLinearEquiv ℤ)

/-- `PROP_000064` (Noetherian) holds for `RING_000026` on the left. -/
@[dart_ring_property]
theorem P_64_left_R_26 : P_64.left R_26 := by
  dsimp [P_64]
  exact IsNoetherianRing.of_finite ℤ R_26

/-- `PROP_000064` (Noetherian) holds for `RING_000026` on the right. -/
@[dart_ring_property]
theorem P_64_right_R_26 : P_64.right R_26 := by
  dsimp [P_64]
  exact IsNoetherianRing.of_finite ℤ R_26ᵐᵒᵖ

end

section

/-- `RING_000026` does not have `PROP_000073` on the left: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem not_P_73_left_R_26 : ¬ P_73.left R_26 :=
  fun h => not_P_73_left_R_30 (P_73.well_defined R_26_ringEquiv_R_30 h)

/-- `RING_000026` has `PROP_000073` on the right: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_73_right_R_26 : P_73.right R_26 :=
  P_73.well_defined (RingEquiv.op R_26_ringEquiv_R_30.symm) P_73_right_R_30

end

section

/-- `RING_000026` has `PROP_000094` on the right: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_94_right_R_26 : P_94.right R_26 :=
  P_94.well_defined (RingEquiv.op R_26_ringEquiv_R_30.symm) P_94_right_R_30

/-- `RING_000026` has `PROP_000094` on the left: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_94_left_R_26 : P_94.left R_26 :=
  P_94.well_defined R_26_ringEquiv_R_30.symm P_94_left_R_30

end

section

/-- `RING_000026` has `PROP_000096` on the right: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_96_right_R_26 : P_96.right R_26 :=
  P_96.well_defined (RingEquiv.op R_26_ringEquiv_R_30.symm) P_96_right_R_30

/-- `RING_000026` has `PROP_000096` on the left: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_96_left_R_26 : P_96.left R_26 :=
  P_96.well_defined R_26_ringEquiv_R_30.symm P_96_left_R_30

end

section

/-- `RING_000026` has `PROP_000098` on the left: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem P_98_left_R_26 : P_98.left R_26 :=
  P_98.well_defined R_26_ringEquiv_R_30.symm P_98_left_R_30

/-- `RING_000026` does not have `PROP_000098` on the right: transported from `RING_000030` along
`R_26_ringEquiv_R_30`. -/
@[dart_ring_property]
theorem not_P_98_right_R_26 : ¬ P_98.right R_26 :=
  fun h => not_P_98_right_R_30 (P_98.well_defined (RingEquiv.op R_26_ringEquiv_R_30) h)

end

section

open Polynomial

/-! ### `RING_000026` (`≅ RING_000030`) is left McCoy but not right McCoy (`PROP_000156`)

**Left McCoy for `R_30 = [[ℤ, F₂], [0, F₂]]`.**  Let `f g = 0` with `f, g ≠ 0`.  Read off the two
diagonal entries (ring homs `R_30 → ℤ`, `R_30 → F₂`); both targets are domains, so
`f₁₁ g₁₁ = 0` in `ℤ[t]` and `f₂₂ g₂₂ = 0` in `F₂[t]`.
* If `g₁₁ = 0`, then `r = [[2, 0], [0, 0]]` kills every coefficient of `g` on the left.
* If `g₂₂ = 0`, then `r = [[0, 1], [0, 0]]` does.
* Otherwise `f₁₁ = f₂₂ = 0`, so `f` is strictly upper triangular; then `u s = [[0, u₁₂ s₂₂], 0]`
  for such `u`, and `McCoy.coeff_vanish` (leading coefficients, `g₂₂ ≠ 0`) forces `f₁₂ = 0`,
  i.e. `f = 0`, a contradiction.

The right-hand failure is the existing `not_P_156_right_R_30`.  Both cells are transported along
`R_26_ringEquiv_R_30`. -/

/-- **`RING_000026` is left McCoy** (`PROP_000156`), via `R_26 ≅ R_30`. -/
@[dart_ring_property]
theorem P_156_left_R_26 : P_156.left R_26 :=
  P_156.well_defined R_26_ringEquiv_R_30.symm P_156_left_R_30

/-- **`RING_000026` is not right McCoy** (`PROP_000156`), transported from `RING_000030`. -/
@[dart_ring_property]
theorem not_P_156_right_R_26 : ¬ P_156.right R_26 :=
  fun h => not_P_156_right_R_30 (P_156.well_defined (RingEquiv.op R_26_ringEquiv_R_30) h)

end

end DartLean
