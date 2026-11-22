module

public import DartLean.Slop.Rings.R_119.Def

import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # The normal form `yⁱxʲ` of `RING_000119 = ℚ⟨x, y⟩/(xy - 1)`, and `J(R_119) = 0`

The single relation `xy = 1` lets every word in `x, y` be rewritten as some `yⁱxʲ`, and these
monomials are a `ℚ`-basis.  This file proves that, deduces that the Toeplitz representation
`R_119.rep` (`x ↦ L`, `y ↦ R` on `V = ℕ →₀ ℚ`) is **faithful**, and combines faithfulness with
the transitivity of the action to get `Ring.jacobson R_119 = ⊥`.

## How the basis is built

Exactly the device used for `RING_000112` in `DartLean/Slop/Rings/R_112/NormalForm.lean`: rather
than a diamond lemma, build the normal-form module directly as a representation.  On
`W := (ℕ × ℕ) →₀ ℚ` — the free module on the *symbols* `yⁱxʲ` — put

* `opY : δ_{(i,j)} ↦ δ_{(i+1,j)}`  (i.e. `y · yⁱxʲ = yⁱ⁺¹xʲ`),
* `opX : δ_{(i,j)} ↦ δ_{(i-1,j)}` for `i > 0`, and `δ_{(0,j)} ↦ δ_{(0,j+1)}`
  (i.e. `x · yⁱxʲ = yⁱ⁻¹xʲ` using `xy = 1`, and `x · xʲ = xʲ⁺¹`).

Then `opX ∘ opY = id`, so `(opX, opY)` is a representation `repW : R_119 →ₐ[ℚ] End ℚ W`.  With
`ev z := repW z δ_{(0,0)}` and `Phi : δ_{(i,j)} ↦ yⁱxʲ`, the inductive identity
`Phi (repFreeW t w) = mk t * Phi w` gives `Phi (ev z) = z`, so `ev` is injective: the monomials
`yⁱxʲ` are linearly independent in `R_119`, and `Phi` identifies `W` with `R_119`.

Note the contrast with `R_112`: there the analogous statement needed a support side-condition
(only *reduced* words survive), whereas here **every** symbol `yⁱxʲ` survives, so `Phi` intertwines
on all of `W` and the development is shorter.

## How `J(R_119) = 0` follows

Faithfulness of `R_119.rep` on `V = ℕ →₀ ℚ` is now a computation: write `z = Phi c` and evaluate
`rep z` on `e_n` for `n` the *smallest* second index occurring in `c`; only the monomials `yⁱxⁿ`
survive, and they send `e_n` to the distinct basis vectors `e_i` (`rep_eq_zero`).

The action is also transitive on `V \ {0}` (`exists_rep_eq`): `xᵐ` collapses any `w ≠ 0` to a
multiple of `e₀` (take `m` maximal in the support), and `∑ₖ vₖ yᵏ` expands `e₀` to any `v`.
Given `z ∈ J(R_119)` with `z ≠ 0`, faithfulness gives `v` with `rep z v ≠ 0`, transitivity gives
`a` with `rep a (rep z v) = v`, and then `1 + (-a)·z` is a unit that kills `v` — forcing `v = 0`,
a contradiction.  (This is just "a primitive ring is semiprimitive", spelled out on the one
module `V` so that no `IsSimpleModule` machinery is needed here.)
-/

namespace R_119.NF

open Finsupp

/-! ### The normal-form module `W` and the two operators -/

/-- The free `ℚ`-module on the normal-form symbols `yⁱxʲ`, indexed by `(i, j) : ℕ × ℕ`. -/
abbrev W := ℕ × ℕ →₀ ℚ

/-- The action of `y` on normal forms: `δ_{(i,j)} ↦ δ_{(i+1,j)}`. -/
noncomputable def opY : Module.End ℚ W :=
  Finsupp.linearCombination ℚ fun p : ℕ × ℕ => Finsupp.single (p.1 + 1, p.2) (1 : ℚ)

/-- The action of `x` on normal forms: `δ_{(i,j)} ↦ δ_{(i-1,j)}` if `i > 0` (this is where
`xy = 1` is used), and `δ_{(0,j)} ↦ δ_{(0,j+1)}`. -/
noncomputable def opX : Module.End ℚ W :=
  Finsupp.linearCombination ℚ fun p : ℕ × ℕ =>
    if p.1 = 0 then Finsupp.single (0, p.2 + 1) (1 : ℚ) else Finsupp.single (p.1 - 1, p.2) (1 : ℚ)

@[simp] theorem opY_single (p : ℕ × ℕ) (c : ℚ) :
    opY (Finsupp.single p c) = Finsupp.single (p.1 + 1, p.2) c := by
  rw [opY, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp] theorem opX_single (p : ℕ × ℕ) (c : ℚ) :
    opX (Finsupp.single p c) =
      if p.1 = 0 then Finsupp.single (0, p.2 + 1) c else Finsupp.single (p.1 - 1, p.2) c := by
  rw [opX, Finsupp.linearCombination_single]
  split_ifs with h <;> rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem opX_opY_apply (t : W) : opX (opY t) = t := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single p c => obtain ⟨i, j⟩ := p; simp

/-- The defining relation, in `End ℚ W`. -/
theorem opX_mul_opY : opX * opY = 1 :=
  LinearMap.ext fun t => by
    rw [mul_apply_eq_comp, opX_opY_apply, one_apply_eq_self]

/-! ### The normal-form representation -/

/-- `ℚ⟨x, y⟩ → End ℚ W`, `x ↦ opX`, `y ↦ opY`. -/
noncomputable def repFreeW : R_119Free →ₐ[ℚ] Module.End ℚ W := FreeAlgebra.lift ℚ ![opX, opY]

@[simp] theorem repFreeW_X0 : repFreeW R_119.X0 = opX := by
  simp [repFreeW, R_119.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem repFreeW_Y0 : repFreeW R_119.Y0 = opY := by
  simp [repFreeW, R_119.Y0, FreeAlgebra.lift_ι_apply]

/-- The normal-form representation `R_119 →ₐ[ℚ] End ℚ W`. -/
noncomputable def repW : R_119 →ₐ[ℚ] Module.End ℚ W :=
  RingQuot.liftAlgHom ℚ ⟨repFreeW, by
    rintro _ _ ⟨⟩
    rw [map_mul, map_one, repFreeW_X0, repFreeW_Y0, opX_mul_opY]⟩

@[simp] theorem repW_mk (t : R_119Free) : repW (R_119.mk t) = repFreeW t := by
  rw [repW, R_119.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-! ### `Phi`: reading a normal form back into `R_119` -/

/-- The normal-form monomial `yⁱxʲ` for `p = (i, j)`. -/
noncomputable def mon (p : ℕ × ℕ) : R_119 := R_119.y ^ p.1 * R_119.x ^ p.2

@[simp] theorem mon_zero : mon (0, 0) = 1 := by simp [mon]

/-- The linear map `δ_{(i,j)} ↦ yⁱxʲ`; it will be a two-sided inverse of `ev`. -/
noncomputable def Phi : W →ₗ[ℚ] R_119 := Finsupp.linearCombination ℚ mon

@[simp] theorem Phi_single (p : ℕ × ℕ) (c : ℚ) : Phi (Finsupp.single p c) = c • mon p := by
  rw [Phi, Finsupp.linearCombination_single]

/-- `x · yⁱ⁺¹ = yⁱ`. -/
theorem x_mul_y_pow_succ (i : ℕ) : R_119.x * R_119.y ^ (i + 1) = R_119.y ^ i := by
  rw [pow_succ', ← mul_assoc, R_119.x_mul_y, one_mul]

theorem Phi_opY (t : W) : Phi (opY t) = R_119.y * Phi t := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, mul_add]
  | single p c =>
      obtain ⟨i, j⟩ := p
      rw [opY_single, Phi_single, Phi_single, mul_smul_comm, mon, mon]
      simp only []
      rw [pow_succ', mul_assoc]

theorem Phi_opX (t : W) : Phi (opX t) = R_119.x * Phi t := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, mul_add]
  | single p c =>
      obtain ⟨i, j⟩ := p
      rw [opX_single, Phi_single, mul_smul_comm, mon]
      cases i with
      | zero =>
          rw [ite_eq_left rfl, Phi_single, mon]
          simp [pow_succ']
      | succ i =>
          rw [ite_eq_right (Nat.succ_ne_zero i), Phi_single, mon]
          simp only [Nat.add_sub_cancel]
          rw [← mul_assoc, x_mul_y_pow_succ]

theorem Phi_repFreeW (z : R_119Free) : ∀ t : W, Phi (repFreeW z t) = R_119.mk z * Phi t := by
  induction z using FreeAlgebra.induction with
  | grade0 r =>
      intro t
      rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, AlgHom.commutes,
        Algebra.smul_def]
  | grade1 i =>
      intro t
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      rcases hi with rfl | rfl
      · rw [show repFreeW (FreeAlgebra.ι ℚ 0) = opX from repFreeW_X0, Phi_opX]
        rfl
      · rw [show repFreeW (FreeAlgebra.ι ℚ 1) = opY from repFreeW_Y0, Phi_opY]
        rfl
  | mul p q hp hq =>
      intro t
      rw [map_mul, mul_apply_eq_comp, hp _, hq t, map_mul, mul_assoc]
  | add p q hp hq =>
      intro t
      rw [map_add, LinearMap.add_apply, map_add, hp t, hq t, map_add, add_mul]

/-- The normal form of `z`: the (finitely supported) coefficient family of `z` in the basis
`yⁱxʲ`. -/
noncomputable def ev (z : R_119) : W := repW z (Finsupp.single (0, 0) 1)

/-- **The normal form**: `z = ∑_{i,j} (ev z)_{ij} · yⁱxʲ`. -/
@[simp] theorem Phi_ev (z : R_119) : Phi (ev z) = z := by
  obtain ⟨t, rfl⟩ := R_119.mk_surjective z
  rw [ev, repW_mk, Phi_repFreeW t, Phi_single, mon_zero, one_smul, mul_one]

/-- **Faithfulness of the normal form**: the monomials `yⁱxʲ` are linearly independent. -/
theorem ev_eq_zero_iff {z : R_119} : ev z = 0 ↔ z = 0 :=
  ⟨fun h => by rw [← Phi_ev z, h, map_zero], fun h => by
    rw [h, ev, map_zero, LinearMap.zero_apply]⟩

/-! ### The two shifts on `V = ℕ →₀ ℚ` -/

@[simp] theorem shiftR_single (n : ℕ) (c : ℚ) :
    R_119.shiftR (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  rw [R_119.shiftR, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp] theorem shiftL_single (n : ℕ) (c : ℚ) :
    R_119.shiftL (Finsupp.single n c) = if n = 0 then 0 else Finsupp.single (n - 1) c := by
  rw [R_119.shiftL, Finsupp.linearCombination_single]
  split_ifs with h
  · simp
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem shiftR_pow_single (i : ℕ) : ∀ (n : ℕ) (c : ℚ),
    (R_119.shiftR ^ i) (Finsupp.single n c) = Finsupp.single (n + i) c := by
  induction i with
  | zero => intro n c; simp
  | succ i ih =>
      intro n c
      rw [pow_succ, mul_apply_eq_comp, shiftR_single, ih]
      congr 1
      omega

theorem shiftL_pow_single (j : ℕ) : ∀ (n : ℕ) (c : ℚ),
    (R_119.shiftL ^ j) (Finsupp.single n c) = if j ≤ n then Finsupp.single (n - j) c else 0 := by
  induction j with
  | zero => intro n c; simp
  | succ j ih =>
      rintro (_ | n) c
      · rw [pow_succ, mul_apply_eq_comp, shiftL_single, ite_eq_left rfl, map_zero,
          ite_eq_right (by omega)]
      · rw [pow_succ, mul_apply_eq_comp, shiftL_single, ite_eq_right (Nat.succ_ne_zero n),
          Nat.add_sub_cancel, ih]
        by_cases h : j ≤ n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The action of the monomial `yⁱxʲ` on a basis vector of `V`. -/
theorem rep_mon_single (p : ℕ × ℕ) (n : ℕ) (c : ℚ) :
    R_119.rep (mon p) (Finsupp.single n c) =
      if p.2 ≤ n then Finsupp.single (n - p.2 + p.1) c else 0 := by
  rw [mon, map_mul, map_pow, map_pow, R_119.rep_x, R_119.rep_y, mul_apply_eq_comp,
    shiftL_pow_single]
  split_ifs with h
  · rw [shiftR_pow_single]
  · rw [map_zero]

/-! ### `R_119.rep` is faithful -/

theorem rep_Phi_apply (c : W) (v : ℕ →₀ ℚ) :
    R_119.rep (Phi c) v = ∑ p ∈ c.support, c p • R_119.rep (mon p) v := by
  rw [Phi, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, LinearMap.smul_apply]

theorem rep_eq_zero {z : R_119} (h : R_119.rep z = 0) : z = 0 := by
  by_contra hz
  have hcne : ev z ≠ 0 := fun h0 => hz (ev_eq_zero_iff.mp h0)
  set c : W := ev z with hc
  obtain ⟨p₀, hp₀, hmin⟩ :=
    c.support.exists_min_image Prod.snd (Finsupp.support_nonempty_iff.mpr hcne)
  obtain ⟨i₀, n⟩ := p₀
  have key : R_119.rep (Phi c) (Finsupp.single n (1 : ℚ)) i₀ = c (i₀, n) := by
    rw [rep_Phi_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_single_of_mem (i₀, n) hp₀ ?_ |>.trans ?_
    · intro p hp hpne
      have hle : n ≤ p.2 := hmin p hp
      rw [rep_mon_single]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [ite_eq_left (le_of_eq heq.symm)]
        have h1 : n - p.2 + p.1 = p.1 := by omega
        rw [h1, Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
        intro hh
        exact hpne (Prod.ext hh (by omega))
      · rw [ite_eq_right (by omega), Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, smul_zero]
    · rw [rep_mon_single]
      simp
  rw [Phi_ev, h] at key
  simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at key
  exact (Finsupp.mem_support_iff.mp hp₀) key.symm

theorem rep_injective : Function.Injective (R_119.rep : R_119 → Module.End ℚ (ℕ →₀ ℚ)) := by
  intro a b hab
  have h : R_119.rep (a - b) = 0 := by rw [map_sub, hab, sub_self]
  exact sub_eq_zero.mp (rep_eq_zero h)

/-! ### The action of `R_119` on `V` is transitive on nonzero vectors -/

theorem shiftL_pow_apply_max (w : ℕ →₀ ℚ) (m : ℕ) (hm : ∀ k ∈ w.support, k ≤ m) :
    (R_119.shiftL ^ m) w = Finsupp.single 0 (w m) := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  by_cases hmem : m ∈ w.support
  · refine (Finset.sum_eq_single_of_mem m hmem ?_).trans ?_
    · intro k hk hkne
      have hk' := hm k hk
      rw [shiftL_pow_single, ite_eq_right (by omega)]
    · rw [shiftL_pow_single, ite_eq_left le_rfl, Nat.sub_self]
  · rw [Finsupp.notMem_support_iff.mp hmem, Finsupp.single_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := hm k hk
    have hkne : k ≠ m := fun hh => hmem (hh ▸ hk)
    rw [shiftL_pow_single, ite_eq_right (by omega)]

/-- **Transitivity**: any nonzero `w : V` can be moved to any `v : V` by an element of `R_119`.
Equivalently, `V` is a simple `R_119`-module. -/
theorem exists_rep_eq (w v : ℕ →₀ ℚ) (hw : w ≠ 0) : ∃ a : R_119, R_119.rep a w = v := by
  obtain ⟨m, hm, hmax⟩ :=
    w.support.exists_max_image id (Finsupp.support_nonempty_iff.mpr hw)
  have hwm : w m ≠ 0 := Finsupp.mem_support_iff.mp hm
  set b : R_119 := ∑ k ∈ v.support, v k • R_119.y ^ k with hb_def
  have hb : R_119.rep b (Finsupp.single 0 (1 : ℚ)) = v := by
    rw [hb_def, map_sum, LinearMap.sum_apply]
    conv_rhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_pow, R_119.rep_y, shiftR_pow_single,
      Finsupp.smul_single, smul_eq_mul, mul_one, Nat.zero_add]
  refine ⟨(w m)⁻¹ • (b * R_119.x ^ m), ?_⟩
  rw [map_smul, LinearMap.smul_apply, map_mul, mul_apply_eq_comp, map_pow, R_119.rep_x,
    shiftL_pow_apply_max w m (fun k hk => hmax k hk)]
  rw [show Finsupp.single (0 : ℕ) (w m) = w m • Finsupp.single (0 : ℕ) (1 : ℚ) by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
  rw [map_smul, hb, smul_smul, inv_mul_cancel₀ hwm, one_smul]

end R_119.NF

/-! ### `J(R_119) = 0` -/

end DartLean
