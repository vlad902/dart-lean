module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.RingProperties.P_157.Def
public import Mathlib.GroupTheory.DedekindFinite

@[expose] public section

namespace DartLean

/-! # A left UGP ring whose centre is not UGP

`R_100238 = [[ℤ/25, ℤ/5], [0, ℤ]]`, with `ℤ/25` acting on `ℤ/5` through reduction mod `5` and
`ℤ` acting by multiplication.

* `R_100238` is **left UGP** (`P_157_left_R_100238`): if `x = r y` and `y = s x`,
  the unit `u = [[u₁, n], [0, u₃]]`
  with `u₁ = r₁` (or `1` when `r₁ ∈ 5ℤ/25`, which forces `x₁ = y₁ = 0`), `u₃ = ±1` and a suitable
  off-diagonal `n` satisfies `x = u y`.
* The centre is `{[[a, 0], [0, n]] : a ≡ n mod 5} ≅ ℤ/25 ×_{𝔽₅} ℤ`, and it is **not** UGP
  (`not_P_157_left_R_100239`): `b = [[5, 0], [0, 0]]` and `a = [[10, 0], [0, 0]] = 2b` generate the same
  ideal (`b = 3a`), but a central unit `u` with `a = u b` would have `u₁ ≡ 2 mod 5` and
  `u₃ = ±1 ≡ u₁ mod 5`, impossible.

Hence `MP_10 P_157` fails (`not_MP_10_of`). -/

namespace R_100238

/-- Reduction `ℤ/25 → ℤ/5`. -/
abbrev red : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)

/-- The off-diagonal bimodule `ℤ/5`, as a `(ℤ/25, ℤ)`-bimodule. -/
def N : Type := ZMod 5

instance : AddCommGroup N := inferInstanceAs (AddCommGroup (ZMod 5))
instance : Module (ZMod 5) N := inferInstanceAs (Module (ZMod 5) (ZMod 5))
instance : Module (ZMod 25) N := Module.compHom N red
noncomputable instance : Module ℤᵐᵒᵖ N :=
  Module.compHom N ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)
instance : SMulCommClass (ZMod 25) ℤᵐᵒᵖ N where
  smul_comm a z n := by
    change red a * ((MulOpposite.unop z) • (show ZMod 5 from n)) =
      (MulOpposite.unop z) • (red a * (show ZMod 5 from n))
    rw [zsmul_eq_mul, zsmul_eq_mul]
    ring

end R_100238

/-- **R_100238**: the ring `[[ℤ/25, ℤ/5], [0, ℤ]]`. -/
abbrev R_100238 : Type := Triangular (ZMod 25) ℤ R_100238.N

/-- **R_100239**: the centre of `R_100238`, `≅ ℤ/25 ×_{𝔽₅} ℤ`. -/
abbrev R_100239 : Type := Subring.center R_100238

namespace R_100238

theorem smul_eq (a : ZMod 25) (n : N) :
    (show ZMod 5 from a • n) = red a * (show ZMod 5 from n) := rfl

theorem op_smul_eq (z : ℤ) (n : N) :
    (show ZMod 5 from (MulOpposite.op z : ℤᵐᵒᵖ) • n) = (z : ZMod 5) * (show ZMod 5 from n) :=
  zsmul_eq_mul _ _

/-- The finite core of the argument, on the `ℤ/25`-corner and the off-diagonal entry. Here
`β, γ` are the reductions of the `ℤ`-corners of `y`, `x`. -/
theorem key (a a' r₁ s₁ : ZMod 25) (m m' r₂ s₂ β γ : ZMod 5) (hβγ : β = 0 → γ = 0)
    (ha : a = r₁ * a') (ha' : a' = s₁ * a) (hm : m = red r₁ * m' + β * r₂)
    (hm' : m' = red s₁ * m + γ * s₂) :
    ∃ u₁ : ZMod 25, IsUnit u₁ ∧ ∃ n : ZMod 5, a = u₁ * a' ∧ m = red u₁ * m' + β * n := by
  by_cases h₁ : red r₁ = 0
  · have hr : ∀ r s a : ZMod 25, red r = 0 → a = r * s * a → a = 0 := by decide +kernel
    have ha0 : a = 0 := hr r₁ s₁ a h₁ (by rw [mul_assoc, ← ha', ha])
    have ha'0 : a' = 0 := by rw [ha', ha0, mul_zero]
    refine ⟨1, isUnit_one, ?_⟩
    by_cases hβ : β = 0
    · have hγ := hβγ hβ
      have hm0 : m = 0 := by rw [hm, h₁, hβ]; ring
      have hm'0 : m' = 0 := by rw [hm', hm0, hγ]; ring
      exact ⟨0, by rw [ha0, ha'0, mul_zero], by rw [hm0, hm'0, hβ]; ring⟩
    · obtain ⟨w, hw⟩ : ∃ w, β * w = 1 := by
        have : ∀ β : ZMod 5, β ≠ 0 → ∃ w, β * w = 1 := by decide
        exact this β hβ
      refine ⟨w * (m - m'), by rw [ha0, ha'0, mul_zero], ?_⟩
      rw [map_one, ← mul_assoc, hw]
      ring
  · obtain ⟨v, hv⟩ : ∃ v, r₁ * v = 1 := by
      have : ∀ r : ZMod 25, red r ≠ 0 → ∃ v, r * v = 1 := by decide +kernel
      exact this r₁ h₁
    exact ⟨r₁, IsUnit.of_mul_eq_one _ hv, r₂, ha, hm⟩

/-- The `ℤ`-corner: `b = r b'` and `b' = s b` give a unit `u` of `ℤ` with `b = u b'`. -/
theorem keyZ (b b' r s : ℤ) (hb : b = r * b') (hb' : b' = s * b) :
    ∃ u : ℤ, IsUnit u ∧ b = u * b' := by
  by_cases h : b' = 0
  · exact ⟨1, isUnit_one, by rw [hb, h, mul_zero, mul_zero]⟩
  · refine ⟨r, ?_, hb⟩
    have hsr : s * r = 1 := by
      have : b' = (s * r) * b' := by rw [mul_assoc, ← hb, ← hb']
      exact (mul_eq_right₀ h).mp this.symm
    exact IsUnit.of_mul_eq_one s (by rw [mul_comm, hsr])

end R_100238

/-- **`[[ℤ/25, ℤ/5], [0, ℤ]]` is left UGP.** -/
theorem P_157_left_R_100238 : P_157.left R_100238 := by
  intro x y hxy
  obtain ⟨r, hr⟩ : ∃ r, x = r * y := by
    have : x ∈ {z : R_100238 | ∃ r, z = r * x} := ⟨1, (one_mul x).symm⟩
    rw [hxy] at this
    exact this
  obtain ⟨s, hs⟩ : ∃ s, y = s * x := by
    have : y ∈ {z : R_100238 | ∃ r, z = r * y} := ⟨1, (one_mul y).symm⟩
    rw [← hxy] at this
    exact this
  obtain ⟨a, b, m, rfl⟩ : ∃ a b m, x = Triangular.mk a b m := ⟨_, _, _, (x.mk_fst_snd).symm⟩
  obtain ⟨a', b', m', rfl⟩ : ∃ a b m, y = Triangular.mk a b m := ⟨_, _, _, (y.mk_fst_snd).symm⟩
  obtain ⟨r₁, r₃, r₂, rfl⟩ : ∃ a b m, r = Triangular.mk a b m := ⟨_, _, _, (r.mk_fst_snd).symm⟩
  obtain ⟨s₁, s₃, s₂, rfl⟩ : ∃ a b m, s = Triangular.mk a b m := ⟨_, _, _, (s.mk_fst_snd).symm⟩
  rw [Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff] at hr hs
  obtain ⟨ha, hb, hm⟩ := hr
  obtain ⟨ha', hb', hm'⟩ := hs
  have hm₀ : (show ZMod 5 from m) = R_100238.red r₁ * (show ZMod 5 from m') +
      (b' : ZMod 5) * (show ZMod 5 from r₂) := by
    rw [hm]
    exact congrArg₂ (· + ·) (R_100238.smul_eq _ _) (R_100238.op_smul_eq _ _)
  have hm'₀ : (show ZMod 5 from m') = R_100238.red s₁ * (show ZMod 5 from m) +
      (b : ZMod 5) * (show ZMod 5 from s₂) := by
    rw [hm']
    exact congrArg₂ (· + ·) (R_100238.smul_eq _ _) (R_100238.op_smul_eq _ _)
  have hβγ : (b' : ZMod 5) = 0 → (b : ZMod 5) = 0 := fun h => by
    rw [hb, Int.cast_mul, h, mul_zero]
  obtain ⟨u₁, hu₁, n, hau, hmu⟩ := R_100238.key a a' r₁ s₁ m m' r₂ s₂ _ _ hβγ ha ha' hm₀ hm'₀
  obtain ⟨u₃, hu₃, hbu⟩ := R_100238.keyZ b b' r₃ s₃ hb hb'
  refine ⟨Triangular.mk u₁ u₃ (show R_100238.N from n), ?_, ?_⟩
  · rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, Triangular.fst_mk]
    exact Prod.isUnit_iff.mpr ⟨hu₁, hu₃⟩
  · rw [Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
    refine ⟨hau, hbu, ?_⟩
    change (show ZMod 5 from m) =
      (show ZMod 5 from u₁ • m' + (MulOpposite.op b' : ℤᵐᵒᵖ) • (show R_100238.N from n))
    rw [hmu]
    exact (congrArg₂ (· + ·) (R_100238.smul_eq _ _) (R_100238.op_smul_eq _ _)).symm

namespace R_100238

/-! ### The centre -/

/-- `[[5k, 0], [0, 0]]` is central. -/
theorem mk_five_mem_center (k : ZMod 25) :
    Triangular.mk (5 * k) (0 : ℤ) (0 : N) ∈ Subring.center R_100238 := by
  refine Subring.mem_center_iff.mpr fun q => ?_
  obtain ⟨a', b', m', rfl⟩ : ∃ a b m, q = Triangular.mk a b m := ⟨_, _, _, (q.mk_fst_snd).symm⟩
  rw [Triangular.mk_mul_mk, Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
  refine ⟨mul_comm _ _, by rw [mul_zero, zero_mul], ?_⟩
  change (show ZMod 5 from a' • (0 : N) + (MulOpposite.op 0 : ℤᵐᵒᵖ) • m') =
    (show ZMod 5 from (5 * k) • m' + (MulOpposite.op b' : ℤᵐᵒᵖ) • (0 : N))
  rw [smul_zero, smul_zero, MulOpposite.op_zero, zero_smul, add_zero, add_zero, smul_eq,
    map_mul, show red 5 = 0 by decide +kernel, zero_mul, zero_mul]
  rfl

end R_100238

open R_100238 in
/-- **The centre `R_100239` of `R_100238` is not UGP.** -/
theorem not_P_157_left_R_100239 : ¬ P_157.left R_100239 := by
  intro h
  let b : R_100239 := ⟨_, mk_five_mem_center 1⟩
  let a : R_100239 := ⟨_, mk_five_mem_center 2⟩
  have hab : a = 2 * b := by
    apply Subtype.ext
    change Triangular.mk (5 * 2) (0 : ℤ) (0 : N) = (2 : R_100238) * Triangular.mk (5 * 1) 0 0
    rw [show (2 : R_100238) = Triangular.mk 2 2 0 by
      rw [show (2 : R_100238) = 1 + 1 from one_add_one_eq_two.symm, ← Triangular.mk_one_one_zero,
        Triangular.mk_add_mk, one_add_one_eq_two, one_add_one_eq_two, add_zero],
      Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
    refine ⟨by decide, by rw [mul_zero], ?_⟩
    rw [smul_zero, MulOpposite.op_zero, zero_smul, add_zero]
  have hba : b = 3 * a := by
    apply Subtype.ext
    change Triangular.mk (5 * 1) (0 : ℤ) (0 : N) = (3 : R_100238) * Triangular.mk (5 * 2) 0 0
    rw [show (3 : R_100238) = Triangular.mk 3 3 0 by
      rw [show (3 : R_100238) = 1 + 1 + 1 by norm_num, ← Triangular.mk_one_one_zero,
        Triangular.mk_add_mk, Triangular.mk_add_mk, add_zero, add_zero]
      norm_num,
      Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff]
    refine ⟨by decide, by rw [mul_zero], ?_⟩
    rw [smul_zero, MulOpposite.op_zero, zero_smul, add_zero]
  have hset : {x : R_100239 | ∃ r, x = r * a} = {x | ∃ r, x = r * b} := by
    ext x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * 2, by rw [hab, mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * 3, by rw [hba, mul_assoc]⟩
  obtain ⟨u, hu, hau⟩ := h a b hset
  -- the unit `u` has `ℤ`-corner `±1`
  have hu' : IsUnit (u : R_100238) := hu.map (Subring.center R_100238).subtype
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hu'
  have hu₃ : (u : R_100238).fst.2 = 1 ∨ (u : R_100238).fst.2 = -1 :=
    Int.isUnit_iff.mp (Prod.isUnit_iff.mp hu').2
  -- centrality of `u` against `[[0, 1], [0, 0]]`: `red u₁ = u₃ mod 5`
  have hcen : red (u : R_100238).fst.1 = ((u : R_100238).fst.2 : ZMod 5) := by
    have hc := (Subring.mem_center_iff.mp u.property) (Triangular.mk 0 0 (show N from (1 : ZMod 5)))
    rw [← Triangular.mk_fst_snd (u : R_100238), Triangular.mk_mul_mk,
      Triangular.mk_mul_mk, Triangular.mk_eq_mk_iff] at hc
    have h3 := hc.2.2
    rw [zero_smul, zero_add, MulOpposite.op_zero, zero_smul, add_zero] at h3
    have h3' : ((u : R_100238).fst.2 : ZMod 5) * (1 : ZMod 5) =
        red (u : R_100238).fst.1 * (1 : ZMod 5) :=
      (op_smul_eq _ _).symm.trans
        ((congrArg (fun n : N => (show ZMod 5 from n)) h3).trans (smul_eq _ _))
    rw [mul_one, mul_one] at h3'
    exact h3'.symm
  -- `a = u b` on the `ℤ/25`-corner: `10 = u₁ · 5`
  have h10 : (10 : ZMod 25) = (u : R_100238).fst.1 * 5 := by
    have := congrArg (fun z : R_100239 => (z : R_100238).fst.1) hau
    simp only [Subring.coe_mul, Triangular.fst_mul, Prod.fst_mul] at this
    change (Triangular.mk (5 * 2) (0 : ℤ) (0 : N)).fst.1 =
      (u : R_100238).fst.1 * (Triangular.mk (5 * 1) (0 : ℤ) (0 : N)).fst.1 at this
    rw [Triangular.fst_mk, Triangular.fst_mk] at this
    rw [show (10 : ZMod 25) = 5 * 2 by decide]
    exact this.trans (by simp)
  have h2 : red (u : R_100238).fst.1 = 2 := by
    have : ∀ u : ZMod 25, (10 : ZMod 25) = u * 5 → red u = 2 := by decide +kernel
    exact this _ h10
  rw [h2] at hcen
  rcases hu₃ with h | h <;> rw [h] at hcen <;> revert hcen <;> decide

end DartLean
