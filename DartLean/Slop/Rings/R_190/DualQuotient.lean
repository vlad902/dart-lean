module

public import DartLean.Slop.Rings.R_190.Def
public import Mathlib.Algebra.DualNumber

@[expose] public section

open CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace DartLean

variable {prm : R_190.Param}

/-! # A dual-number quotient of `RING_000190`

`R_190 = T/P` maps onto the dual numbers `ℚ(X)[ε]`, `ε² = 0`, by sending `A ↦ ε` and `B ↦ 0`
and the copy of `ℚ(X)` identically.  **Every** generator of Rowen's ideal `P` dies: the six named
families each contain either two letters (`A²`, `B²`, `AwA`) — killed by `ε² = 0` — or a `B`, and
the `k`-indexed families are products of `B X⁻ʲ A`'s, all of which contain a `B`.

This one quotient settles the two "small" `R_190` cells:

* it shows `a = π A ≠ 0`, so `a² = 0` refutes **`PROP_000010` (reduced)**;
* its kernel is a proper two-sided ideal that is not semiprime (`ε · D · ε = 0` while `ε ≠ 0`),
  which refutes **`PROP_000016` (fully semiprime)**.  DART's own reason names the quotient
  `F[x,y]/(x,y)²`; `F[ε]` is its (smaller, and equally valid) one-variable version.
-/

/-- `ℚ(X)[ε]`, the dual numbers over `ℚ(X)`. -/
abbrev D190 : Type := DualNumber (RatFunc ℚ)

/-- `ℚ⟨A, B⟩ → ℚ(X)[ε]`, `A ↦ ε`, `B ↦ 0`. -/
noncomputable def dg_190 : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] D190 :=
  FreeAlgebra.lift ℚ (fun i : Fin 2 => if i = 0 then (DualNumber.eps : D190) else 0)

theorem d_190_sq : spanE_190 ≫ RingCat.ofHom (algebraMap (RatFunc ℚ) D190)
    = spanG_190 ≫ RingCat.ofHom dg_190.toRingHom := by
  refine RingCat.hom_ext (RingHom.ext fun q => ?_)
  change algebraMap (RatFunc ℚ) D190 (algebraMap ℚ (RatFunc ℚ) q)
      = dg_190 (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) q)
  rw [AlgHom.commutes, RingHom.map_rat_algebraMap]

/-- The map `T → ℚ(X)[ε]`. -/
noncomputable def dHom_190 : Tcat_190 ⟶ RingCat.of D190 :=
  pushout.desc (RingCat.ofHom (algebraMap (RatFunc ℚ) D190))
    (RingCat.ofHom dg_190.toRingHom) d_190_sq

/-- The map `T → ℚ(X)[ε]`, as a ring homomorphism. -/
noncomputable def d_190 : T190sub →+* D190 := dHom_190.hom

theorem d_190_ιE (x : RatFunc ℚ) : d_190 (ιE_190 x) = algebraMap (RatFunc ℚ) D190 x :=
  congrArg (fun f : RingCat.of (RatFunc ℚ) ⟶ RingCat.of D190 => f.hom x)
    (pushout.inl_desc (RingCat.ofHom (algebraMap (RatFunc ℚ) D190))
      (RingCat.ofHom dg_190.toRingHom) d_190_sq)

theorem d_190_ιG (x : FreeAlgebra ℚ (Fin 2)) : d_190 (ιG_190 x) = dg_190 x :=
  congrArg (fun f : RingCat.of (FreeAlgebra ℚ (Fin 2)) ⟶ RingCat.of D190 => f.hom x)
    (pushout.inr_desc (RingCat.ofHom (algebraMap (RatFunc ℚ) D190))
      (RingCat.ofHom dg_190.toRingHom) d_190_sq)

@[simp] theorem d_190_A : d_190 A_190 = DualNumber.eps := by
  rw [A_190, d_190_ιG, dg_190]; simp

@[simp] theorem d_190_B : d_190 B_190 = 0 := by
  rw [B_190, d_190_ιG, dg_190]; simp

@[simp] theorem d_190_bxa (k : ℕ) : d_190 (bxa_190 k) = 0 := by
  simp [bxa_190]

theorem d_190_gens {p : T190sub} (hp : p ∈ gens_190 prm) : d_190 p = 0 := by
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl | rfl <;> simp [DualNumber.eps_mul_eps]
  · obtain ⟨w, -, -, rfl⟩ := hp
    rw [map_mul, map_mul, d_190_A, d_190_ιE]
    rw [show (DualNumber.eps : D190) * algebraMap (RatFunc ℚ) D190 w =
      algebraMap (RatFunc ℚ) D190 w * DualNumber.eps from (Algebra.commutes w _).symm,
      mul_assoc, DualNumber.eps_mul_eps, mul_zero]
  · obtain ⟨w, -, -, rfl⟩ := hp; simp
  · obtain ⟨w, -, -, rfl⟩ := hp; simp
  · obtain ⟨q, -, -, rfl⟩ := hp; simp
  · obtain ⟨k, -, l, -, hlen, rfl⟩ := hp
    have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    obtain ⟨j, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp

theorem P_190_le_ker_d {p : T190sub} (hp : p ∈ P_190 prm) : d_190 p = 0 := by
  induction hp using TwoSidedIdeal.span_induction with
  | mem x hx => exact d_190_gens hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | left_absorb a x _ hx => simp [hx]
  | right_absorb x b _ hx => simp [hx]

/-- The dual-number quotient `R_190 ↠ ℚ(X)[ε]`. -/
noncomputable def dQ_190 (prm : R_190.Param) : (R_190 prm) →+* D190 :=
  RingCon.lift _ d_190 (by
    intro a b hab
    have hm : a - b ∈ P_190 prm := by rwa [TwoSidedIdeal.rel_iff] at hab
    have h2 := P_190_le_ker_d hm
    rw [map_sub, sub_eq_zero] at h2
    exact h2)

@[simp] theorem dQ_190_π (prm : R_190.Param) (x : T190sub) : dQ_190 prm (π_190 prm x) = d_190 x := rfl

theorem eps_ne_zero_D190 : (DualNumber.eps : D190) ≠ 0 := by
  intro h
  have h2 := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
  exact one_ne_zero h2

/-- `A` survives in `R_190`. -/
theorem a_R190_ne_zero (prm : R_190.Param) : a_R190 prm ≠ 0 := by
  intro h
  have h2 : dQ_190 prm (a_R190 prm) = 0 := by rw [h, map_zero]
  rw [a_R190, dQ_190_π, d_190_A] at h2
  exact eps_ne_zero_D190 h2

end DartLean
