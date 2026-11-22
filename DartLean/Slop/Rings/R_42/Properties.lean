module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.Rings.R_42.RightSocle
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Polynomial.CoeffVanishTwisted
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Completion.LinearCompactComplete
public import DartLean.Slop.RingProperties.P_178.MetaRefutations
public import DartLean.RingProperties.P_32.Def
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.Rings.R_42.P_176

@[expose] public section

/-! # `R_42`: ring-property facts

Proofs of `P_m` facts about `R_42` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

namespace R_42

variable {k : Type u} [Field k]

/-- Lam's ring is semicommutative: `a b = 0 → a x b = 0`.  With `a = (a₀, a₁)`, `b = (b₀, b₁)`,
`a b = 0` reads `a₀b₀ = 0` and `a₀b₁ + a₁ b₀(0) = 0`; either `a₀ = 0` (then `a₁ b₀(0) = 0`
kills the tail of `a x b`) or `b₀ = 0` (then `a₀ b₁ = 0` does). -/
theorem semicommutative : P_32 (Lam k) := by
  intro a b hab x
  obtain ⟨a0, a1, rfl⟩ : ∃ p q : PowerSeries k, a = pair p q := ⟨_, _, (pair_fst_snd a).symm⟩
  obtain ⟨b0, b1, rfl⟩ : ∃ p q : PowerSeries k, b = pair p q := ⟨_, _, (pair_fst_snd b).symm⟩
  obtain ⟨x0, x1, rfl⟩ : ∃ p q : PowerSeries k, x = pair p q := ⟨_, _, (pair_fst_snd x).symm⟩
  rw [pair_mul, pair_eq_zero_iff] at hab
  obtain ⟨h1, h2⟩ := hab
  rw [pair_mul, pair_mul, pair_eq_zero_iff]
  refine ⟨by linear_combination x0 * h1, ?_⟩
  rcases mul_eq_zero.mp h1 with h | h
  · subst h
    simp only [zero_mul, zero_add] at h2 ⊢
    linear_combination (eps k x0) * h2
  · subst h
    simp only [map_zero, mul_zero, add_zero] at h2 ⊢
    linear_combination x0 * h2

end R_42

/-- `RING_000042` is semicommutative (`PROP_000032`). -/
@[dart_ring_property]
theorem P_32_R_42 (prm : R_42.Param.{u}) : P_32 (R_42 prm) :=
  R_42.semicommutative (k := prm.k)

end

section

namespace R_42

variable {k : Type u} [Field k]

/-- In Lam's ring every commutator has zero `k⟦X⟧`-component (the quotient `k⟦X⟧` is
commutative), hence lies in the square-zero ideal `0 ⊕ k⟦X⟧y`, so commutators square to zero. -/
theorem comm_sq_zero (x y : Lam k) : (x * y - y * x) * (x * y - y * x) = 0 := by
  set z := x * y - y * x with hz
  have hf : TrivSqZeroExt.fst z = 0 := by
    rw [hz, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, mul_comm,
      sub_self]
  rw [← pair_fst_snd z, hf, pair_mul, pair_eq_zero_iff]
  simp

end R_42

/-- `RING_000042` is a PI ring (`PROP_000051`): it satisfies `(xy - yx)² = 0`. -/
@[dart_ring_property]
theorem P_51_R_42 (prm : R_42.Param.{u}) : P_51 (R_42 prm) :=
  P51.P_51_of_comm_sq_zero (R := R_42 prm) (R_42.comm_sq_zero (k := prm.k))

end

section

/-! ### `RING_000042` is left Noetherian (`PROP_000064`, left)

`A = k[[x]]` acts on `R = A ⋉ M` from the left, componentwise, and `(a • r) s = a • (r s)`; so
every left ideal of `R` is an `A`-submodule of `R ≅ A ⊕ A`, a Noetherian `A`-module (`A` is a
DVR).  Hence `R` is a left Noetherian ring (`isNoetherian_of_tower`). -/

namespace R_42

open R_42

variable {k : Type*} [Field k]

theorem smul_mul (a : PowerSeries k) (x y : Lam k) : (a • x) * y = a • (x * y) := by
  have h1 : a • x = pair (a * x.fst) (a * x.snd.val) := rfl
  have h2 : a • (x * y) = pair (a * (x * y).fst) (a * (x * y).snd.val) := rfl
  rw [h1, h2, ← pair_fst_snd y, pair_mul, ← pair_fst_snd x, pair_mul]
  simp only [fst_pair, snd_val_pair, pair_inj]
  constructor <;> ring

theorem isNoetherian_lam : IsNoetherianRing (Lam k) := by
  have : IsScalarTower (PowerSeries k) (Lam k) (Lam k) := ⟨fun a x y => by
    rw [smul_eq_mul, smul_eq_mul, smul_mul]⟩
  have : IsNoetherian (PowerSeries k) (Tail k) :=
    inferInstanceAs (IsNoetherian (PowerSeries k) (PowerSeries k))
  have : IsNoetherian (PowerSeries k) (Lam k) :=
    inferInstanceAs (IsNoetherian (PowerSeries k) (PowerSeries k × Tail k))
  exact isNoetherian_of_tower (PowerSeries k) this

end R_42

/-- **`RING_000042` is left Noetherian** (`PROP_000064`). -/
@[dart_ring_property]
theorem P_64_left_R_42 (prm : R_42.Param.{u}) : P_64.left (R_42 prm) :=
  R_42.isNoetherian_lam (k := prm.k)

end

section

/-! ### `RING_000042` is left nonsingular (`PROP_000073`, left)

For `x ≠ 0` and `r = (c, n)`, `r x = (c x₀, c x₁ + n·x₀(0))` vanishes only if `c = 0`
(`k[[x]]` is a domain and `x₀ ≠ 0` or `x₁ ≠ 0` — when `x₀ = 0` the second component is `c x₁`).
So `l(x) ⊆ 0 ⋉ M`, which misses the nonzero left ideal `R·x = {(c X, 0)}`; no nonzero element has
an essential left annihilator. -/

/-- **`RING_000042` is left nonsingular** (`PROP_000073`). -/
@[dart_ring_property]
theorem P_73_left_R_42 (prm : R_42.Param.{u}) : P_73.left (R_42 prm) := by
  change IsLeftNonsingular (R_42.Lam prm.k)
  intro x hx
  by_contra hx0
  have hK : Ideal.span {R_42.xElt prm.k} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have := congrArg TrivSqZeroExt.fst h
    exact PowerSeries.X_ne_zero this
  apply hx _ hK
  rw [eq_bot_iff]
  rintro r ⟨hr1, hr2⟩
  rw [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hr1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr2
  rw [Submodule.mem_bot]
  rw [← R_42.pair_fst_snd c, ← R_42.pair_fst_snd x, R_42.xElt, R_42.pair_mul, R_42.pair_mul,
    R_42.pair_eq_zero_iff] at hr1
  have hX : (PowerSeries.X : PowerSeries prm.k) ≠ 0 := PowerSeries.X_ne_zero
  simp only [R_42.eps_apply, PowerSeries.constantCoeff_X, map_zero, mul_zero, add_zero] at hr1
  obtain ⟨h1, h2⟩ := hr1
  have hcX : c.fst * PowerSeries.X = 0 := by
    by_cases hx1 : x.fst = 0
    · rw [hx1, PowerSeries.constantCoeff_zero, map_zero, mul_zero, add_zero] at h2
      have hx2 : x.snd.val ≠ 0 := by
        intro h
        apply hx0
        rw [← R_42.pair_fst_snd x, hx1, h]
        rfl
      exact (mul_eq_zero.mp h2).resolve_right hx2
    · exact (mul_eq_zero.mp h1).resolve_right hx1
  rw [← R_42.pair_fst_snd c, R_42.xElt, R_42.pair_mul, hcX, R_42.pair_eq_zero_iff]
  simp

end

section

/-! ## `R_42` is not right co-Hopfian

DaRT: *"`x` has right annihilator `0`, but is not a unit since `y` annihilates it on the left."*
DaRT records `PROP_000083` `has_on_left = None` (no cell) and `has_on_right = False` for
`RING_000042`, so only `P_83.right` is formalized here.

`P_83.right R = P_83.left Rᵐᵒᵖ`: unwinding the `ᵐᵒᵖ` swap, this says `∀ a : R, (∀ b : R,
a * b = 0 → b = 0) → IsUnit a` — DaRT's right-handed statement as written.  The witness is
`x = x_42 prm` (DaRT's `x`): `R_42.eq_zero_of_xElt_mul_eq_zero` and `R_42.not_isUnit_xElt`
(`DartLean/Slop/Rings/R_42/Def.lean`) supply the two halves. -/

/-- **`PROP_000083` ("co-Hopfian") fails for `RING_000042` on the right.** -/
@[dart_ring_property]
theorem not_P_83_right_R_42 (prm : R_42.Param.{u}) : ¬ P_83.right (R_42 prm) := by
  intro h
  have hunit_op : IsUnit (MulOpposite.op (x_42 prm)) := by
    refine h (MulOpposite.op (x_42 prm)) (fun y hy => ?_)
    have hy' : x_42 prm * y.unop = 0 := by
      have hy2 := congrArg MulOpposite.unop hy
      rwa [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at hy2
    have hy0 : y.unop = 0 := R_42.eq_zero_of_xElt_mul_eq_zero hy'
    rw [← MulOpposite.op_unop y, hy0, MulOpposite.op_zero]
  exact R_42.not_isUnit_xElt (isUnit_op.mp hunit_op)

namespace R_42

/-- `y` left-annihilates every element `a + by` with `a(0) = 0`. -/
theorem yElt_mul_eq_zero {k : Type u} [Field k] (z : Lam k)
    (h : PowerSeries.constantCoeff (TrivSqZeroExt.fst z) = 0) : yElt k * z = 0 := by
  rw [← pair_fst_snd z, yElt, pair_mul, pair_eq_zero_iff]
  simp [h]

end R_42

/-- **`PROP_000083` ("co-Hopfian") holds for `RING_000042` on the left**: if `x` is a nonunit then
`x ∈ J`, i.e. `x = a + by` with `a(0) = 0`, and `y x = 0` with `y ≠ 0`; so `l(x) = 0` forces `x`
to be a unit. -/
@[dart_ring_property]
theorem P_83_left_R_42 (prm : R_42.Param.{u}) : P_83.left (R_42 prm) := by
  intro x hx
  by_contra hu
  have hu' : PowerSeries.constantCoeff (TrivSqZeroExt.fst (x : R_42.Lam prm.k)) = 0 := by
    by_contra h
    exact hu ((R_42.isUnit_iff_constantCoeff_ne_zero (k := prm.k) x).mpr h)
  have := hx (y_42 prm) (R_42.yElt_mul_eq_zero (k := prm.k) x hu')
  change R_42.yElt prm.k = 0 at this
  rw [R_42.yElt, ← R_42.pair_zero, R_42.pair_inj] at this
  exact one_ne_zero this.2

end

section

/-! ### `RING_000042` has an essential right socle (`PROP_000101` on the right)

The right socle of Lam's ring `k⟦x⟧ ⊕ k⟦x⟧·y` is `k⟦x⟧·y` (`R_42.socle_op_eq_opTail`).  It meets
every nonzero right ideal: if `a + by ≠ 0` lies in it, then either `a = 0` and `by` is already
in `k⟦x⟧·y`, or `(a + by)·y = ay ≠ 0` is. -/

namespace R_42

variable {k : Type u} [Field k]

/-- **`k⟦x⟧·y` is an essential right ideal of Lam's ring.** -/
theorem isEssential_opTail : IsEssential (opTail k) := by
  intro I hI
  obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  rcases eq_or_ne (TrivSqZeroExt.fst z.unop) 0 with ha | ha
  · intro hbot
    have := hbot ▸ (Submodule.mem_inf.mpr ⟨(mem_opTail.mpr ha : z ∈ opTail k), hzI⟩)
    exact hz0 ((Submodule.mem_bot _).mp this)
  · set w : (Lam k)ᵐᵒᵖ := MulOpposite.op (yElt k) * z
    have hw : w.unop = pair 0 (TrivSqZeroExt.fst z.unop) := by
      change z.unop * yElt k = _
      rw [← pair_fst_snd z.unop, yElt, pair_mul]
      simp
    have hwI : w ∈ I := I.smul_mem _ hzI
    have hwT : w ∈ opTail k := by rw [mem_opTail, hw, fst_pair]
    intro hbot
    have := hbot ▸ (Submodule.mem_inf.mpr ⟨hwT, hwI⟩)
    have hw0 : w.unop = 0 := by rw [(Submodule.mem_bot _).mp this]; rfl
    rw [hw, pair_eq_zero_iff] at hw0
    exact ha hw0.2

end R_42

/-- **`PROP_000101` (essential socle) holds for `RING_000042` on the right.** -/
@[dart_ring_property]
theorem P_101_right_R_42 (prm : R_42.Param.{u}) : P_101.right (R_42 prm) := by
  change IsEssential (Ring.socle (R_42.Lam prm.k)ᵐᵒᵖ)
  rw [R_42.socle_op_eq_opTail]
  exact R_42.isEssential_opTail

end

section

/-! ### `RING_000042` is Armendariz (`PROP_000155`)

`R = A ⋉ M` with `A = k[[x]]`, `M = k[[x]]·y`, `(a, m)(b, n) = (ab, an + m·b(0))`.  Let `fg = 0`
in `R[t]`.

* If some coefficient of `g` has nonzero `A`-part, then (`A[t]` a domain) every coefficient of
  `f` lies in `0 ⋉ M`; for such `u = (0, m)`, `(us).snd = m · s₀(0)`, so `Σ fᵢ.snd tⁱ` times
  `Σ gⱼ.fst(0) tʲ` is `0` in `A[t]`: either `f = 0`, or every `gⱼ.fst(0) = 0` and then every
  `fᵢ gⱼ = (0, fᵢ.snd · gⱼ.fst(0)) = 0`.
* Otherwise every coefficient of `g` lies in `0 ⋉ M`, and `(us).snd = u.fst · s.snd`; if some
  coefficient of `f` has nonzero `A`-part this forces `g = 0`, and if none does, all products of
  two elements of `0 ⋉ M` vanish.

Each step is `McCoy.coeff_vanish_twisted`. -/



namespace R_42

open Polynomial R_42

variable {k : Type*} [Field k]

/-- `fst` as an additive map. -/
noncomputable def fstA : Lam k →+ PowerSeries k :=
  AddMonoidHom.mk' TrivSqZeroExt.fst (fun _ _ => rfl)

/-- The `y`-coefficient as an additive map. -/
noncomputable def sndA : Lam k →+ PowerSeries k :=
  AddMonoidHom.mk' (fun z => z.snd.val) (fun _ _ => rfl)

/-- `z ↦ z.fst(0)`, as an element of `k[[x]]`. -/
noncomputable def epsA : Lam k →+ PowerSeries k :=
  AddMonoidHom.mk' (fun z => eps k z.fst) (fun a b => by simp [TrivSqZeroExt.fst_add])

@[simp] theorem fstA_apply (z : Lam k) : fstA z = z.fst := rfl
@[simp] theorem sndA_apply (z : Lam k) : sndA z = z.snd.val := rfl
@[simp] theorem epsA_apply (z : Lam k) : epsA z = eps k z.fst := rfl

theorem ext' {u v : Lam k} (h1 : u.fst = v.fst) (h2 : u.snd.val = v.snd.val) : u = v := by
  rw [← pair_fst_snd u, ← pair_fst_snd v, h1, h2]

theorem eq_zero_of {u : Lam k} (h1 : u.fst = 0) (h2 : u.snd.val = 0) : u = 0 :=
  ext' h1 h2

/-- If all coefficients of `f` lie in `0 ⋉ M` and `fg = 0`, every `fᵢ gⱼ` vanishes. -/
theorem key_left {f g : Polynomial (Lam k)} (hfg : f * g = 0) (hf : ∀ i, (f.coeff i).fst = 0)
    (i j : ℕ) : f.coeff i * g.coeff j = 0 := by
  by_cases hg : ∃ j₁, epsA (g.coeff j₁) ≠ 0
  · obtain ⟨j₁, hj₁⟩ := hg
    have hs : ∀ i, sndA (f.coeff i) = 0 :=
      McCoy.coeff_vanish_twisted sndA epsA sndA (fun u => u.fst = 0) (fun _ => True)
        (fun u s hu _ => by
          simp only [sndA_apply, epsA_apply]
          rw [DartLean.R_42.snd_mul', hu, zero_mul, zero_add, mul_comm]) hf (fun _ => trivial) hfg hj₁
    have : f.coeff i = 0 := eq_zero_of (hf i) (hs i)
    rw [this, zero_mul]
  · push Not at hg
    refine eq_zero_of ?_ ?_
    · rw [DartLean.R_42.fst_mul', hf i, zero_mul]
    · rw [DartLean.R_42.snd_mul', hf i, zero_mul, zero_add]
      have := hg j
      simp only [epsA_apply] at this
      rw [this, mul_zero]

/-- **`RING_000042` is Armendariz** (`PROP_000155`). -/
theorem P_155_lam : P_155 (Lam k) := by
  intro f g hfg i j
  by_cases hg : ∃ j₁, fstA (g.coeff j₁) ≠ 0
  · obtain ⟨j₁, hj₁⟩ := hg
    have hf : ∀ i, fstA (f.coeff i) = 0 :=
      McCoy.coeff_vanish_twisted fstA fstA fstA (fun _ => True) (fun _ => True)
        (fun u s _ _ => by simp [mul_comm]) (fun _ => trivial) (fun _ => trivial)
        hfg hj₁
    exact key_left hfg hf i j
  push Not at hg
  by_cases hf : ∃ i₁, fstA (f.coeff i₁) ≠ 0
  · obtain ⟨i₁, hi₁⟩ := hf
    -- every coefficient of `g` has vanishing `y`-part, so `g = 0`
    have hs : ∀ j, sndA (g.coeff j) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j₁, hj₁⟩ := hcon
      have := McCoy.coeff_vanish_twisted sndA sndA fstA (fun _ => True)
        (fun s => s.fst = 0) (fun u s _ hs => by
          simp only [sndA_apply, fstA_apply]
          rw [DartLean.R_42.snd_mul', hs, map_zero, mul_zero, add_zero, mul_comm])
        (fun _ => trivial) hg hfg hj₁
      exact hi₁ (this i₁)
    have : g.coeff j = 0 := eq_zero_of (hg j) (hs j)
    rw [this, mul_zero]
  · push Not at hf
    exact key_left hfg hf i j

end R_42

/-- **`RING_000042` is Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem P_155_R_42 (prm : R_42.Param.{u}) : P_155 (R_42 prm) :=
  R_42.P_155_lam (k := prm.k)

end

section

/-! ### `RING_000042` is left linearly compact (`PROP_000170`, left)

`A = k[[x]]` is a complete Noetherian local ring, hence linearly compact over itself
(`isLinearlyCompact_of_isAdicComplete`); so the `A`-module `R = A ⊕ A·y` (`A` acting on the left,
componentwise) is linearly compact (Zelinsky: finite direct sums, `IsLinearlyCompact.prod`).
Since `(a • r) s = a • (r s)`, every left ideal of `R` is an `A`-submodule, so a finitely solvable
system of congruences modulo left ideals of `R` is one over `A`, and is solvable
(`IsLinearlyCompact.of_restrictScalars`). -/

/-- **`RING_000042` is left linearly compact** (`PROP_000170`). -/
@[dart_ring_property]
theorem P_170_left_R_42 (prm : R_42.Param.{u}) : P_170.left (R_42 prm) := by
  change IsLinearlyCompact (R_42.Lam prm.k) (R_42.Lam prm.k)
  have : IsAdicComplete (IsLocalRing.maximalIdeal prm.k) prm.k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries prm.k)) (PowerSeries prm.k) :=
    isAdicComplete_maximalIdeal_powerSeries prm.k
  have hA : IsLinearlyCompact (PowerSeries prm.k) (PowerSeries prm.k) :=
    isLinearlyCompact_of_isAdicComplete _
  have hM : IsLinearlyCompact (PowerSeries prm.k) (R_42.Tail prm.k) := hA
  have hR : IsLinearlyCompact (PowerSeries prm.k) (R_42.Lam prm.k) :=
    hA.prod (M' := R_42.Tail prm.k) hM
  have : IsScalarTower (PowerSeries prm.k) (R_42.Lam prm.k) (R_42.Lam prm.k) :=
    ⟨fun a x y => by rw [smul_eq_mul, smul_eq_mul, R_42.smul_mul]⟩
  exact hR.of_restrictScalars

end

section

namespace R_42

variable {k : Type u} [Field k]

theorem exists_pair (z : Lam k) : ∃ a b : PowerSeries k, z = pair a b :=
  ⟨_, _, (pair_fst_snd z).symm⟩

/-- The two-sided ideal `0 ⊕ Xⁿ k⟦X⟧ y` of Lam's ring: `(c, d)(0, m) = (0, c m)` and
`(0, m)(c, d) = (0, m c(0))`. -/
noncomputable def tailIdeal (k : Type u) [Field k] (n : ℕ) : TwoSidedIdeal (Lam k) :=
  TwoSidedIdeal.mk'
    {z | ∃ m : PowerSeries k, (PowerSeries.X : PowerSeries k) ^ n ∣ m ∧ z = pair 0 m}
    ⟨0, dvd_zero _, rfl⟩
    (fun {x y} hx hy => by
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨m', hm', rfl⟩ := hy
      exact ⟨m + m', dvd_add hm hm', by rw [pair_add, add_zero]⟩)
    (fun {x} hx => by
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨-m, (dvd_neg).mpr hm, 
        (neg_eq_of_add_eq_zero_right
          (by rw [pair_add, add_zero, add_neg_cancel]; rfl : pair 0 m + pair 0 (-m) = 0))⟩)
    (fun {x y} hy => by
      obtain ⟨m, hm, rfl⟩ := hy
      obtain ⟨a, b, rfl⟩ := exists_pair x
      exact ⟨a * m, hm.mul_left a, by rw [pair_mul]; simp⟩)
    (fun {x y} hx => by
      obtain ⟨m, hm, rfl⟩ := hx
      obtain ⟨c, d, rfl⟩ := exists_pair y
      exact ⟨m * eps k c, hm.mul_right _, by rw [pair_mul]; simp⟩)

theorem mem_tailIdeal {n : ℕ} {z : Lam k} :
    z ∈ tailIdeal k n ↔ ∃ m : PowerSeries k, (PowerSeries.X : PowerSeries k) ^ n ∣ m ∧
      z = pair 0 m := by
  rw [tailIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- Lam's ring is not subdirectly irreducible: the ideals `0 ⊕ Xⁿ k⟦X⟧ y` are nonzero with zero
intersection. -/
theorem not_subdirectlyIrreducible : ¬ P_178 (Lam k) := by
  refine SubdirectlyIrreducibleChain.not_P_178 (tailIdeal k) (fun n h => ?_) (fun f hf => ?_)
  · have : pair 0 (PowerSeries.X ^ n) ∈ tailIdeal k n := mem_tailIdeal.mpr ⟨_, dvd_rfl, rfl⟩
    rw [h, TwoSidedIdeal.mem_bot, ← pair_zero, pair_inj] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this.2
  · obtain ⟨a, b, rfl⟩ := exists_pair f
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => hf (by rw [hb]; rfl)
      obtain ⟨j, hj⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hb
      refine ⟨j + 1, fun hmem => ?_⟩
      obtain ⟨m, hm, hmb⟩ := mem_tailIdeal.mp hmem
      rw [pair_inj] at hmb
      obtain ⟨-, rfl⟩ := hmb
      exact hj ((PowerSeries.X_pow_dvd_iff.mp hm) j (Nat.lt_succ_self j))
    · refine ⟨0, fun hmem => ?_⟩
      obtain ⟨m, -, hmb⟩ := mem_tailIdeal.mp hmem
      exact ha (pair_inj.mp hmb).1

end R_42

/-- `RING_000042` is not subdirectly irreducible (`PROP_000178`). -/
@[dart_ring_property]
theorem not_P_178_R_42 (prm : R_42.Param.{u}) : ¬ P_178 (R_42 prm) :=
  R_42.not_subdirectlyIrreducible (k := prm.k)

end

end DartLean
