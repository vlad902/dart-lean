module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace DartLean

open Filter Topology

/-! # The group `W` of analytic translation-commuting increasing bijections of `ℝ`

This file builds the group called `W` in Chatters–Hajarnavis, *Rings with Chain Conditions*,
Research Notes in Mathematics **44**, Pitman (1980), **Example 1.36, pp. 27–30** (the source
DaRT transcribes for `RING_000031`, Bergman's primitive ring of finite uniform dimension):

> Let `W` be the set of surjective analytic functions `f : ℝ → ℝ` such that `f` has positive
> derivative and `f(x+1) = f(x)+1` for all `x`.

`W` is formalized *verbatim* as those four conditions on a function `ℝ → ℝ`
(`DartLean.AnalyticTrans`), not via any equivalent model (lifts of circle homeomorphisms,
etc.).  The point of the file is that this set really is a **group** under composition: the
only non-formal step is that the inverse of such an `f` is again analytic, which is
Mathlib's analytic inverse function theorem `AnalyticAt.analyticAt_localInverse` glued to
the *global* inverse (available because `f` is a strictly monotone surjection of `ℝ`).

## Composition convention

`f * g` is `f ∘ g`, i.e. **`(f * g) x = f (g x)`** — Chatters–Hajarnavis compose as functions.

## What is here for the rest of the `RING_000031` construction

* `AnalyticTrans` with its `FunLike`/`ext`, `Group AnalyticTrans`, and `mul_apply`,
  `one_apply`, `inv_apply_apply`, `apply_inv_apply` as `simp` lemmas;
* `AnalyticTrans.strictMono`, `.monotone`, `.injective`, `.bijective`, `.toEquiv`,
  `.toOrderIso`;
* `AnalyticTrans.map_add_natCast`, `.map_add_intCast` (`f (x + n) = f x + n`);
* `AnalyticTrans.c` (`c x = x + 1`), which is **central** (`AnalyticTrans.mul_c`: that is
  exactly `map_add_one`);
* the order at a point `p` (`AnalyticTrans.LeAt`, `.LtAt`), left-translation invariance
  `AnalyticTrans.LeAt.mul_left`, and the submonoid `AnalyticTrans.nonneg p = {f | p ≤ f p}`
  that Chatters–Hajarnavis' `S` is cut out of.

Not here (they belong to the later stages of the construction): the truncated Fourier series
`F`, the subgroup `G` they generate, the separating point `p`, `S`, `T`, and the semigroup
algebra.
-/

/-- `W` of Chatters–Hajarnavis, *Rings with Chain Conditions* (1980), Example 1.36, p. 27:
a surjective analytic function `ℝ → ℝ` with everywhere positive derivative commuting with the
translation `x ↦ x + 1`. -/
structure AnalyticTrans where
  /-- The underlying function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- `f` is analytic at every real point. -/
  analyticAt' : ∀ x, AnalyticAt ℝ toFun x
  /-- `f` has positive derivative everywhere. -/
  deriv_pos' : ∀ x, 0 < deriv toFun x
  /-- `f` is surjective. -/
  surjective' : Function.Surjective toFun
  /-- `f` commutes with the unit translation. -/
  map_add_one' : ∀ x, toFun (x + 1) = toFun x + 1

namespace AnalyticTrans

instance instFunLike : FunLike AnalyticTrans ℝ ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : ℝ → ℝ) (h₁ h₂ h₃ h₄) : ⇑(mk f h₁ h₂ h₃ h₄) = f := rfl

@[ext] theorem ext {f g : AnalyticTrans} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

protected theorem analyticAt (f : AnalyticTrans) (x : ℝ) : AnalyticAt ℝ f x := f.analyticAt' x

protected theorem deriv_pos (f : AnalyticTrans) (x : ℝ) : 0 < deriv f x := f.deriv_pos' x

protected theorem deriv_ne_zero (f : AnalyticTrans) (x : ℝ) : deriv f x ≠ 0 := (f.deriv_pos x).ne'

protected theorem surjective (f : AnalyticTrans) : Function.Surjective f := f.surjective'

@[simp] theorem map_add_one (f : AnalyticTrans) (x : ℝ) : f (x + 1) = f x + 1 := f.map_add_one' x

protected theorem differentiableAt (f : AnalyticTrans) (x : ℝ) : DifferentiableAt ℝ f x :=
  (f.analyticAt x).differentiableAt

protected theorem differentiable (f : AnalyticTrans) : Differentiable ℝ f := f.differentiableAt

protected theorem continuous (f : AnalyticTrans) : Continuous f := f.differentiable.continuous

protected theorem hasStrictDerivAt (f : AnalyticTrans) (x : ℝ) :
    HasStrictDerivAt (f : ℝ → ℝ) (deriv f x) x := (f.analyticAt x).hasStrictDerivAt

/-! ### Monotonicity and bijectivity -/

protected theorem strictMono (f : AnalyticTrans) : StrictMono f :=
  strictMono_of_deriv_pos f.deriv_pos

protected theorem monotone (f : AnalyticTrans) : Monotone f := f.strictMono.monotone

protected theorem injective (f : AnalyticTrans) : Function.Injective f := f.strictMono.injective

protected theorem bijective (f : AnalyticTrans) : Function.Bijective f :=
  ⟨f.injective, f.surjective⟩

@[simp] theorem lt_iff_lt {f : AnalyticTrans} {x y : ℝ} : f x < f y ↔ x < y := f.strictMono.lt_iff_lt

@[simp] theorem le_iff_le {f : AnalyticTrans} {x y : ℝ} : f x ≤ f y ↔ x ≤ y := f.strictMono.le_iff_le

@[simp] theorem apply_eq_apply_iff {f : AnalyticTrans} {x y : ℝ} : f x = f y ↔ x = y :=
  f.injective.eq_iff

/-! ### The inverse function -/

/-- The (global, two-sided) inverse of `f : AnalyticTrans` as a bare function. -/
noncomputable def invFun (f : AnalyticTrans) : ℝ → ℝ := Function.invFun f

@[simp] theorem invFun_apply (f : AnalyticTrans) (x : ℝ) : f.invFun (f x) = x :=
  Function.leftInverse_invFun f.injective x

@[simp] theorem apply_invFun (f : AnalyticTrans) (y : ℝ) : f (f.invFun y) = y :=
  Function.invFun_eq (f.surjective y)

theorem invFun_surjective (f : AnalyticTrans) : Function.Surjective f.invFun :=
  fun x => ⟨f x, f.invFun_apply x⟩

/-- The inverse of `f` has a strict derivative `(deriv f (f⁻¹ y))⁻¹` at every point: the easy
half of the inverse function theorem, since we already have a global inverse. -/
theorem hasStrictDerivAt_invFun (f : AnalyticTrans) (y : ℝ) :
    HasStrictDerivAt f.invFun (deriv f (f.invFun y))⁻¹ y := by
  have h := (f.hasStrictDerivAt (f.invFun y)).to_local_left_inverse
    (f.deriv_ne_zero _) (Eventually.of_forall f.invFun_apply)
  rwa [f.apply_invFun] at h

theorem deriv_invFun (f : AnalyticTrans) (y : ℝ) :
    deriv f.invFun y = (deriv f (f.invFun y))⁻¹ :=
  (f.hasStrictDerivAt_invFun y).hasDerivAt.deriv

theorem deriv_invFun_pos (f : AnalyticTrans) (y : ℝ) : 0 < deriv f.invFun y := by
  rw [f.deriv_invFun y]; exact inv_pos.mpr (f.deriv_pos _)

/-- Analyticity of the global inverse.  Mathlib's `AnalyticAt.analyticAt_localInverse` gives a
*local* analytic inverse `r` near `f x`; since `f` is injective and `f ∘ r = id` near `f x`, `r`
agrees with the global inverse there, so `AnalyticAt.congr` transfers analyticity. -/
theorem analyticAt_invFun (f : AnalyticTrans) (y : ℝ) : AnalyticAt ℝ f.invFun y := by
  set x := f.invFun y with hx
  have hne : deriv f x ≠ 0 := f.deriv_ne_zero x
  have hf : AnalyticAt ℝ (f : ℝ → ℝ) x := f.analyticAt x
  obtain ⟨r, hr_an, hr_inv⟩ :
      ∃ r : ℝ → ℝ, AnalyticAt ℝ r (f x) ∧ ∀ᶠ z in 𝓝 (f x), f (r z) = z :=
    ⟨_, hf.analyticAt_localInverse hne, hf.hasStrictDerivAt.eventually_right_inverse hne⟩
  have heq : r =ᶠ[𝓝 (f x)] f.invFun :=
    hr_inv.mono fun z hz => f.injective (by rw [hz, f.apply_invFun])
  have := hr_an.congr heq
  rwa [hx, f.apply_invFun] at this

theorem invFun_add_one (f : AnalyticTrans) (y : ℝ) : f.invFun (y + 1) = f.invFun y + 1 :=
  f.injective <| by rw [f.apply_invFun, f.map_add_one, f.apply_invFun]

/-! ### The group structure -/

/-- Composition of two elements of `W`; this is the multiplication, `(f * g) x = f (g x)`. -/
protected def comp (f g : AnalyticTrans) : AnalyticTrans where
  toFun := (f : ℝ → ℝ) ∘ (g : ℝ → ℝ)
  analyticAt' x := (f.analyticAt (g x)).comp (g.analyticAt x)
  deriv_pos' x := by
    rw [deriv_comp x (f.differentiableAt (g x)) (g.differentiableAt x)]
    exact mul_pos (f.deriv_pos _) (g.deriv_pos x)
  surjective' := f.surjective.comp g.surjective
  map_add_one' x := by simp

/-- The identity, the unit of `W`. -/
protected def id : AnalyticTrans where
  toFun := _root_.id
  analyticAt' _ := analyticAt_id
  deriv_pos' x := by simp
  surjective' := Function.surjective_id
  map_add_one' _ := rfl

/-- The inverse of an element of `W`, again in `W`. -/
protected noncomputable def inv (f : AnalyticTrans) : AnalyticTrans where
  toFun := f.invFun
  analyticAt' := f.analyticAt_invFun
  deriv_pos' := f.deriv_invFun_pos
  surjective' := f.invFun_surjective
  map_add_one' := f.invFun_add_one

noncomputable instance instGroup : Group AnalyticTrans where
  mul := AnalyticTrans.comp
  one := AnalyticTrans.id
  inv := AnalyticTrans.inv
  mul_assoc _ _ _ := ext fun _ => rfl
  one_mul _ := ext fun _ => rfl
  mul_one _ := ext fun _ => rfl
  inv_mul_cancel f := ext fun x => f.invFun_apply x

/-- The multiplication of `AnalyticTrans` is composition of functions: `(f * g) x = f (g x)`. -/
@[simp] theorem mul_apply (f g : AnalyticTrans) (x : ℝ) : (f * g) x = f (g x) := rfl

@[simp] theorem coe_mul (f g : AnalyticTrans) : ⇑(f * g) = (f : ℝ → ℝ) ∘ (g : ℝ → ℝ) := rfl

@[simp] theorem one_apply (x : ℝ) : (1 : AnalyticTrans) x = x := rfl

@[simp] theorem coe_one : ⇑(1 : AnalyticTrans) = _root_.id := rfl

theorem inv_apply (f : AnalyticTrans) (y : ℝ) : f⁻¹ y = f.invFun y := rfl

@[simp] theorem inv_apply_apply (f : AnalyticTrans) (x : ℝ) : f⁻¹ (f x) = x := f.invFun_apply x

@[simp] theorem apply_inv_apply (f : AnalyticTrans) (y : ℝ) : f (f⁻¹ y) = y := f.apply_invFun y

/-- `W` acting on `ℝ` as a permutation group. -/
@[simps] noncomputable def toEquiv (f : AnalyticTrans) : ℝ ≃ ℝ where
  toFun := f
  invFun := f.invFun
  left_inv := f.invFun_apply
  right_inv := f.apply_invFun

/-- `W` acting on `ℝ` by order isomorphisms. -/
noncomputable def toOrderIso (f : AnalyticTrans) : ℝ ≃o ℝ where
  toEquiv := f.toEquiv
  map_rel_iff' := f.strictMono.le_iff_le

@[simp] theorem coe_toOrderIso (f : AnalyticTrans) : ⇑f.toOrderIso = ⇑f := rfl

/-! ### Commuting with integer translations -/

theorem map_sub_one (f : AnalyticTrans) (x : ℝ) : f (x - 1) = f x - 1 := by
  have h := f.map_add_one (x - 1)
  rw [sub_add_cancel] at h
  linarith

@[simp] theorem map_add_natCast (f : AnalyticTrans) (x : ℝ) (n : ℕ) : f (x + n) = f x + n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hx : x + ((k : ℝ) + 1) = (x + k) + 1 := by ring
      push_cast
      rw [hx, f.map_add_one, ih]
      ring

@[simp] theorem map_add_intCast (f : AnalyticTrans) (x : ℝ) (n : ℤ) : f (x + n) = f x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hx : x + ((k : ℝ) + 1) = (x + k) + 1 := by ring
      push_cast at ih ⊢
      rw [hx, f.map_add_one, ih]
      ring
  | pred k ih =>
      have hx : x + (-(k : ℝ) - 1) = (x + -(k : ℝ)) - 1 := by ring
      push_cast at ih ⊢
      rw [hx, f.map_sub_one, ih]
      ring

/-! ### The central translation `c : x ↦ x + 1` -/

/-- Chatters–Hajarnavis' `c(x) = x + 1` (p. 28). -/
def c : AnalyticTrans where
  toFun x := x + 1
  analyticAt' _ := analyticAt_id.fun_add analyticAt_const
  deriv_pos' x := by simp
  surjective' y := ⟨y - 1, by ring⟩
  map_add_one' _ := rfl

@[simp] theorem c_apply (x : ℝ) : c x = x + 1 := rfl

/-- `c` is central in `W`: `f * c = c * f` is literally `f (x + 1) = f x + 1`. -/
theorem mul_c (f : AnalyticTrans) : f * c = c * f := ext fun x => by simp

theorem c_mul (f : AnalyticTrans) : c * f = f * c := (mul_c f).symm

theorem c_mem_center : c ∈ Subgroup.center AnalyticTrans :=
  Subgroup.mem_center_iff.2 fun f => mul_c f

@[simp] theorem c_inv_apply (x : ℝ) : (c⁻¹ : AnalyticTrans) x = x - 1 :=
  c.injective <| by simp

@[simp] theorem c_pow_apply (n : ℕ) (x : ℝ) : (c ^ n) x = x + n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, ih, c_apply]; push_cast; ring

@[simp] theorem c_zpow_apply (n : ℤ) (x : ℝ) : (c ^ n) x = x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [show ((k : ℤ) + 1) = 1 + (k : ℤ) by ring, zpow_add, zpow_one, mul_apply, ih, c_apply]
      push_cast; ring
  | pred k ih =>
      rw [show (-(k : ℤ) - 1) = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_apply, ih,
        c_inv_apply]
      push_cast; ring

/-! ### The order at a point

Chatters–Hajarnavis p. 28: fix `p : ℝ` and write `f ⪰ g` iff `f(p) ≥ g(p)`.  We record the
relation in the `≤` direction: `LeAt p f g` means `f p ≤ g p`, i.e. `g ⪰ f`.
-/

/-- `LeAt p f g` is Chatters–Hajarnavis' `g ⪰ f`: `f p ≤ g p`. -/
def LeAt (p : ℝ) (f g : AnalyticTrans) : Prop := f p ≤ g p

/-- `LtAt p f g` is Chatters–Hajarnavis' `g ≻ f`: `f p < g p`. -/
def LtAt (p : ℝ) (f g : AnalyticTrans) : Prop := f p < g p

variable {p : ℝ} {f g h : AnalyticTrans}

theorem leAt_def : LeAt p f g ↔ f p ≤ g p := Iff.rfl

theorem ltAt_def : LtAt p f g ↔ f p < g p := Iff.rfl

@[refl] theorem LeAt.refl (p : ℝ) (f : AnalyticTrans) : LeAt p f f := le_rfl

theorem LeAt.trans (h₁ : LeAt p f g) (h₂ : LeAt p g h) : LeAt p f h := le_trans h₁ h₂

theorem LeAt.total (p : ℝ) (f g : AnalyticTrans) : LeAt p f g ∨ LeAt p g f := le_total _ _

theorem LtAt.trans (h₁ : LtAt p f g) (h₂ : LtAt p g h) : LtAt p f h := lt_trans h₁ h₂

theorem LtAt.le (h : LtAt p f g) : LeAt p f g := le_of_lt h

theorem ltAt_iff_leAt_not_leAt : LtAt p f g ↔ LeAt p f g ∧ ¬ LeAt p g f :=
  lt_iff_le_not_ge

theorem not_leAt_iff : ¬ LeAt p f g ↔ LtAt p g f := not_le

/-- Left translation is monotone for the order at `p` (Chatters–Hajarnavis p. 28): this is just
monotonicity of `h`. -/
theorem LeAt.mul_left (hfg : LeAt p f g) (h : AnalyticTrans) : LeAt p (h * f) (h * g) :=
  h.monotone hfg

theorem LtAt.mul_left (hfg : LtAt p f g) (h : AnalyticTrans) : LtAt p (h * f) (h * g) :=
  h.strictMono hfg

/-- The preorder on `W` given by comparing values at `p`.  It is total but *not* antisymmetric
(distinct elements may agree at `p`), so it is offered as a `def` to be brought into scope with
`letI` rather than as an instance. -/
@[instance_reducible] def preorderAt (p : ℝ) : Preorder AnalyticTrans where
  le := LeAt p
  lt := LtAt p
  le_refl := LeAt.refl p
  le_trans _ _ _ := LeAt.trans
  lt_iff_le_not_ge _ _ := ltAt_iff_leAt_not_leAt

/-! ### The submonoid `{f | p ≤ f p}`

Chatters–Hajarnavis' `S` is the intersection of this submonoid with the subgroup `G`.
-/

theorem one_leAt_iff : LeAt p 1 f ↔ p ≤ f p := Iff.rfl

theorem leAt_one_iff : LeAt p f 1 ↔ f p ≤ p := Iff.rfl

theorem one_ltAt_iff : LtAt p 1 f ↔ p < f p := Iff.rfl

theorem ltAt_c_iff : LtAt p f c ↔ f p < p + 1 := Iff.rfl

/-- The elements of `W` that do not move `p` down: `{f | p ≤ f p}`.  This is a submonoid, and
`1 ⪯ f * g` whenever `1 ⪯ f` and `1 ⪯ g`. -/
def nonneg (p : ℝ) : Submonoid AnalyticTrans where
  carrier := {f | p ≤ f p}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, mul_apply] at *
    exact hf.trans (f.monotone hg)

@[simp] theorem mem_nonneg : f ∈ nonneg p ↔ p ≤ f p := Iff.rfl

theorem mem_nonneg_iff_one_leAt : f ∈ nonneg p ↔ LeAt p 1 f := Iff.rfl

theorem one_leAt_mul (hf : LeAt p 1 f) (hg : LeAt p 1 g) : LeAt p 1 (f * g) :=
  (nonneg p).mul_mem hf hg

end AnalyticTrans

end DartLean
