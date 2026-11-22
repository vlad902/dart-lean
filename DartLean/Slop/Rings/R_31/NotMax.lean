module

public import DartLean.Slop.Rings.R_31.BergmanBumpGenerator
public import DartLean.Slop.Rings.R_120.MaxRingDivisible
public import Mathlib.RingTheory.Localization.FractionRing
public import DartLean.Slop.Rings.R_31.Def

@[expose] public section

namespace DartLean

open AnalyticTrans

/-! # `R(K, p)` is not a right max ring: an explicit witness module

A direct version of the induced-module argument, with no
tensor products and no classification of simple modules.

* Fix a rational `n ∈ (p, p + 1)`, `Λ = {log h'(n) : h ∈ G, h n = n} ≤ ℝ` (nonzero, via
  `x ↦ bumpAt (n - 1/4) x - 1/7`), `B = K[Λ]`, `V = Frac B`.
* `O = Gn ∩ (p, p + 1)`; for each `w ∈ O` choose `g_w ∈ G` with `g_w w = n`, `c_w = log g_w'(w)`.
* `M = O →₀ V`, with `δ_w v · s = δ_{s⁻¹ w} (x^{c_w + log s'(s⁻¹w) - c_{s⁻¹w}} v)` if `s(p) < w`
  and `0` otherwise; the exponent lies in `Λ` and is a cocycle, and `c` acts as `0`.
* Using the iterates of `f = bumpAt (n - 1/2)` (which fix `n` with derivative `1` and push
  `(n - 1, n)` up to `n`): every `x^λ` is realized on `δ_n`, every `δ_w` is reached from `δ_n`,
  and the top component of any element can be isolated onto `δ_n`.
* Hence for a proper submodule `N`, `N₁ = {v | δ_n v ∈ N}` is a proper `B`-submodule of `V` and
  `N ⊆ {x | ∀ w, x w ∈ N₁}`. Since `V` has no maximal `B`-submodule, `N₁ < N₂ < V` gives
  `N < {x | ∀ w, x w ∈ N₂} < M`, so `N` is not maximal.

Only the dynamics of explicit elements of `G` are used; separation of `p` is not needed. -/

/-! ### Logarithmic derivatives in `W` -/

namespace AnalyticTrans

/-- The logarithmic derivative `log f'(x)` of an element of `W`. -/
noncomputable def ld (f : AnalyticTrans) (x : ℝ) : ℝ := Real.log (deriv f x)

theorem ld_mul (f g : AnalyticTrans) (x : ℝ) : ld (f * g) x = ld f (g x) + ld g x := by
  rw [ld, ld, ld, coe_mul, deriv_comp x (f.differentiableAt (g x)) (g.differentiableAt x),
    Real.log_mul (f.deriv_ne_zero _) (g.deriv_ne_zero _)]

theorem ld_one (x : ℝ) : ld 1 x = 0 := by
  rw [ld, coe_one, deriv_id, Real.log_one]

theorem ld_inv (f : AnalyticTrans) (y : ℝ) : ld f⁻¹ y = - ld f (f⁻¹ y) := by
  have h : ⇑f⁻¹ = f.invFun := funext fun z => inv_apply f z
  rw [ld, ld, h, deriv_invFun, Real.log_inv]

theorem ld_shift (r x : ℝ) : ld (shift r) x = 0 := by
  have : ⇑(shift r) = fun y => y + r := rfl
  rw [ld, this, deriv_add_const, deriv_id'', Real.log_one]

theorem ld_bump (x : ℝ) :
    ld bump x = Real.log (1 + -Real.sin (2 * Real.pi * x) * (2 * Real.pi) / 7) := by
  have : ⇑bump = fun y => y + bumpFun y := rfl
  rw [ld, this, (hasDerivAt_bumpFun x).deriv]

theorem ld_bumpAt (q : ℚ) (x : ℝ) : ld (bumpAt q) x = ld bump (x - q) := by
  rw [bumpAt, ld_mul, ld_mul, ld_shift, ld_inv, ld_shift, shift_inv, shift_apply]
  simp [sub_eq_add_neg]

theorem ld_pow_of_fixed {f : AnalyticTrans} {z : ℝ} (hz : f z = z) (h0 : ld f z = 0) (N : ℕ) :
    ld (f ^ N) z = 0 ∧ (f ^ N) z = z := by
  induction N with
  | zero => exact ⟨by rw [pow_zero, ld_one], by simp⟩
  | succ N ih =>
    rw [pow_succ', ld_mul, ih.2, h0, ih.1, mul_apply, ih.2, hz]
    exact ⟨by ring, rfl⟩

end AnalyticTrans

namespace R_31

namespace NotMax

variable (prm : Param.{u})

/-! ### The base point `n` and the pushing element `f` -/

/-- A rational base point strictly between `p` and `p + 1`. -/
noncomputable def n : ℚ := Classical.choose (exists_rat_btwn (lt_add_one prm.p))

theorem p_lt_n : prm.p < (n prm : ℝ) := (Classical.choose_spec (exists_rat_btwn (lt_add_one prm.p))).1

theorem n_lt : (n prm : ℝ) < prm.p + 1 :=
  (Classical.choose_spec (exists_rat_btwn (lt_add_one prm.p))).2

/-- The element `bumpAt (n - 1/2)`, fixing `n` and pushing `(n - 1, n)` upwards. -/
noncomputable def f : AnalyticTrans := bumpAt (n prm - 1 / 2)

theorem f_mem : f prm ∈ BergmanG := bumpAt_mem_bergmanG _

theorem half_add_eq : (1 / 2 : ℝ) + ((n prm - 1 / 2 : ℚ) : ℝ) = n prm := by push_cast; ring

theorem f_fix : f prm (n prm) = n prm := by
  have := bumpAt_fixed (n prm - 1 / 2)
  rwa [half_add_eq] at this

theorem ld_f : ld (f prm) (n prm) = 0 := by
  rw [f, ld_bumpAt, ld_bump]
  have : (n prm : ℝ) - ((n prm - 1 / 2 : ℚ) : ℝ) = 1 / 2 := by push_cast; ring
  rw [this, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
  simp

theorem f_move (x : ℝ) (h1 : (n prm : ℝ) - 1 < x) (h2 : x < n prm) : x < f prm x := by
  refine lt_bumpAt_of_mem_Ioo ?_ ?_ <;> rw [half_add_eq] <;> assumption

/-- **Dynamics.** Every point of `(n - 1, n)` is pushed by a power of `f` above any `a < n`;
the powers of `f` fix `n` with logarithmic derivative `0` there. -/
theorem exists_pow (x : ℝ) (h1 : (n prm : ℝ) - 1 < x) (h2 : x < n prm) {a : ℝ}
    (ha : a < n prm) : ∃ N : ℕ, a < (f prm ^ N) x :=
  exists_pow_apply_gt (f_fix prm) (f_move prm) h1 h2 ha

theorem pow_lt (x : ℝ) (h2 : x < n prm) (N : ℕ) : (f prm ^ N) x < n prm :=
  pow_apply_lt (f_fix prm) h2 N

theorem pow_fix (N : ℕ) : (f prm ^ N) (n prm) = n prm := (ld_pow_of_fixed (f_fix prm) (ld_f prm) N).2

theorem ld_pow (N : ℕ) : ld (f prm ^ N) (n prm) = 0 := (ld_pow_of_fixed (f_fix prm) (ld_f prm) N).1

theorem f_pow_mem (N : ℕ) : f prm ^ N ∈ BergmanG := _root_.pow_mem (f_mem prm) N

/-! ### The character group `Λ` -/

/-- `Λ = {log h'(n) : h ∈ G, h(n) = n}`. -/
noncomputable def Λ : AddSubgroup ℝ where
  carrier := {l | ∃ h ∈ BergmanG, h (n prm) = n prm ∧ ld h (n prm) = l}
  zero_mem' := ⟨1, one_mem _, rfl, ld_one _⟩
  add_mem' := by
    rintro _ _ ⟨h, hh, h1, rfl⟩ ⟨k, hk, k1, rfl⟩
    exact ⟨h * k, mul_mem hh hk, by rw [mul_apply, k1, h1], by rw [ld_mul, k1]⟩
  neg_mem' := by
    rintro _ ⟨h, hh, h1, rfl⟩
    have : h⁻¹ (n prm) = n prm := by
      conv_lhs => rw [← h1]
      exact inv_apply_apply h _
    exact ⟨h⁻¹, inv_mem hh, this, by rw [ld_inv, this]⟩

/-- An explicit element of `G` fixing `n` with logarithmic derivative `log (1 - 2π/7) ≠ 0`. -/
noncomputable def h0 : AnalyticTrans := shift ((-1 / 7 : ℚ) : ℝ) * bumpAt (n prm - 1 / 4)

theorem h0_fix : h0 prm (n prm) = n prm := by
  rw [h0, mul_apply, shift_apply, bumpAt_apply, bump_apply, bumpFun]
  have : (n prm : ℝ) - ((n prm - 1 / 4 : ℚ) : ℝ) = 1 / 4 := by push_cast; ring
  rw [this, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  push_cast; ring

theorem ld_h0 : ld (h0 prm) (n prm) ≠ 0 := by
  rw [h0, ld_mul, ld_shift, zero_add, ld_bumpAt, ld_bump]
  have : (n prm : ℝ) - ((n prm - 1 / 4 : ℚ) : ℝ) = 1 / 4 := by push_cast; ring
  rw [this, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi' : 0 < Real.pi := Real.pi_pos
  refine (Real.log_neg (by nlinarith) (by nlinarith)).ne

theorem h0_mem : h0 prm ∈ BergmanG :=
  mul_mem (shift_mem_bergmanG _) (bumpAt_mem_bergmanG _)

theorem exists_ne_zero_Λ : ∃ l : Λ prm, l ≠ 0 :=
  ⟨⟨_, h0 prm, h0_mem prm, h0_fix prm, rfl⟩, fun h => ld_h0 prm (congrArg Subtype.val h)⟩


/-! ### The orbit `O = Gn ∩ (p, p + 1)` and the normalized cocycle -/

/-- The points of `(p, p + 1)` in the `G`-orbit of `n`. -/
abbrev O : Type := {w : ℝ // prm.p < w ∧ w < prm.p + 1 ∧ ∃ g ∈ BergmanG, g w = n prm}

/-- A chosen `g_w ∈ G` with `g_w(w) = n`. -/
noncomputable def gO (w : O prm) : AnalyticTrans := Classical.choose w.property.2.2

theorem gO_mem (w : O prm) : gO prm w ∈ BergmanG := (Classical.choose_spec w.property.2.2).1

theorem gO_apply (w : O prm) : gO prm w w.val = n prm := (Classical.choose_spec w.property.2.2).2

/-- The normalizing phase `c_w = log g_w'(w)`. -/
noncomputable def cO (w : O prm) : ℝ := ld (gO prm w) w.val

theorem sub_mem_Λ {w : O prm} {g : AnalyticTrans} (hg : g ∈ BergmanG) (hgw : g w.val = n prm) :
    ld g w.val - cO prm w ∈ Λ prm := by
  have hi : (gO prm w)⁻¹ (n prm) = w.val := by
    have := inv_apply_apply (gO prm w) w.val
    rwa [gO_apply] at this
  refine ⟨g * (gO prm w)⁻¹, mul_mem hg (inv_mem (gO_mem prm w)), ?_, ?_⟩
  · rw [mul_apply, hi, hgw]
  · rw [ld_mul, hi, ld_inv, hi, cO]; ring

/-- The base point `n` as an element of `O`. -/
noncomputable def n0 : O prm := ⟨n prm, p_lt_n prm, n_lt prm, 1, one_mem _, rfl⟩

theorem le_apply_p (s : S prm) : prm.p ≤ (s : AnalyticTrans) prm.p := le_apply_of_mem_S s.property

/-- `w ↦ s⁻¹ w`, defined when `s(p) < w`. -/
noncomputable def move (s : S prm) (w : O prm) (h : (s : AnalyticTrans) prm.p < w.val) : O prm :=
  ⟨(s : AnalyticTrans)⁻¹ w.val,
    (lt_iff_lt (f := (s : AnalyticTrans))).1 (by rwa [apply_inv_apply]),
    (lt_iff_lt (f := (s : AnalyticTrans))).1 (by
      rw [apply_inv_apply, map_add_one]; linarith [le_apply_p prm s, w.property.2.1]),
    gO prm w * s, mul_mem (gO_mem prm w) (mem_bergmanG_of_mem_S s.property),
    by rw [mul_apply, apply_inv_apply, gO_apply]⟩

@[simp] theorem move_val (s : S prm) (w : O prm) (h) :
    (move prm s w h).val = (s : AnalyticTrans)⁻¹ w.val := rfl

/-- The twist exponent `c_w + log s'(s⁻¹ w) - c_{s⁻¹ w} ∈ Λ`. -/
noncomputable def ex (s : S prm) (w : O prm) (h : (s : AnalyticTrans) prm.p < w.val) : Λ prm :=
  ⟨cO prm w + ld (s : AnalyticTrans) ((s : AnalyticTrans)⁻¹ w.val) - cO prm (move prm s w h), by
    have := sub_mem_Λ prm (w := move prm s w h) (g := gO prm w * s)
      (mul_mem (gO_mem prm w) (mem_bergmanG_of_mem_S s.property))
      (by rw [move_val, mul_apply, apply_inv_apply, gO_apply])
    rwa [ld_mul, move_val, apply_inv_apply, ← cO] at this⟩

@[simp] theorem ex_val (s : S prm) (w : O prm) (h) : (ex prm s w h : ℝ) =
    cO prm w + ld (s : AnalyticTrans) ((s : AnalyticTrans)⁻¹ w.val) - cO prm (move prm s w h) := rfl

/-! ### The module `M = O →₀ V` -/

/-- `B = K[Λ]`. -/
abbrev B : Type u := AddMonoidAlgebra prm.K (Λ prm)

/-- `V = Frac K[Λ]`, a divisible `B`-module. -/
abbrev V : Type u := FractionRing (B prm)

/-- The witness module. -/
abbrev M : Type u := O prm →₀ V prm

/-- Multiplication by `x^l`. -/
noncomputable def tw (l : Λ prm) : V prm →ₗ[prm.K] V prm where
  toFun v := (AddMonoidAlgebra.single l (1 : prm.K) : B prm) • v
  map_add' _ _ := smul_add _ _ _
  map_smul' a v := smul_comm _ a v

theorem tw_apply (l : Λ prm) (v : V prm) :
    tw prm l v = (AddMonoidAlgebra.single l (1 : prm.K) : B prm) • v := rfl

theorem tw_tw (a b : Λ prm) (v : V prm) : tw prm a (tw prm b v) = tw prm (b + a) v := by
  rw [tw_apply, tw_apply, tw_apply, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul,
    add_comm]

theorem tw_zero (v : V prm) : tw prm 0 v = v := by
  rw [tw_apply, ← AddMonoidAlgebra.one_def, one_smul]

theorem tw_neg (a : Λ prm) (v : V prm) : tw prm (-a) (tw prm a v) = v := by
  rw [tw_tw, add_neg_cancel, tw_zero]

theorem tw_neg' (a : Λ prm) (v : V prm) : tw prm a (tw prm (-a) v) = v := by
  rw [tw_tw, neg_add_cancel, tw_zero]

/-- The right action of a basis element `s ∈ S` on `M`. -/
noncomputable def act (s : S prm) : M prm →ₗ[prm.K] M prm :=
  Finsupp.lsum prm.K fun w => if h : (s : AnalyticTrans) prm.p < w.val then
    (Finsupp.lsingle (move prm s w h)) ∘ₗ tw prm (ex prm s w h) else 0

theorem act_single (s : S prm) (w : O prm) (v : V prm) :
    act prm s (Finsupp.single w v) = if h : (s : AnalyticTrans) prm.p < w.val then
      Finsupp.single (move prm s w h) (tw prm (ex prm s w h) v) else 0 := by
  rw [act, Finsupp.lsum_single]
  split_ifs <;> rfl

theorem act_single_pos (s : S prm) (w : O prm) (v : V prm) (h : (s : AnalyticTrans) prm.p < w.val) :
    act prm s (Finsupp.single w v) = Finsupp.single (move prm s w h) (tw prm (ex prm s w h) v) := by
  simp only [act_single, h, ↓reduceDIte]

theorem act_single_neg (s : S prm) (w : O prm) (v : V prm) (h : ¬ (s : AnalyticTrans) prm.p < w.val) :
    act prm s (Finsupp.single w v) = 0 := by
  simp only [act_single, h, ↓reduceDIte]

theorem coe_mul_inv_apply (s s' : S prm) (x : ℝ) :
    ((s * s' : S prm) : AnalyticTrans)⁻¹ x = (s' : AnalyticTrans)⁻¹ ((s : AnalyticTrans)⁻¹ x) := by
  rw [Submonoid.coe_mul, mul_inv_rev, mul_apply]

theorem act_mul (s s' : S prm) : act prm (s * s') = act prm s' ∘ₗ act prm s := by
  refine Finsupp.lhom_ext fun w v => ?_
  rw [LinearMap.comp_apply]
  by_cases h1 : ((s * s' : S prm) : AnalyticTrans) prm.p < w.val
  · have hs : (s : AnalyticTrans) prm.p < w.val := by
      refine lt_of_le_of_lt ?_ h1
      rw [Submonoid.coe_mul, mul_apply]
      exact (s : AnalyticTrans).monotone (le_apply_p prm s')
    have hs' : (s' : AnalyticTrans) prm.p < (move prm s w hs).val := by
      rw [move_val]
      refine (lt_iff_lt (f := (s : AnalyticTrans))).1 ?_
      rw [apply_inv_apply]
      simpa [Submonoid.coe_mul, mul_apply] using h1
    have hmv : move prm (s * s') w h1 = move prm s' (move prm s w hs) hs' :=
      Subtype.ext (by rw [move_val, move_val, move_val, coe_mul_inv_apply])
    have hex : ex prm (s * s') w h1 = ex prm s w hs + ex prm s' (move prm s w hs) hs' := by
      apply Subtype.ext
      rw [AddSubgroup.coe_add, ex_val, ex_val, ex_val, hmv, move_val, coe_mul_inv_apply,
        Submonoid.coe_mul, ld_mul, apply_inv_apply]
      ring
    rw [act_single_pos prm _ _ _ h1, act_single_pos prm _ _ _ hs, act_single_pos prm _ _ _ hs',
      tw_tw, hex, hmv]
  · rw [act_single_neg prm _ _ _ h1]
    by_cases hs : (s : AnalyticTrans) prm.p < w.val
    · rw [act_single_pos prm _ _ _ hs, act_single_neg]
      intro hs'
      apply h1
      rw [move_val] at hs'
      have := (lt_iff_lt (f := (s : AnalyticTrans))).2 hs'
      rw [apply_inv_apply] at this
      simpa [Submonoid.coe_mul, mul_apply] using this
    · rw [act_single_neg prm _ _ _ hs, map_zero]

theorem act_one : act prm 1 = LinearMap.id := by
  refine Finsupp.lhom_ext fun w v => ?_
  have h : ((1 : S prm) : AnalyticTrans) prm.p < w.val := w.property.1
  have hmv : move prm 1 w h = w := Subtype.ext (by simp)
  rw [act_single_pos prm _ _ _ h, LinearMap.id_apply]
  have hex : ex prm 1 w h = 0 := Subtype.ext (by
    rw [ex_val, hmv, Submonoid.coe_one, ld_one]; simp)
  rw [hex, tw_zero, hmv]

theorem act_c : act prm (cS prm) = 0 := by
  refine Finsupp.lhom_ext fun w v => ?_
  rw [act_single_neg, LinearMap.zero_apply]
  simp only [coe_cS, c_apply, not_lt]
  exact w.property.2.1.le

/-! ### The right `R`-module structure -/

/-- `s ↦ op (act s)`. -/
noncomputable def ρ : S prm →* (Module.End prm.K (M prm))ᵐᵒᵖ where
  toFun s := MulOpposite.op (act prm s)
  map_one' := by rw [act_one]; rfl
  map_mul' a b := by rw [act_mul]; rfl

/-- `R → End(M)ᵐᵒᵖ`. -/
noncomputable def φ : R_31 prm →ₐ[prm.K] (Module.End prm.K (M prm))ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ (cKS prm) (MonoidAlgebra.lift prm.K (Module.End prm.K (M prm))ᵐᵒᵖ _ (ρ prm))
    (by
      intro a ha
      obtain ⟨b, rfl⟩ := mem_cKS_iff.1 ha
      rw [map_mul, cAlg, MonoidAlgebra.lift_single, one_smul]
      change _ * MulOpposite.op (act prm (cS prm)) = 0
      rw [act_c, MulOpposite.op_zero, mul_zero])

/-- `Rᵐᵒᵖ → End(M)`. -/
noncomputable def ψ : (R_31 prm)ᵐᵒᵖ →ₐ[prm.K] Module.End prm.K (M prm) := AlgHom.opComm (φ prm)

/-- `M` as a right `R`-module. -/
noncomputable instance modM : Module (R_31 prm)ᵐᵒᵖ (M prm) := Module.compHom (M prm) (ψ prm).toRingHom

theorem φ_mk (g : KS prm) : φ prm (Ideal.Quotient.mk (cKS prm) g) =
    MonoidAlgebra.lift prm.K (Module.End prm.K (M prm))ᵐᵒᵖ _ (ρ prm) g := by
  rfl

theorem smul_def (r : (R_31 prm)ᵐᵒᵖ) (x : M prm) : r • x = (φ prm r.unop).unop x := rfl

theorem op_basisElem_smul (s : S prm) (x : M prm) :
    MulOpposite.op (basisElem prm s) • x = act prm s x := by
  rw [smul_def, MulOpposite.unop_op, basisElem, mk, φ_mk, MonoidAlgebra.lift_single, one_smul]
  rfl

theorem op_algebraMap_smul (a : prm.K) (x : M prm) :
    MulOpposite.op (algebraMap prm.K (R_31 prm) a) • x = a • x := by
  rw [smul_def, MulOpposite.unop_op, AlgHom.commutes]
  rfl

theorem act_mem {N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)} (s : S prm) {x : M prm} (hx : x ∈ N) :
    act prm s x ∈ N := by
  rw [← op_basisElem_smul]; exact N.smul_mem _ hx

theorem ksmul_mem {N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)} (a : prm.K) {x : M prm} (hx : x ∈ N) :
    a • x ∈ N := by
  rw [← op_algebraMap_smul]; exact N.smul_mem _ hx

/-- A `K`-subspace stable under every `act s` is an `R`-submodule. -/
noncomputable def mkSub (W : Submodule prm.K (M prm)) (hW : ∀ s x, x ∈ W → act prm s x ∈ W) :
    Submodule (R_31 prm)ᵐᵒᵖ (M prm) where
  carrier := W
  add_mem' := W.add_mem
  zero_mem' := W.zero_mem
  smul_mem' r x hx := by
    obtain ⟨y, rfl⟩ := MulOpposite.op_surjective r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change (φ prm (Ideal.Quotient.mk (cKS prm) g)).unop x ∈ W
    rw [φ_mk]
    induction g using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact W.zero_mem
    | add g g' hg hg' => rw [map_add, MulOpposite.unop_add, LinearMap.add_apply]; exact W.add_mem hg hg'
    | single s a =>
      rw [MonoidAlgebra.lift_single, MulOpposite.unop_smul]
      exact W.smul_mem a (hW s x hx)

theorem mem_mkSub (W : Submodule prm.K (M prm)) (hW) (x : M prm) : x ∈ mkSub prm W hW ↔ x ∈ W :=
  Iff.rfl

/-! ### Moving points around the orbit -/

theorem inv_eq_of_apply {h : AnalyticTrans} {x y : ℝ} (hxy : h x = y) : h⁻¹ y = x := by
  rw [← hxy, inv_apply_apply]

/-- **Transport**: every orbit point is `s⁻¹ n` for some `s ∈ S` with `s(p) < n`. -/
theorem exists_transport (w : O prm) : ∃ (s : S prm) (h : (s : AnalyticTrans) prm.p < (n0 prm).val),
    move prm s (n0 prm) h = w := by
  set g := gO prm w
  have hgw : g w.val = n prm := gO_apply prm w
  have h1 : (n prm : ℝ) - 1 < g prm.p := by
    have : g (w.val - 1) < g prm.p := lt_iff_lt.2 (by linarith [w.property.2.1])
    rwa [map_sub_one, hgw] at this
  have h2 : g prm.p < n prm := by rw [← hgw]; exact lt_iff_lt.2 w.property.1
  obtain ⟨N, hN⟩ := exists_pow prm _ h1 h2 (p_lt_n prm)
  have hS : f prm ^ N * g ∈ S prm :=
    mem_S_of (by rw [mul_apply]; exact hN.le) (mul_mem (f_pow_mem prm N) (gO_mem prm w))
  refine ⟨⟨_, hS⟩, ?_, ?_⟩
  · change (f prm ^ N * g) prm.p < n prm
    rw [mul_apply]; exact pow_lt prm _ h2 N
  · apply Subtype.ext
    rw [move_val]
    change (f prm ^ N * g)⁻¹ (n prm) = w.val
    exact inv_eq_of_apply (by rw [mul_apply, hgw, pow_fix])

/-- **Isolation**: for `b < w` there is `s ∈ S` with `b ≤ s(p) < w` and `s⁻¹ w = n`. -/
theorem exists_isolate (w : O prm) {b : ℝ} (hb : b < w.val) :
    ∃ (s : S prm) (h : (s : AnalyticTrans) prm.p < w.val),
      b ≤ (s : AnalyticTrans) prm.p ∧ move prm s w h = n0 prm := by
  set g := gO prm w
  have hgw : g w.val = n prm := gO_apply prm w
  have hp1 : (n prm : ℝ) - 1 < prm.p := by linarith [n_lt prm]
  have hb' : g (max b prm.p) < n prm := by rw [← hgw]; exact lt_iff_lt.2 (max_lt hb w.property.1)
  obtain ⟨N, hN⟩ := exists_pow prm _ hp1 (p_lt_n prm) hb'
  have key : max b prm.p < (g⁻¹ * f prm ^ N) prm.p := by
    rw [mul_apply, ← lt_iff_lt (f := g), apply_inv_apply]; exact hN
  have hS : g⁻¹ * f prm ^ N ∈ S prm :=
    mem_S_of (le_trans (le_max_right _ _) key.le) (mul_mem (inv_mem (gO_mem prm w)) (f_pow_mem prm N))
  refine ⟨⟨_, hS⟩, ?_, le_trans (le_max_left _ _) key.le, ?_⟩
  · change (g⁻¹ * f prm ^ N) prm.p < w.val
    rw [mul_apply, ← lt_iff_lt (f := g), apply_inv_apply, hgw]
    exact pow_lt prm _ (p_lt_n prm) N
  · apply Subtype.ext
    rw [move_val]
    change (g⁻¹ * f prm ^ N)⁻¹ w.val = n prm
    exact inv_eq_of_apply (by rw [mul_apply, pow_fix]; exact inv_eq_of_apply hgw)

/-- **Realization**: every `l ∈ Λ` is the twist of some `s ∈ S` fixing `n`. -/
theorem exists_realize (l : Λ prm) : ∃ (s : S prm) (h : (s : AnalyticTrans) prm.p < (n0 prm).val),
    move prm s (n0 prm) h = n0 prm ∧ ex prm s (n0 prm) h = l := by
  obtain ⟨_, h, hh, hfix, rfl⟩ := l
  have hp1 : (n prm : ℝ) - 1 < prm.p := by linarith [n_lt prm]
  have hinv : h⁻¹ prm.p < n prm := by
    rw [← inv_eq_of_apply hfix]; exact lt_iff_lt.2 (p_lt_n prm)
  obtain ⟨N, hN⟩ := exists_pow prm _ hp1 (p_lt_n prm) hinv
  have key : prm.p < (h * f prm ^ N) prm.p := by
    rw [mul_apply, ← lt_iff_lt (f := h⁻¹), inv_apply_apply]; exact hN
  have hS : h * f prm ^ N ∈ S prm := mem_S_of key.le (mul_mem hh (f_pow_mem prm N))
  have hlt : ((⟨h * f prm ^ N, hS⟩ : S prm) : AnalyticTrans) prm.p < (n0 prm).val := by
    change (h * f prm ^ N) prm.p < n prm
    rw [mul_apply, ← hfix]; exact lt_iff_lt.2 (pow_lt prm _ (p_lt_n prm) N)
  have hfx : (h * f prm ^ N) (n prm) = n prm := by rw [mul_apply, pow_fix, hfix]
  have hmv : move prm ⟨_, hS⟩ (n0 prm) hlt = n0 prm :=
    Subtype.ext (by rw [move_val]; exact inv_eq_of_apply hfx)
  refine ⟨⟨_, hS⟩, hlt, hmv, Subtype.ext ?_⟩
  rw [ex_val, hmv]
  change cO prm (n0 prm) + ld (h * f prm ^ N) ((h * f prm ^ N)⁻¹ (n prm)) - cO prm (n0 prm) = _
  rw [inv_eq_of_apply hfx, ld_mul, pow_fix, ld_pow]
  ring

/-! ### `V` has no maximal `B`-submodule -/

theorem not_isCoatom_V (N : Submodule (B prm) (V prm)) : ¬ IsCoatom N := by
  intro hN
  obtain ⟨l0, hl0⟩ := exists_ne_zero_Λ prm
  set x : B prm := 1 - AddMonoidAlgebra.single l0 1 with hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [hx, sub_eq_zero, AddMonoidAlgebra.one_def] at h
    exact hl0 ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h).symm
  have hxu : ¬ IsUnit x := by
    intro hu
    have := hu.map (AddMonoidAlgebra.lift prm.K prm.K (Λ prm) 1)
    rw [hx, map_sub, map_one, AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul,
      sub_self] at this
    exact not_isUnit_zero this
  refine not_exists_isCoatom_of_divisible x hx0 hxu (fun a ha m => ?_) ⟨N, hN⟩
  have ha' : algebraMap (B prm) (V prm) a ≠ 0 :=
    fun h => ha ((IsFractionRing.injective (B prm) (V prm)) (by rw [h, map_zero]))
  exact ⟨(algebraMap (B prm) (V prm) a)⁻¹ * m, by rw [Algebra.smul_def, mul_inv_cancel_left₀ ha']⟩

/-! ### `M` has no maximal submodule -/

theorem nontrivial_M : Nontrivial (M prm) :=
  ⟨⟨Finsupp.single (n0 prm) 1, 0, by simp⟩⟩

theorem tw_mem_of {N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)} {v : V prm}
    (hv : Finsupp.single (n0 prm) v ∈ N) (l : Λ prm) : Finsupp.single (n0 prm) (tw prm l v) ∈ N := by
  obtain ⟨s, h, hmv, hex⟩ := exists_realize prm l
  have := act_mem prm s hv
  rwa [act_single_pos prm _ _ _ h, hmv, hex] at this

/-- The `B`-submodule `{v | δ_n v ∈ N}`. -/
noncomputable def N1 (N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)) : Submodule (B prm) (V prm) where
  carrier := {v | Finsupp.single (n0 prm) v ∈ N}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Finsupp.single_add]; exact N.add_mem ha hb
  zero_mem' := by simp
  smul_mem' b v hv := by
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      simp only [Set.mem_ofPred_eq, add_smul, Finsupp.single_add] at hb hb' ⊢
      exact N.add_mem hb hb'
    | single l a =>
      rw [show (AddMonoidAlgebra.single l a : B prm) = a • AddMonoidAlgebra.single l 1 by
        rw [AddMonoidAlgebra.smul_single', mul_one], smul_assoc]
      simp only [Set.mem_ofPred_eq]
      rw [← Finsupp.smul_single]
      exact ksmul_mem prm a (tw_mem_of prm hv l)

theorem mem_N1 {N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)} {v : V prm} :
    v ∈ N1 prm N ↔ Finsupp.single (n0 prm) v ∈ N := Iff.rfl

theorem single_mem {N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)} (w : O prm) {v : V prm}
    (hv : v ∈ N1 prm N) : Finsupp.single w v ∈ N := by
  obtain ⟨s, h, hmv⟩ := exists_transport prm w
  have hv' : tw prm (-ex prm s (n0 prm) h) v ∈ N1 prm N := (N1 prm N).smul_mem _ hv
  have := act_mem prm s hv'
  rwa [act_single_pos prm _ _ _ h, hmv, tw_neg'] at this

/-- The submodule of `M` of vectors with all components in a `B`-submodule `Q`. -/
noncomputable def compSub (Q : Submodule (B prm) (V prm)) : Submodule (R_31 prm)ᵐᵒᵖ (M prm) :=
  mkSub prm
    { carrier := {x | ∀ w, x w ∈ Q}
      add_mem' := fun hx hy w => by rw [Finsupp.add_apply]; exact Q.add_mem (hx w) (hy w)
      zero_mem' := fun w => by rw [Finsupp.zero_apply]; exact Q.zero_mem
      smul_mem' := fun a x hx w => by
        rw [Finsupp.smul_apply, ← algebraMap_smul (B prm)]; exact Q.smul_mem _ (hx w) }
    (by
      intro s x hx
      change ∀ w, _ ∈ Q
      intro w'
      rw [← Finsupp.sum_single x, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Q.sum_mem fun w _ => ?_
      rw [act_single]
      split_ifs with h
      · rw [Finsupp.single_apply]
        split_ifs
        · exact Q.smul_mem _ (hx w)
        · exact Q.zero_mem
      · exact Q.zero_mem)

theorem mem_compSub {Q : Submodule (B prm) (V prm)} {x : M prm} :
    x ∈ compSub prm Q ↔ ∀ w, x w ∈ Q := Iff.rfl

/-- Every component of an element of a proper submodule `N` lies in `N1 N`. -/
theorem comp_mem (N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)) {x : M prm} (hx : x ∈ N) (w : O prm) :
    x w ∈ N1 prm N := by
  classical
  set y := x.filter (fun w => x w ∉ N1 prm N) with hy
  have hz : x.filter (fun w => x w ∈ N1 prm N) ∈ N := by
    rw [← Finsupp.sum_single (x.filter _)]
    refine Submodule.sum_mem _ fun w _ => single_mem prm w ?_
    rw [Finsupp.filter_apply]
    split_ifs with h
    exacts [h, (N1 prm N).zero_mem]
  have hyN : y ∈ N := by
    have : y = x - x.filter (fun w => x w ∈ N1 prm N) := by
      rw [eq_sub_iff_add_eq, hy, add_comm]
      exact Finsupp.filter_add_filter_not _ _
    rw [this]; exact N.sub_mem hx hz
  by_contra hw
  have hyw : y w = x w := by rw [hy, Finsupp.filter_apply]; simp [hw]
  have hy0 : y.support.Nonempty := ⟨w, by
    rw [Finsupp.mem_support_iff, hyw]; exact fun h => hw (h ▸ (N1 prm N).zero_mem)⟩
  set w1 := y.support.max' hy0
  have hw1 : w1 ∈ y.support := Finset.max'_mem _ _
  set b := (insert prm.p ((y.support.erase w1).image Subtype.val)).max' (Finset.insert_nonempty _ _)
  have hb : b < w1.val := by
    rw [Finset.max'_lt_iff]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact w1.property.1
    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hz
      have hne := Finset.ne_of_mem_erase hw'
      exact Subtype.coe_lt_coe.2 (lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase hw')) hne)
  obtain ⟨s, h, hbs, hmv⟩ := exists_isolate prm w1 hb
  have hact : act prm s y = Finsupp.single (n0 prm) (tw prm (ex prm s w1 h) (y w1)) := by
    rw [← Finsupp.single_add_erase w1 y, map_add, act_single_pos prm _ _ _ h, hmv,
      Finsupp.single_add_erase]
    have : act prm s (y.erase w1) = 0 := by
      rw [← Finsupp.sum_single (y.erase w1), map_finsuppSum]
      refine Finset.sum_eq_zero fun w' hw' => act_single_neg prm _ _ _ ?_
      rw [Finsupp.support_erase] at hw'
      refine not_lt.2 (le_trans ?_ hbs)
      exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw'))
    rw [this, add_zero]
  have h1 : tw prm (ex prm s w1 h) (y w1) ∈ N1 prm N := by
    rw [mem_N1, ← hact]; exact act_mem prm s hyN
  have h2 : y w1 ∈ N1 prm N := by
    have := (N1 prm N).smul_mem (AddMonoidAlgebra.single (-ex prm s w1 h) 1) h1
    rwa [← tw_apply, tw_neg] at this
  have hyw1 : y w1 ≠ 0 := Finsupp.mem_support_iff.1 hw1
  rw [hy, Finsupp.filter_apply] at h2 hyw1
  by_cases hc : x w1 ∈ N1 prm N
  · simp [hc] at hyw1
  · simp [hc] at h2

/-- **The module `M` has no maximal submodule.** -/
theorem not_isCoatom (N : Submodule (R_31 prm)ᵐᵒᵖ (M prm)) : ¬ IsCoatom N := by
  intro hN
  have hN1 : N1 prm N ≠ ⊤ := by
    intro htop
    apply hN.1
    rw [Submodule.eq_top_iff']
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add x y hx hy => exact N.add_mem hx hy
    | single w v => exact single_mem prm w (htop ▸ Submodule.mem_top)
  obtain ⟨N2, h12, h2top⟩ : ∃ N2, N1 prm N < N2 ∧ N2 ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    exact not_isCoatom_V prm _ ⟨hN1, fun b hb => hcon b hb⟩
  obtain ⟨v, hv2, hv1⟩ := IsConcreteLE.exists_of_lt h12
  obtain ⟨v', hv'⟩ : ∃ v', v' ∉ N2 := by
    by_contra h
    push Not at h
    exact h2top (eq_top_iff.2 fun z _ => h z)
  have hsv : Finsupp.single (n0 prm) v ∈ compSub prm N2 := by
    rw [mem_compSub]; intro w
    rw [Finsupp.single_apply]; split_ifs
    exacts [hv2, N2.zero_mem]
  have hlt : N < compSub prm N2 :=
    lt_of_le_of_ne (fun x hx => (mem_compSub prm).2 fun w => h12.le (comp_mem prm N hx w))
      (fun heq => hv1 (by rw [mem_N1, heq]; exact hsv))
  have htop := hN.2 _ hlt
  have : Finsupp.single (n0 prm) v' ∈ compSub prm N2 := htop ▸ Submodule.mem_top
  exact hv' (by simpa using (mem_compSub prm).1 this (n0 prm))

end NotMax

end R_31

end DartLean
