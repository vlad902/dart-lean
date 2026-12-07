module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.QuasiFrobenius.DualRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import TauCeti.RingTheory.Semisimple.DoubleCentralizer

@[expose] public section

/-! # Trivial extensions `T(R, W)` by a simple faithful bimodule

This file develops the ring `T(R, W) = R ⊕ W` with `(a, m)(a', m') = (aa', a m' + m a')`
(Mathlib's `TrivSqZeroExt`) under the hypotheses of Nicholson–Yousif, *Quasi-Frobenius Rings*
(CUP 2003) **Theorem 8.15**: `R` a simple ring, `W` a bimodule that is **simple and injective as
a right `R`-module** and is the **unique** simple right `R`-module.  That theorem's conclusion —
`T(R, W)` is a **right Johns ring** — and the structure of its socles are what DART's
`RING_000056` (the Faith–Menal ring, N&Y Example 8.16) needs.

What is proved here, for `S = T(R, W)`:

* `smul_ne_zero_of_isSimpleModule`, `smul_surjective`, `faithfulSMul_op_of_isSimpleRing` (and
  TauCeti's `faithfulSMul_of_isSimpleRing` on the left) — over a simple ring a nonzero bimodule
  is faithful on both sides (`l_R(W) = r_R(W) = 0`, N&Y p. 211), so nonzero elements of `R` act
  bijectively on `W`;
* `socle_trivSqZeroExt_eq_bot` / `socle_trivSqZeroExt_eq_bot_of_isSimpleRing` — **the left socle
  of `S` is zero** whenever `R` is not a division ring: a minimal left ideal would have to be a
  simple left `R`-submodule of `W`, but `R u ≅ _R R` for every `u ≠ 0`.  So a right Johns ring need not have essential
  *left* socle; `LOG_000595` (see `RingTheorems/T_595.lean`) concludes it on the right;
* `socle_op_eq_sqZeroOp` and `isEssential_socle_op` — **the right socle is the square-zero ideal
  `0 ⊕ W`**, a simple right ideal, and it is essential (N&Y Lemma 8.7(2)(4) for these rings);
* `isNoetherianRing_op_trivSqZeroExt` — `S` is **right noetherian**, because it is `R ⊕ W` as a
  right `R`-module and right ideals of `S` are `R`-submodules;
* `isRightDualRing_trivSqZeroExt` — `S` is a **right dual ring** (N&Y Theorem 8.15 (2)⇒(1)), via
  `sqZero_le_of_ne_bot` (N&Y's Claim 2) and the cogenerator step
  `exists_smul_eq_zero_smul_ne_zero`, which is where injectivity and uniqueness of `W` are spent;
* `not_isArtinianRing_op_trivSqZeroExt` — `S` is **not right artinian** when `R` is a domain that
  is not a division ring, since right ideals of `R` order-embed into right ideals of `S` and a
  right artinian domain is a division ring (`isSimpleModule_self_of_isArtinian_op`).

Everything about right ideals is phrased with `Submodule Sᵐᵒᵖ S`, matching
`DartLean/Slop/QuasiFrobenius/DualRing.lean`; the socle statements are transported to `Ideal Sᵐᵒᵖ`, where
`P_100`/`P_101` evaluated on the right live.
-/

namespace DartLean

universe u

open TrivSqZeroExt

section TrivialExtension

variable {R W : Type u} [Ring R] [AddCommGroup W] [Module R W] [Module Rᵐᵒᵖ W]
  [SMulCommClass R Rᵐᵒᵖ W]

/-- **Nonzero elements of `R` act injectively on `W`.**  If `W` is simple as a right `R`-module
and faithful as a left `R`-module, then `r • w ≠ 0` whenever `r ≠ 0` and `w ≠ 0`: the kernel
`{w | r • w = 0}` is a *right* submodule of `W` (the two actions commute), hence is `⊥` or `⊤`,
and `⊤` would put `r` in the left annihilator of `W`.

(N&Y, *Quasi-Frobenius Rings*, proof of Theorem 8.15 (2)⇒(1): `l_R(W) = 0 = r_R(W)` because `R`
is a simple ring, and then `rW = W` for every `r ≠ 0`.) -/
theorem smul_ne_zero_of_isSimpleModule [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    {r : R} (hr : r ≠ 0) {w : W} (hw : w ≠ 0) : r • w ≠ 0 := by
  intro hrw
  refine hr (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := W) (m₁ := r) (m₂ := 0) fun x => ?_)
  let K : Submodule Rᵐᵒᵖ W :=
    { carrier := {w | r • w = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [smul_comm, hx, smul_zero] }
  have hKne : K ≠ ⊥ := fun h => hw (by simpa [K, h] using (Submodule.mem_bot Rᵐᵒᵖ).mp (h ▸ hrw))
  have hKtop : K = ⊤ := (hW.eq_bot_or_eq_top K).resolve_left hKne
  have : x ∈ K := hKtop ▸ Submodule.mem_top
  simpa [K] using this

omit [Module R W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **`W` is a faithful right `R`-module**, in the elementwise form used below: for `b ≠ 0` some
`w ∈ W` has `w * b ≠ 0`. -/
theorem exists_op_smul_ne_zero [FaithfulSMul Rᵐᵒᵖ W] {b : R} (hb : b ≠ 0) :
    ∃ w : W, (MulOpposite.op b) • w ≠ 0 := by
  by_contra h
  push Not at h
  refine hb (MulOpposite.op_injective (FaithfulSMul.eq_of_smul_eq_smul (M := Rᵐᵒᵖ) (α := W)
    (m₁ := MulOpposite.op b) (m₂ := MulOpposite.op 0) fun w => ?_))
  rw [h w, MulOpposite.op_zero, zero_smul]

/-- **The trivial extension `T(R, W)` has no minimal left ideal**, hence zero left socle, as soon
as

* `W` is simple as a right `R`-module and faithful on both sides, and
* `R` is not a division ring (witnessed by a left ideal `I` that is neither `⊥` nor `⊤`).

*Proof.*  Let `p` be a minimal left ideal and `0 ≠ (b, v) ∈ p`.  If `b ≠ 0` then
`(0, w)(b, v) = (0, w * b)` is a nonzero element of `p` for a suitable `w` (right faithfulness);
either way `p` contains `(0, u)` with `u ≠ 0`.  Then `{(0, a • u) | a ∈ I}` is a left ideal of
`T(R, W)` sitting strictly between `0` and `p`: it is nonzero because `a • u ≠ 0` for `a ≠ 0`, and
it misses `(0, u)` because `u = a • u` would force `1 - a = 0`, i.e. `1 ∈ I`.  This contradicts
minimality. ∎ -/
theorem socle_trivSqZeroExt_eq_bot [FaithfulSMul R W] [FaithfulSMul Rᵐᵒᵖ W]
    (hW : IsSimpleModule Rᵐᵒᵖ W) {I : Ideal R} (hI₀ : I ≠ ⊥) (hI₁ : I ≠ ⊤) :
    Ring.socle (TrivSqZeroExt R W) = ⊥ := by
  classical
  have hempty : {p : Ideal (TrivSqZeroExt R W) | IsSimpleModule (TrivSqZeroExt R W) p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hp
    have hatom : IsAtom p := isSimpleModule_iff_isAtom.mp hp
    -- `p` contains a nonzero element of the square-zero ideal `0 ⊕ W`
    obtain ⟨u, hu₀, hup⟩ : ∃ u : W, u ≠ 0 ∧ (inr u : TrivSqZeroExt R W) ∈ p := by
      obtain ⟨s, hs, hs₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hatom.1
      by_cases hb : s.fst = 0
      · refine ⟨s.snd, fun h => hs₀ (TrivSqZeroExt.ext (by simpa using hb) (by simpa using h)), ?_⟩
        have : (inr s.snd : TrivSqZeroExt R W) = s := TrivSqZeroExt.ext (by simp [hb]) (by simp)
        rwa [this]
      · obtain ⟨w, hw⟩ := exists_op_smul_ne_zero (W := W) hb
        refine ⟨(MulOpposite.op s.fst) • w, hw, ?_⟩
        have hmul : (inr w : TrivSqZeroExt R W) * s = inr ((MulOpposite.op s.fst) • w) :=
          TrivSqZeroExt.ext (by simp) (by simp)
        rw [← hmul]
        exact Ideal.mul_mem_left p _ hs
    -- the proper nonzero left ideal `I` cuts `p` down
    let q : Ideal (TrivSqZeroExt R W) :=
      { carrier := {x | ∃ a ∈ I, x = inr (a • u)}
        zero_mem' := ⟨0, I.zero_mem, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, I.add_mem ha hb, by rw [add_smul, inr_add]⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨c.fst * a, I.mul_mem_left _ ha, ?_⟩
          exact TrivSqZeroExt.ext (by simp) (by simp [mul_smul]) }
    have hqle : q ≤ p := by
      rintro _ ⟨a, ha, rfl⟩
      rw [← inl_mul_inr]
      exact Ideal.mul_mem_left p _ hup
    have hq₀ : q ≠ ⊥ := by
      obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀
      intro h
      have : (inr (a • u) : TrivSqZeroExt R W) = 0 := by
        have hmem : (inr (a • u) : TrivSqZeroExt R W) ∈ q := ⟨a, ha, rfl⟩
        simpa [h] using hmem
      exact smul_ne_zero_of_isSimpleModule hW ha₀ hu₀ (by simpa using congrArg TrivSqZeroExt.snd this)
    have hqne : q ≠ p := by
      intro h
      obtain ⟨a, ha, hau⟩ : (inr u : TrivSqZeroExt R W) ∈ q := h ▸ hup
      have hu : u = a • u := by simpa using congrArg TrivSqZeroExt.snd hau
      have h1 : (1 - a) • u = 0 := by rw [sub_smul, one_smul, ← hu, sub_self]
      have : (1 : R) - a = 0 := by
        by_contra hne
        exact smul_ne_zero_of_isSimpleModule hW hne hu₀ h1
      have ha1 : (1 : R) = a := by rwa [sub_eq_zero] at this
      exact hI₁ ((Ideal.eq_top_iff_one I).mpr (by rw [ha1]; exact ha))
    exact hq₀ (hatom.2 q (lt_of_le_of_ne hqle hqne))
  rw [Ring.socle_def, hempty, sSup_empty]

/-! ## Elementwise arithmetic in `T(R, W)`

`(a, m) * (0, w) = (0, a • w)` and `(0, w) * (a, m) = (0, w * a)`: multiplying into the
square-zero ideal `0 ⊕ W` only ever sees the `R`-component of the other factor. -/

omit [SMulCommClass R Rᵐᵒᵖ W] in
theorem mul_inr (x : TrivSqZeroExt R W) (w : W) :
    x * inr w = inr (x.fst • w) := TrivSqZeroExt.ext (by simp) (by simp)

omit [SMulCommClass R Rᵐᵒᵖ W] in
theorem inr_mul (x : TrivSqZeroExt R W) (w : W) :
    (inr w : TrivSqZeroExt R W) * x = inr ((MulOpposite.op x.fst) • w) :=
  TrivSqZeroExt.ext (by simp) (by simp)

omit [Module Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **`W` is a faithful left `R`-module**, elementwise: for `b ≠ 0` some `w ∈ W` has `b • w ≠ 0`. -/
theorem exists_smul_ne_zero [FaithfulSMul R W] {b : R} (hb : b ≠ 0) : ∃ w : W, b • w ≠ 0 := by
  by_contra h
  push Not at h
  exact hb (FaithfulSMul.eq_of_smul_eq_smul (M := R) (α := W) (m₁ := b) (m₂ := 0)
    fun w => by rw [h w, zero_smul])

/-! ## The square-zero ideal and the right socle

Under the standing hypotheses the square-zero ideal `0 ⊕ W` is a **simple right ideal** — it is
`W_R` — and it meets every nonzero right ideal, so it *is* the right socle and that socle is
essential.  This is N&Y Lemma 8.7(4) for these rings, obtained here by direct computation rather
than through Johns-ring theory. -/

variable (R W) in
/-- The square-zero ideal `0 ⊕ W` of `T(R, W)`, as a right ideal (a submodule for the right
multiplication action of `T(R, W)ᵐᵒᵖ`). -/
def sqZero : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W) where
  carrier := {x | x.fst = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [fst_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {x} hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    change (x * c.unop).fst = 0
    rw [fst_mul, hx, zero_mul]

@[simp] theorem mem_sqZero {x : TrivSqZeroExt R W} : x ∈ sqZero R W ↔ x.fst = 0 := Iff.rfl

theorem inr_mem_sqZero (w : W) : (inr w : TrivSqZeroExt R W) ∈ sqZero R W := by simp

theorem eq_inr_of_mem_sqZero {x : TrivSqZeroExt R W} (hx : x ∈ sqZero R W) : x = inr x.snd :=
  TrivSqZeroExt.ext (by simpa using hx) (by simp)

variable (R W) in
/-- The square-zero ideal read as a left ideal of `T(R, W)ᵐᵒᵖ`, which is where `socle` lives when
`P_100`/`P_101` are evaluated on the right. -/
def sqZeroOp : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ := opIdeal (sqZero R W)

@[simp] theorem mem_sqZeroOp {z : (TrivSqZeroExt R W)ᵐᵒᵖ} :
    z ∈ sqZeroOp R W ↔ z.unop.fst = 0 := Iff.rfl

/-- **Every nonzero right ideal meets `0 ⊕ W`.**  If `x` has `x.fst ≠ 0` then `x * (0, w)` is a
nonzero element of `0 ⊕ W` for a suitable `w`, by faithfulness of `_R W`. -/
theorem inf_sqZeroOp_ne_bot [FaithfulSMul R W] {K : Ideal (TrivSqZeroExt R W)ᵐᵒᵖ} (hK : K ≠ ⊥) :
    K ⊓ sqZeroOp R W ≠ ⊥ := by
  obtain ⟨z, hzK, hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  by_cases hfst : z.unop.fst = 0
  · have hmem : z ∈ K ⊓ sqZeroOp R W := Submodule.mem_inf.mpr ⟨hzK, mem_sqZeroOp.mpr hfst⟩
    exact fun h => hz₀ (by simpa [h] using hmem)
  · obtain ⟨w, hw⟩ := exists_smul_ne_zero (W := W) hfst
    have hmul : (MulOpposite.op (inr w : TrivSqZeroExt R W)) • z
        = MulOpposite.op (inr (z.unop.fst • w)) := by
      change MulOpposite.op (inr w) * z = _
      rw [← MulOpposite.op_unop z, ← MulOpposite.op_mul, MulOpposite.unop_op, mul_inr]
    have hmem : MulOpposite.op (inr (z.unop.fst • w) : TrivSqZeroExt R W) ∈ K ⊓ sqZeroOp R W :=
      Submodule.mem_inf.mpr ⟨hmul ▸ K.smul_mem _ hzK, by simp⟩
    intro h
    rw [h, Submodule.mem_bot] at hmem
    exact hw (by simpa using congrArg (fun y => (MulOpposite.unop y).snd) hmem)

/-- **`0 ⊕ W` is a simple right ideal**: it is `W_R`, which is simple. -/
theorem isAtom_sqZeroOp (hW : IsSimpleModule Rᵐᵒᵖ W) : IsAtom (sqZeroOp R W) := by
  have := hW
  have hWnt : Nontrivial W := IsSimpleModule.nontrivial Rᵐᵒᵖ W
  constructor
  · obtain ⟨u, hu⟩ := exists_ne (0 : W)
    intro hbot
    have : MulOpposite.op (inr u : TrivSqZeroExt R W) ∈ sqZeroOp R W := by simp
    rw [hbot, Submodule.mem_bot] at this
    exact hu (by simpa using congrArg (fun y => (MulOpposite.unop y).snd) this)
  · intro p hp
    by_contra hp₀
    -- `p` contains `op (inr u)` for some `u ≠ 0`, and then all of `op (inr (uR)) = 0 ⊕ W`
    obtain ⟨z, hzp, hz₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp₀
    have hzfst : z.unop.fst = 0 := hp.le hzp
    set u : W := z.unop.snd with hu
    have hzeq : z = MulOpposite.op (inr u) := by
      rw [← MulOpposite.op_unop z]
      exact congrArg MulOpposite.op (eq_inr_of_mem_sqZero hzfst)
    have hu₀ : u ≠ 0 := fun h => hz₀ (by rw [hzeq, h]; simp)
    refine absurd (le_antisymm hp.le fun y hy => ?_) hp.ne
    -- every `op (inr w)` lies in `p`
    have hspan : (⊤ : Submodule Rᵐᵒᵖ W) = Submodule.span Rᵐᵒᵖ {u} :=
      ((hW.eq_bot_or_eq_top (Submodule.span Rᵐᵒᵖ {u})).resolve_left fun h =>
        hu₀ (by simpa [h] using Submodule.mem_span_singleton_self (R := Rᵐᵒᵖ) u)).symm
    obtain ⟨c, hc⟩ : ∃ c : Rᵐᵒᵖ, c • u = y.unop.snd :=
      Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)
    have hyeq : y = (MulOpposite.op (inl c.unop : TrivSqZeroExt R W)) • z := by
      rw [hzeq]
      change y = MulOpposite.op (inl c.unop) * MulOpposite.op (inr u)
      rw [← MulOpposite.op_mul, inr_mul]
      simp only [fst_inl]
      rw [MulOpposite.op_unop c, hc, ← MulOpposite.op_unop y]
      exact congrArg MulOpposite.op (eq_inr_of_mem_sqZero (mem_sqZeroOp.mp hy))
    rw [hyeq]
    exact p.smul_mem _ hzp

/-- **The right socle of `T(R, W)` is `0 ⊕ W`** (N&Y Lemma 8.7(2) for these rings). -/
theorem socle_op_eq_sqZeroOp [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    Ring.socle (TrivSqZeroExt R W)ᵐᵒᵖ = sqZeroOp R W := by
  refine le_antisymm ?_ (TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr (isAtom_sqZeroOp hW)))
  refine TauCeti.socle_le fun p hp => ?_
  have hatom : IsAtom p := isSimpleModule_iff_isAtom.mp hp
  have := inf_sqZeroOp_ne_bot (W := W) hatom.1
  by_contra hle
  exact this (hatom.2 _ (lt_of_le_of_ne inf_le_left fun h => hle (h ▸ inf_le_right)))

/-- **The right socle is essential as a right ideal** (N&Y Lemma 8.7(4)). -/
theorem isEssential_socle_op [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    IsEssential (Ring.socle (TrivSqZeroExt R W)ᵐᵒᵖ) := by
  intro K hK
  rw [socle_op_eq_sqZeroOp hW, inf_comm]
  exact inf_sqZeroOp_ne_bot hK

/-! ## Right noetherianity

`T(R, W)` is right noetherian as soon as `R` is and `W_R` is simple: as a **right `R`-module**
`T(R, W)` is just `R ⊕ W`, and every right ideal of `T(R, W)` is in particular an `R`-submodule,
so a finite `R`-generating set generates it over `T(R, W)` as well. -/

variable (R) in
/-- `op : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ`: a ring, as a right module over itself, is the opposite ring as a left
module over itself. -/
def opSelfLinearEquiv : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun := MulOpposite.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl

omit [Module R W] [Module Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- A ring that is noetherian on one side is noetherian as a module over itself on that side. -/
theorem isNoetherian_self_of_isNoetherianRing_op [IsNoetherianRing Rᵐᵒᵖ] : IsNoetherian Rᵐᵒᵖ R :=
  isNoetherian_of_linearEquiv (opSelfLinearEquiv R).symm

omit [Module R W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- A simple module is noetherian: its only submodules are `⊥` and `⊤`, and `⊤` is generated by
any nonzero element. -/
theorem isNoetherian_of_isSimpleModule (hW : IsSimpleModule Rᵐᵒᵖ W) : IsNoetherian Rᵐᵒᵖ W := by
  have := hW
  have : Nontrivial W := IsSimpleModule.nontrivial Rᵐᵒᵖ W
  refine isNoetherian_def.mpr fun N => (hW.eq_bot_or_eq_top N).elim (fun h => h ▸ ⟨∅, by simp⟩) ?_
  intro h
  obtain ⟨u, hu⟩ := exists_ne (0 : W)
  refine ⟨{u}, ?_⟩
  rw [h, Finset.coe_singleton]
  exact ((hW.eq_bot_or_eq_top (Submodule.span Rᵐᵒᵖ {u})).resolve_left fun hc =>
    hu (by simpa [hc] using Submodule.mem_span_singleton_self (R := Rᵐᵒᵖ) u))

variable (R W) in
/-- `T(R, W) ≃ R × W` as right `R`-modules: the right action of `R` on the trivial extension is
componentwise. -/
def rightModuleEquivProd : TrivSqZeroExt R W ≃ₗ[Rᵐᵒᵖ] R × W where
  toFun x := (x.fst, x.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Module R W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **`T(R, W)` is noetherian as a right `R`-module** — it is `R ⊕ W` with `R` noetherian and `W`
simple. -/
theorem isNoetherian_right_module [IsNoetherianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    IsNoetherian Rᵐᵒᵖ (TrivSqZeroExt R W) := by
  have : IsNoetherian Rᵐᵒᵖ R := isNoetherian_self_of_isNoetherianRing_op (R := R)
  have : IsNoetherian Rᵐᵒᵖ W := isNoetherian_of_isSimpleModule hW
  exact isNoetherian_of_linearEquiv (rightModuleEquivProd R W).symm

omit [SMulCommClass R Rᵐᵒᵖ W] in
theorem op_smul_eq_mul_inl (r : Rᵐᵒᵖ) (x : TrivSqZeroExt R W) :
    r • x = x * inl r.unop := TrivSqZeroExt.ext (by simp) (by simp)

theorem op_smul_eq_mul_op (c : (TrivSqZeroExt R W)ᵐᵒᵖ) (x : TrivSqZeroExt R W) :
    c • x = x * c.unop := rfl

/-- **`T(R, W)` is right noetherian.**  Every right ideal is an `R`-submodule of the noetherian
right `R`-module `T(R, W)`, hence finitely generated over `R` — and the same finite set generates
it over `T(R, W)`. -/
theorem isNoetherianRing_op_trivSqZeroExt [IsNoetherianRing Rᵐᵒᵖ] (hW : IsSimpleModule Rᵐᵒᵖ W) :
    IsNoetherianRing (TrivSqZeroExt R W)ᵐᵒᵖ := by
  classical
  have hR : IsNoetherian Rᵐᵒᵖ (TrivSqZeroExt R W) := isNoetherian_right_module hW
  have key : IsNoetherian (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W) := by
    refine isNoetherian_def.mpr fun T => ?_
    -- read `T` as an `R`-submodule
    let T' : Submodule Rᵐᵒᵖ (TrivSqZeroExt R W) :=
      { carrier := (T : Set (TrivSqZeroExt R W))
        add_mem' := fun ha hb => T.add_mem ha hb
        zero_mem' := T.zero_mem
        smul_mem' := fun c x hx => by
          rw [op_smul_eq_mul_inl]
          exact T.smul_mem (MulOpposite.op (inl c.unop)) hx }
    obtain ⟨G, hG⟩ := (isNoetherian_def.mp hR) T'
    refine ⟨G, le_antisymm (Submodule.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
    · have : x ∈ T' := hG ▸ Submodule.subset_span hx
      exact this
    · have hx' : x ∈ Submodule.span Rᵐᵒᵖ (G : Set (TrivSqZeroExt R W)) := hG ▸ hx
      clear hx
      induction hx' using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul c a _ ha => rw [op_smul_eq_mul_inl]; exact Submodule.smul_mem _ _ ha
  have := key
  exact isNoetherian_of_linearEquiv (opSelfLinearEquiv (TrivSqZeroExt R W))

/-! ## Cogeneration: the unique simple module sees every proper ideal

If `W` is an injective module (Baer's criterion suffices) and *every* simple module is isomorphic
to `W`, then `W` is a cogenerator: for a left ideal `T` and `c ∉ T` there is `w ∈ W` killed by `T`
but not by `c`.  This is [NY03] Lemma 1.42 in the only form Theorem 8.15 uses it, and it is where
the "right V ring with a unique simple right module" hypothesis on Cohn's ring `D ⊗_F F(x)` is
spent. -/

section Cogenerator

variable {E V : Type u} [Ring E] [AddCommGroup V] [Module E V]

/-- **The cogenerator step.**  `T` a left ideal of `E`, `c ∉ T`: some `w ∈ V` has `T • w = 0` and
`c • w ≠ 0`.

*Proof.*  In `M = E ⧸ T` the class `m` of `c` is nonzero, so `ann(m) ≠ ⊤` sits inside a maximal
left ideal `N`; `E ⧸ N` is simple, hence isomorphic to `V`, which gives a map `E ∙ m → V` sending
`m` to something nonzero.  Injectivity of `V` extends it to `M`, and composing with `E ↠ M` gives
`x ↦ x • w`. -/
theorem exists_smul_eq_zero_smul_ne_zero (hBaer : Module.Baer E V)
    (huniq : ∀ (M : Type u) [AddCommGroup M] [Module E M], IsSimpleModule E M →
      Nonempty (M ≃ₗ[E] V))
    {T : Ideal E} {c : E} (hc : c ∉ T) :
    ∃ w : V, (∀ t ∈ T, t • w = 0) ∧ c • w ≠ 0 := by
  classical
  -- the class of `c` in `E ⧸ T` is nonzero
  set m : E ⧸ T := T.mkQ c with hm
  have hm₀ : m ≠ 0 := by
    rw [hm, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hc
  -- the cyclic submodule `E ∙ m`, presented as the range of `x ↦ x • m`
  set φ : E →ₗ[E] E ⧸ T := LinearMap.toSpanSingleton E (E ⧸ T) m with hφ
  have hφ1 : φ 1 = m := LinearMap.toSpanSingleton_apply_one E (E ⧸ T) m
  have hker : LinearMap.ker φ ≠ ⊤ := by
    intro h
    have h1 : (1 : E) ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hφ1] at h1
    exact hm₀ h1
  obtain ⟨N, hNmax, hNle⟩ := Ideal.exists_le_maximal (LinearMap.ker φ) hker
  -- `E ⧸ N` is simple, hence a copy of `V`
  have hsimple : IsSimpleModule E (E ⧸ N) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hNmax)
  obtain ⟨σ⟩ := huniq (E ⧸ N) hsimple
  set g : E →ₗ[E] V := σ.toLinearMap ∘ₗ N.mkQ with hg
  have hg1 : g 1 ≠ 0 := by
    intro h
    have h2 : σ (N.mkQ 1) = 0 := h
    have hq : (N.mkQ (1 : E) : E ⧸ N) = 0 := by simpa using congrArg σ.symm h2
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    exact hNmax.ne_top ((Ideal.eq_top_iff_one N).mpr hq)
  -- `g` kills `ker φ`, so it factors through `E ⧸ ker φ ≃ range φ`
  have hle : LinearMap.ker φ ≤ LinearMap.ker g := fun x hx => by
    have hxN : x ∈ N := hNle hx
    have hz : (N.mkQ x : E ⧸ N) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hxN
    rw [LinearMap.mem_ker, hg, LinearMap.comp_apply, hz, map_zero]
  set ψ₀ : LinearMap.range φ →ₗ[E] V :=
    (Submodule.liftQ (LinearMap.ker φ) g hle) ∘ₗ (φ.quotKerEquivRange).symm.toLinearMap with hψ₀
  have hψ₀m : ψ₀ ⟨m, ⟨1, hφ1⟩⟩ ≠ 0 := by
    have hcalc : (φ.quotKerEquivRange).symm ⟨m, ⟨1, hφ1⟩⟩ = (LinearMap.ker φ).mkQ 1 := by
      apply (φ.quotKerEquivRange).injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (by simpa using hφ1.symm)
    rw [hψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hcalc]
    simpa using hg1
  -- extend to all of `E ⧸ T` by injectivity of `V`
  obtain ⟨ψ, hψ⟩ := hBaer.extension_property (LinearMap.range φ).subtype
    (Submodule.injective_subtype _) ψ₀
  have hpoint : ψ m = ψ₀ ⟨m, ⟨1, hφ1⟩⟩ := LinearMap.congr_fun hψ ⟨m, ⟨1, hφ1⟩⟩
  refine ⟨ψ (T.mkQ 1), fun t ht => ?_, ?_⟩
  · have hz : (t • T.mkQ 1 : E ⧸ T) = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ht
    rw [← map_smul, hz, map_zero]
  · have hsm : c • (T.mkQ 1 : E ⧸ T) = m := by
      rw [← map_smul, smul_eq_mul, mul_one, hm]
    rw [← map_smul, hsm, hpoint]
    exact hψ₀m

end Cogenerator

/-! ## `T(R, W)` is a right dual ring (N&Y Theorem 8.15 (2)⇒(1))

Every nonzero right ideal of `T(R, W)` contains the square-zero ideal `0 ⊕ W` (N&Y's Claim 2), so
a right ideal is determined by the right ideal of `R` it projects onto — and the cogenerator step
above produces, for every `s` outside it, an element of `0 ⊕ W` that annihilates the ideal but not
`s`. -/

/-- `b • W = W` for `b ≠ 0`: the image is a nonzero right submodule of the simple module `W_R`. -/
theorem smul_surjective [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W) {b : R} (hb : b ≠ 0)
    (w : W) : ∃ w₁ : W, b • w₁ = w := by
  let I : Submodule Rᵐᵒᵖ W :=
    { carrier := {x : W | ∃ y : W, b • y = x}
      add_mem' := by
        rintro a c ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y + z, by rw [smul_add]⟩
      zero_mem' := ⟨0, smul_zero b⟩
      smul_mem' := by
        rintro d a ⟨y, rfl⟩
        exact ⟨d • y, by rw [smul_comm]⟩ }
  have hne : I ≠ ⊥ := by
    obtain ⟨y, hy⟩ := exists_smul_ne_zero (W := W) hb
    intro h
    have hmem : b • y ∈ I := ⟨y, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hy hmem
  have htop : I = ⊤ := (hW.eq_bot_or_eq_top I).resolve_left hne
  have : w ∈ I := htop ▸ Submodule.mem_top
  exact this

/-- **N&Y Claim 2**: every nonzero right ideal of `T(R, W)` contains `0 ⊕ W`. -/
theorem sqZero_le_of_ne_bot [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    {T : Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W)} (hT : T ≠ ⊥) : sqZero R W ≤ T := by
  obtain ⟨x, hxT, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
  intro y hy
  rw [eq_inr_of_mem_sqZero hy]
  by_cases hfst : x.fst = 0
  · -- `x = (0, u)` with `u ≠ 0`, and `(0, u) * (c, 0) = (0, u * c)` sweeps out all of `W`
    have hxmem : x ∈ sqZero R W := mem_sqZero.mpr hfst
    have hxeq : x = inr x.snd := eq_inr_of_mem_sqZero hxmem
    have hu₀ : x.snd ≠ 0 := fun h => hx₀ (by rw [hxeq, h]; simp)
    have hspan : (⊤ : Submodule Rᵐᵒᵖ W) = Submodule.span Rᵐᵒᵖ {x.snd} :=
      ((hW.eq_bot_or_eq_top (Submodule.span Rᵐᵒᵖ {x.snd})).resolve_left fun h =>
        hu₀ (by simpa [h] using Submodule.mem_span_singleton_self (R := Rᵐᵒᵖ) x.snd)).symm
    obtain ⟨c, hc⟩ : ∃ c : Rᵐᵒᵖ, c • x.snd = y.snd :=
      Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)
    have hrw : (inr y.snd : TrivSqZeroExt R W)
        = (MulOpposite.op (inl c.unop : TrivSqZeroExt R W)) • x := by
      rw [op_smul_eq_mul_op, MulOpposite.unop_op]
      conv_lhs => rw [← hc]
      rw [hxeq, inr_mul, fst_inl, MulOpposite.op_unop c]
      simp
    rw [hrw]
    exact T.smul_mem _ hxT
  · -- `x.fst ≠ 0`, so `x * (0, w₁) = (0, x.fst • w₁)` sweeps out all of `W`
    obtain ⟨w₁, hw₁⟩ := smul_surjective hW hfst y.snd
    have hrw : (inr y.snd : TrivSqZeroExt R W)
        = (MulOpposite.op (inr w₁ : TrivSqZeroExt R W)) • x := by
      rw [op_smul_eq_mul_op, MulOpposite.unop_op, mul_inr, hw₁]
    rw [hrw]
    exact T.smul_mem _ hxT

/-- **`T(R, W)` is a right dual ring**: every right ideal is a right annihilator.  This is the
substance of N&Y Theorem 8.15 (2)⇒(1), and with right noetherianity it makes `T(R, W)` a **right
Johns ring**.

*Proof.*  Let `T` be a right ideal and `s ∉ T`; we produce an element of `l(T)` not killing `s`.
`T = 0` is immediate.  Otherwise `0 ⊕ W ≤ T` (`sqZero_le_of_ne_bot`), so `s` is not even congruent
to an element of `T` modulo `0 ⊕ W`: its `R`-component avoids the right ideal `T.fst` of `R`.  The
cogenerator step gives `w ∈ W` with `w * T.fst = 0` and `w * s.fst ≠ 0`, and then `(0, w) ∈ l(T)`
while `(0, w) * s = (0, w * s.fst) ≠ 0`. -/
theorem isRightDualRing_trivSqZeroExt [FaithfulSMul R W] (hW : IsSimpleModule Rᵐᵒᵖ W)
    (hBaer : Module.Baer Rᵐᵒᵖ W)
    (huniq : ∀ (M : Type u) [AddCommGroup M] [Module Rᵐᵒᵖ M], IsSimpleModule Rᵐᵒᵖ M →
      Nonempty (M ≃ₗ[Rᵐᵒᵖ] W)) :
    IsRightDualRing (TrivSqZeroExt R W) := by
  intro T
  refine le_antisymm (fun s hs => ?_) (le_rAnn_lAnn T)
  by_contra hsT
  rcases eq_or_ne T ⊥ with rfl | hT
  · rw [lAnn_bot, rAnn_top, Submodule.mem_bot] at hs
    exact hsT (hs ▸ Submodule.zero_mem _)
  · have hA : sqZero R W ≤ T := sqZero_le_of_ne_bot hW hT
    -- the right ideal of `R` that `T` projects onto, read inside `Rᵐᵒᵖ`
    let Tbar : Ideal Rᵐᵒᵖ :=
      { carrier := {z : Rᵐᵒᵖ | ∃ t ∈ T, t.fst = z.unop}
        zero_mem' := ⟨0, T.zero_mem, by simp⟩
        add_mem' := by
          rintro a b ⟨t, htT, ht⟩ ⟨t', ht'T, ht'⟩
          exact ⟨t + t', T.add_mem htT ht'T, by rw [fst_add, ht, ht', MulOpposite.unop_add]⟩
        smul_mem' := by
          rintro c a ⟨t, htT, ht⟩
          refine ⟨t * inl c.unop, ?_, by rw [fst_mul, ht, fst_inl]; rfl⟩
          have := T.smul_mem (MulOpposite.op (inl c.unop : TrivSqZeroExt R W)) htT
          rwa [op_smul_eq_mul_op, MulOpposite.unop_op] at this }
    have hnot : MulOpposite.op s.fst ∉ Tbar := by
      rintro ⟨t, htT, ht⟩
      refine hsT ?_
      have hmem : s - t ∈ sqZero R W := by
        rw [mem_sqZero, fst_sub, ht]
        simp
      have := T.add_mem (hA hmem) htT
      rwa [sub_add_cancel] at this
    obtain ⟨w, hw₀, hwne⟩ := exists_smul_eq_zero_smul_ne_zero hBaer huniq hnot
    have ha : (inr w : TrivSqZeroExt R W) ∈ lAnn T := by
      rw [mem_lAnn]
      intro t ht
      rw [inr_mul, hw₀ (MulOpposite.op t.fst) ⟨t, ht, by simp⟩]
      simp
    have hzero := (mem_rAnn.mp hs) _ ha
    rw [inr_mul] at hzero
    exact hwne (by simpa using congrArg TrivSqZeroExt.snd hzero)

/-! ## Non-artinianity

`T(R, W)` inherits chain conditions from `R` in one direction for free: right ideals of `R` pull
back to right ideals of `T(R, W)` along `fst`, order-embedded.  So if `T(R, W)` were right
artinian, `R` would be a right artinian domain — that is, a division ring, which is exactly what
Cohn's `D ⊗_F F(x)` is not.  This is N&Y Example 8.16's "`T(R, D)` is not right artinian because,
if it were, then `R` would also be right artinian, and hence a field". -/

variable (R W) in
/-- Pullback along `fst` embeds the right ideals of `R` into those of `T(R, W)`. -/
def rightIdealEmbedding :
    Submodule Rᵐᵒᵖ R ↪o Submodule (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W) :=
  OrderEmbedding.ofMapLEIff
    (fun T =>
      { carrier := {x : TrivSqZeroExt R W | x.fst ∈ T}
        zero_mem' := by simp [T.zero_mem]
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, fst_add] at *
          exact T.add_mem ha hb
        smul_mem' := fun c {x} hx => by
          simp only [Set.mem_ofPred_eq] at *
          change (x * c.unop).fst ∈ T
          rw [fst_mul]
          exact T.smul_mem (MulOpposite.op c.unop.fst) hx })
    (by
      intro T T'
      constructor
      · intro h r hr
        have hmem : (inl r : TrivSqZeroExt R W) ∈ {x : TrivSqZeroExt R W | x.fst ∈ T} := by
          simpa using hr
        have := h hmem
        simpa using this
      · exact fun h _ hx => h hx)

omit [Module R W] [Module Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- A ring that is artinian on one side is artinian as a module over itself on that side. -/
theorem isArtinian_self_of_isArtinianRing_op [IsArtinianRing Rᵐᵒᵖ] : IsArtinian Rᵐᵒᵖ R :=
  isArtinian_of_linearEquiv (opSelfLinearEquiv R).symm

omit [Module R W] [Module Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **A right artinian domain is a division ring** (elementwise: every nonzero element is a unit,
by minimality in the chain `aR ⊇ a²R ⊇ ⋯`). -/
theorem isSimpleModule_self_of_isArtinian_op [IsDomain R] (h : IsArtinian Rᵐᵒᵖ R) :
    IsSimpleModule R R := by
  have := h
  have hunit : ∀ a : R, a ≠ 0 → ∃ b : R, b * a = 1 := by
    intro a ha
    obtain ⟨I, hImem, hmin⟩ := IsArtinian.set_has_minimal (R := Rᵐᵒᵖ) (M := R)
      {I : Submodule Rᵐᵒᵖ R | ∃ n : ℕ, I = Submodule.span Rᵐᵒᵖ {a ^ n}}
      ⟨Submodule.span Rᵐᵒᵖ {a ^ 0}, 0, rfl⟩
    obtain ⟨n, rfl⟩ := hImem
    have hle : Submodule.span Rᵐᵒᵖ {a ^ (n + 1)} ≤ Submodule.span Rᵐᵒᵖ {a ^ n} := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_span_singleton.mpr ⟨MulOpposite.op a, by rw [pow_succ]; rfl⟩
    have heq : Submodule.span Rᵐᵒᵖ {a ^ (n + 1)} = Submodule.span Rᵐᵒᵖ {a ^ n} :=
      le_antisymm hle (by
        by_contra hlt
        exact hmin _ ⟨n + 1, rfl⟩ (lt_of_le_of_ne hle fun hc => hlt (le_of_eq hc.symm)))
    obtain ⟨c, hc⟩ : ∃ c : Rᵐᵒᵖ, c • a ^ (n + 1) = a ^ n :=
      Submodule.mem_span_singleton.mp
        (heq ▸ Submodule.mem_span_singleton_self (R := Rᵐᵒᵖ) (a ^ n))
    have hc' : a ^ n * (a * c.unop) = a ^ n * 1 := by
      rw [mul_one, ← mul_assoc, ← pow_succ]
      exact hc
    have hac : a * c.unop = 1 := mul_left_cancel₀ (pow_ne_zero n ha) hc'
    refine ⟨c.unop, ?_⟩
    have : a * (c.unop * a) = a * 1 := by rw [← mul_assoc, hac, one_mul, mul_one]
    exact mul_left_cancel₀ ha this
  refine { eq_bot_or_eq_top := fun I => ?_ }
  rcases eq_or_ne I ⊥ with rfl | hI
  · exact Or.inl rfl
  · refine Or.inr ?_
    obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨b, hb⟩ := hunit a ha
    exact (Ideal.eq_top_iff_one I).mpr (hb ▸ I.smul_mem b haI)

/-- **`T(R, W)` is not right artinian** when `R` is a domain that is not a division ring — N&Y
Example 8.16's reason why the Faith–Menal ring refutes Johns's theorem. -/
theorem not_isArtinianRing_op_trivSqZeroExt [IsDomain R] (hR : ¬ IsSimpleModule R R) :
    ¬ IsArtinianRing (TrivSqZeroExt R W)ᵐᵒᵖ := by
  intro hart
  have hS : IsArtinian (TrivSqZeroExt R W)ᵐᵒᵖ (TrivSqZeroExt R W) :=
    isArtinian_self_of_isArtinianRing_op (R := TrivSqZeroExt R W)
  have hwf : WellFoundedLT (Submodule Rᵐᵒᵖ R) :=
    (rightIdealEmbedding R W).wellFoundedLT (β := Submodule (TrivSqZeroExt R W)ᵐᵒᵖ
      (TrivSqZeroExt R W))
  exact hR (isSimpleModule_self_of_isArtinian_op hwf)

/-! ## The hypotheses hold in every ring produced by N&Y Theorem 8.15

There `R` is a **simple** ring (N&Y Lemma 8.14: a right V ring with only one simple right module
is simple), and over a simple ring every nonzero bimodule is faithful on both sides. -/

omit [Module R W] [SMulCommClass R Rᵐᵒᵖ W] in
/-- **Over a simple ring, a nonzero bimodule is faithful as a right module** (`r_R(W) = 0`). -/
theorem faithfulSMul_op_of_isSimpleRing [IsSimpleRing R] [Nontrivial W] : FaithfulSMul Rᵐᵒᵖ W where
  eq_of_smul_eq_smul {m₁ m₂} h := by
    let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {r : R | ∀ w : W, (MulOpposite.op r) • w = 0}
      (by simp) (fun hx hy w => by simp [add_smul, hx w, hy w])
      (fun hx w => by simp [neg_smul, hx w])
      (fun {x y} hy w => by
        rw [MulOpposite.op_mul, mul_smul, hy (MulOpposite.op x • w)])
      (fun {x y} hx w => by rw [MulOpposite.op_mul, mul_smul, hx w, smul_zero])
    have hJ : J ≠ ⊤ := by
      intro htop
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      have : (1 : R) ∈ J := htop ▸ TwoSidedIdeal.mem_top R
      exact hw (by simpa using (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ 1).mp this w)
    have hmem : m₁.unop - m₂.unop ∈ J := by
      refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun w => ?_
      rw [MulOpposite.op_sub, MulOpposite.op_unop, MulOpposite.op_unop, sub_smul, h w, sub_self]
    have := (IsSimpleRing.simple.eq_bot_or_eq_top J).resolve_right hJ
    exact MulOpposite.unop_injective (sub_eq_zero.mp ((TwoSidedIdeal.mem_bot (R := R)).mp (this ▸ hmem)))

variable [Nontrivial R]

/-- **N&Y Theorem 8.15 shape.**  If `R` is a simple ring that is *not* a division ring and `W` is a
bimodule that is simple as a right `R`-module, then the trivial extension `T(R, W)` has **zero
left socle**.

Every non-right-artinian right Johns ring known — Faith–Menal's, N&Y Example 8.16 — is of this
form, so none of them has essential left socle. -/
theorem socle_trivSqZeroExt_eq_bot_of_isSimpleRing [IsSimpleRing R]
    (hW : IsSimpleModule Rᵐᵒᵖ W) (hR : ¬ IsSimpleModule R R) :
    Ring.socle (TrivSqZeroExt R W) = ⊥ := by
  classical
  have := hW
  have : Nontrivial W := IsSimpleModule.nontrivial Rᵐᵒᵖ W
  have := TauCeti.faithfulSMul_of_isSimpleRing (R := R) (M := W)
  have := faithfulSMul_op_of_isSimpleRing (R := R) (W := W)
  obtain ⟨I, hI₀, hI₁⟩ : ∃ I : Ideal R, I ≠ ⊥ ∧ I ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    exact hR { eq_bot_or_eq_top := fun I => (em (I = ⊥)).imp id (hcon I) }
  exact socle_trivSqZeroExt_eq_bot hW hI₀ hI₁

end TrivialExtension

end DartLean
