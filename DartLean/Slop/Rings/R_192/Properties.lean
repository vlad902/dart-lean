module

public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Completion.CountableMaximal
public import DartLean.Slop.Rings.R_192.Def
public import DartLean.Slop.RingProperties.P_15.Def
public import DartLean.Slop.Rings.R_192.Order
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import Mathlib.Algebra.Star.Free
public import DartLean.Slop.ChainConditions.SemiNoetherianLocalSeparated
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

/-! # `R_192`: ring-property facts

Proofs of `P_m` facts about `R_192` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- The constant-term ring homomorphism `ℚ⟪X, Y⟫ →+* ℚ`: the level-`1` truncation
`ℚ⟪X, Y⟫ → ℚ⟨X, Y⟩ ⧸ 𝔞`, followed by the identification `ℚ⟨X, Y⟩ ⧸ 𝔞 ≅ ℚ` (`𝔞 = ker ε`). -/
noncomputable def R_192Aug : R_192 →+* ℚ :=
  (Ideal.Quotient.lift (R_192I ^ 1) (R_192.aug : R_192Free →+* ℚ) (by
    intro a ha
    rw [Submodule.pow_one, R_192I_eq_ker, RingHom.mem_ker] at ha
    exact ha)).comp (R_192.evalHom 1)

/-- **`PROP_000044` (IBN) for `RING_000192`**, and the `P_44` half of `PROP_000015`
(`P_15_R_192`).  The Magnus algebra has `ℚ` as a quotient (the constant
term), and IBN pulls back along any ring homomorphism. -/
@[dart_ring_property]
theorem P_44_R_192 : P_44 R_192 := by
  dsimp [P_44]
  exact invariantBasisNumber_of_ringHom R_192Aug

end

section

/-! ### `RING_000192` (the Magnus algebra) is a semifir

DART records `PROP_000015` **true**.  `P_15 R` is the conjunction

* `∀ I : Ideal R, I.FG → Module.Free R I` — every finitely generated left ideal is free, and
* `P_44 R` — invariant basis number.

The second conjunct is `P_44_R_192`.

The first conjunct is Cohn's theorem that a complete inversely filtered ring with the inverse
weak algorithm is a semifir (*Free Ideal Rings and Localization in General Rings*, CUP 2006,
Theorem 2.9.5 together with Proposition 2.9.9), proved here in three layers:

* `DartLean.InvFiltration.free_of_fg` (`DartLean/Slop/FreeAlgebra/InverseWeakAlgorithm.lean`) — Cohn's
  Theorem 2.9.5 for an arbitrary complete inversely filtered ring, via Cohn's Lemmas 2.9.3
  and 2.9.4;
* `R_192.isComplete_invFiltration` and `R_192.hasIWA` (`DartLean/Slop/Rings/R_192/Order.lean`) —
  the two hypotheses for `ℚ⟪X, Y⟫`, the second by transferring Cohn's *ordinary* weak algorithm
  from the associated graded ring `ℚ⟨X, Y⟩` (`FA.hasWeakAlgorithm_filtration`, in
  `DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean`) through leading forms;
* `R_192.free_of_fg_ideal` — the conclusion.

The complementary fact (relevant to `PROP_000093`, which DART records **false**) is Cohn's
Proposition 5.9.9 / Exercise 3.3.9: for `|X| > 1` the power series ring `k⟪X⟫` is not a fir.  So
`P_15` true / `P_93` false is exactly Cohn's dichotomy and both DART booleans are right. -/

/-- **`PROP_000015` ("semi free ideal ring") for `RING_000192`.**  DART records **true**; this is
P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Theorem 2.9.5
(p. 160) together with Proposition 2.9.9 (p. 161). -/
@[dart_ring_property]
theorem P_15_R_192 : P_15 R_192 :=
  ⟨R_192.free_of_fg_ideal, P_44_R_192⟩

end

section

/-! ### `RING_000192` is local

DART records `PROP_000023` ("local") as directly input `true` for the Magnus algebra.  A formal
power series `f ∈ ℚ⟪X, Y⟫` is a unit exactly when its constant term is nonzero; the inverse is
assembled level by level from the tower, where it exists because
`f = c·(1 + v)` with `c ∈ ℚˣ` and `v ∈ (X, Y)` **nilpotent** modulo `Iⁿ`.  Compatibility of the
levelwise inverses is free: two-sided inverses are unique and `R_192.proj` is a ring hom. -/

namespace R_192

instance : Subsingleton (R_192Quot 0) :=
  Ideal.Quotient.subsingleton_iff.2 (by simp)

/-- **Every truncation of a power series with nonzero constant term is a unit.** -/
theorem isUnit_coeff {f : R_192} (h1 : coeff f 1 ≠ 0) (n : ℕ) : IsUnit (coeff f n) := by
  rcases n with _ | n
  · exact isUnit_of_subsingleton _
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (I := R_192I ^ (n + 1)) (coeff f (n + 1))
  have hu' : evalHom (n + 1) f = Ideal.Quotient.mk (R_192I ^ (n + 1)) u := hu.symm
  -- the constant term of any representative is the level-`1` truncation, hence nonzero
  have h1u : evalHom 1 f = Ideal.Quotient.mk (R_192I ^ 1) u :=
    AdicTower.compat_le R_192I evalHom_compat (Nat.succ_le_succ (Nat.zero_le n)) f u hu'
  have hc : aug u ≠ 0 := by
    intro hcon
    refine h1 ?_
    rw [show coeff f 1 = evalHom 1 f from rfl, h1u, Ideal.Quotient.eq_zero_iff_mem,
      Submodule.pow_one, R_192I_eq_ker, RingHom.mem_ker]
    exact hcon
  set c : ℚ := aug u with hcdef
  set w : R_192Free := u - algebraMap ℚ R_192Free c with hwdef
  have hwmem : w ∈ R_192I := sub_algebraMap_aug_mem u
  set v : R_192Free := algebraMap ℚ R_192Free c⁻¹ * w with hvdef
  have hvmem : v ∈ R_192I := Ideal.mul_mem_left _ _ hwmem
  have hcc : algebraMap ℚ R_192Free c * algebraMap ℚ R_192Free c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hfactor : u = algebraMap ℚ R_192Free c * (1 + v) := by
    rw [hvdef, mul_add, mul_one, ← mul_assoc, hcc, one_mul, hwdef]
    abel
  -- `v` is nilpotent modulo `I ⁿ⁺¹`
  have hnil : IsNilpotent (mkQuot (n + 1) v) := by
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, mkQuot_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow hvmem _
  have hunit1 : IsUnit (1 + mkQuot (n + 1) v) := hnil.isUnit_one_add
  have hunitc : IsUnit (algebraMap ℚ (R_192Quot (n + 1)) c) :=
    (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℚ (R_192Quot (n + 1)))
  have : coeff f (n + 1) = algebraMap ℚ (R_192Quot (n + 1)) c * (1 + mkQuot (n + 1) v) := by
    rw [show coeff f (n + 1) = mkQuot (n + 1) u from hu.symm, hfactor, map_mul, map_add, map_one,
      algebraMap_quot]
  rw [this]
  exact hunitc.mul hunit1

/-- **A power series with nonzero constant term is a unit.** -/
theorem isUnit_of_coeff_one_ne_zero {f : R_192} (h1 : coeff f 1 ≠ 0) : IsUnit f := by
  set ginv : ∀ n, R_192Quot n := fun n => ((isUnit_coeff h1 n).unit⁻¹ : (R_192Quot n)ˣ) with hginv
  have hleft : ∀ n, ginv n * coeff f n = 1 := fun n => (isUnit_coeff h1 n).val_inv_mul
  have hright : ∀ n, coeff f n * ginv n = 1 := fun n => (isUnit_coeff h1 n).mul_val_inv
  have hcompat : ∀ n, proj n (ginv (n + 1)) = ginv n := by
    intro n
    have h1' : proj n (ginv (n + 1)) * coeff f n = 1 := by
      rw [← coeff_proj f n, ← map_mul, hleft (n + 1), map_one]
    calc proj n (ginv (n + 1)) = proj n (ginv (n + 1)) * (coeff f n * ginv n) := by
          rw [hright n, mul_one]
      _ = (proj n (ginv (n + 1)) * coeff f n) * ginv n := by rw [mul_assoc]
      _ = ginv n := by rw [h1', one_mul]
  refine ⟨⟨f, ⟨ginv, hcompat⟩, ?_, ?_⟩, rfl⟩
  · exact ext_coeff fun n => by rw [coeff_mul, coeff_one]; exact hright n
  · exact ext_coeff fun n => by rw [coeff_mul, coeff_one]; exact hleft n

end R_192

instance R_192_isLocalRing : IsLocalRing R_192 where
  isUnit_or_isUnit_of_add_one {a b} hab := by
    by_cases h : R_192.coeff a 1 = 0
    · refine Or.inr (R_192.isUnit_of_coeff_one_ne_zero ?_)
      have hsum : R_192.coeff a 1 + R_192.coeff b 1 = 1 := by
        rw [← R_192.coeff_add, hab, R_192.coeff_one]
      rw [h, zero_add] at hsum
      rw [hsum]
      exact one_ne_zero
    · exact Or.inl (R_192.isUnit_of_coeff_one_ne_zero h)

/-- DART records `PROP_000023` ("local") as directly input `true` for `RING_000192`. -/
@[dart_ring_property]
theorem P_23_R_192 : P_23 R_192 := R_192_isLocalRing

end

section

/-! ### `RING_000192` is uncountable

DART records `PROP_000149` ("countable") as directly input `false` for the Magnus algebra.  The
one-variable power series `∑_k c_k Xᵏ` are genuine elements of the completion (their truncations
are compatible because `Xⁿ ∈ Iⁿ`), and distinct coefficient sequences give distinct series: at
the first index `k` where they differ, the difference of the level-`(k+1)` truncations is
`(c_k − d_k)·Xᵏ`, a word of length `k`, hence not in `I ᵏ⁺¹`. -/

namespace R_192

theorem length_of_pow {σ : Type*} (g : σ) (k : ℕ) :
    (FreeMonoid.of g ^ k).toList.length = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih]; simp

/-- The truncation `∑_{j < n} c_j Xʲ` of a one-variable power series. -/
noncomputable def trunc (c : ℕ → ℚ) (n : ℕ) : R_192Free :=
  ∑ j ∈ Finset.range n, algebraMap ℚ R_192Free (c j) * FA.gen 0 ^ j

theorem gen_pow_mem (k : ℕ) : (FA.gen (K := ℚ) (0 : Fin 2) : R_192Free) ^ k ∈ R_192I ^ k := by
  rw [R_192I]
  exact Ideal.pow_mem_pow (FA.gen_mem_augIdeal 0) k

/-- The power series `∑_k c_k Xᵏ ∈ ℚ⟪X, Y⟫`. -/
noncomputable def series (c : ℕ → ℚ) : R_192 :=
  ⟨fun n => mkQuot n (trunc c n), by
    intro n
    change proj n (mkQuot (n + 1) (trunc c (n + 1))) = mkQuot n (trunc c n)
    rw [proj_mkQuot, mkQuot_apply, mkQuot_apply, Ideal.Quotient.eq]
    have hsub : trunc c (n + 1) - trunc c n
        = algebraMap ℚ R_192Free (c n) * FA.gen 0 ^ n := by
      simp [trunc, Finset.sum_range_succ]
    rw [hsub]
    exact Ideal.mul_mem_left _ _ (gen_pow_mem n)⟩

@[simp] theorem coeff_series (c : ℕ → ℚ) (n : ℕ) :
    coeff (series c) n = mkQuot n (trunc c n) := rfl

theorem series_injective : Function.Injective series := by
  classical
  intro c d h
  by_contra hne
  have hex : ∃ k, c k ≠ d k := Function.ne_iff.mp hne
  set k := Nat.find hex with hkdef
  have hk : c k ≠ d k := Nat.find_spec hex
  have hlt : ∀ j, j < k → c j = d j := fun j hj => not_not.mp (Nat.find_min hex hj)
  have heq : mkQuot (k + 1) (trunc c (k + 1)) = mkQuot (k + 1) (trunc d (k + 1)) := by
    have := congrArg (fun f => coeff f (k + 1)) h
    simpa using this
  rw [mkQuot_apply, mkQuot_apply, Ideal.Quotient.eq] at heq
  have hzero : ∀ j ∈ Finset.range k,
      algebraMap ℚ R_192Free (c j) * FA.gen 0 ^ j
        - algebraMap ℚ R_192Free (d j) * FA.gen 0 ^ j = 0 := by
    intro j hj
    rw [hlt j (Finset.mem_range.mp hj), sub_self]
  have hdiff : trunc c (k + 1) - trunc d (k + 1)
      = algebraMap ℚ R_192Free (c k - d k) * FA.gen 0 ^ k := by
    rw [trunc, trunc, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      Finset.sum_eq_zero hzero, zero_add, map_sub, sub_mul]
  rw [hdiff, R_192I] at heq
  have hlow := FA.lowDeg_of_mem_augIdeal_pow (K := ℚ) (σ := Fin 2) heq
  have hsingle : (algebraMap ℚ R_192Free (c k - d k) * FA.gen 0 ^ k)
      = MonoidAlgebra.single (FreeMonoid.of (0 : Fin 2) ^ k) (c k - d k) := by
    rw [FA.gen, MonoidAlgebra.single_pow, one_pow, Algebra.algebraMap_eq_smul_one,
      MonoidAlgebra.one_def, MonoidAlgebra.smul_single, MonoidAlgebra.single_mul_single, one_mul,
      smul_eq_mul, mul_one, mul_one]
  have hmem : (FreeMonoid.of (0 : Fin 2) ^ k)
      ∈ (algebraMap ℚ R_192Free (c k - d k) * FA.gen 0 ^ k).coeff.support := by
    rw [hsingle]
    simpa [MonoidAlgebra.coeff_single] using sub_ne_zero_of_ne hk
  have hlen := hlow _ hmem
  rw [length_of_pow] at hlen
  omega

end R_192

/-- The Magnus algebra is uncountable: the one-variable power series `∑ c_k Xᵏ` already give a
copy of `ℕ → ℚ` inside it. -/
theorem R_192_not_countable : ¬ Countable R_192 := by
  intro hc
  have huc : Uncountable (ℕ → Bool) := uncountable_nat_arrow_bool
  have hinj : Function.Injective
      (fun b : ℕ → Bool => R_192.series (fun k => if b k then 1 else 0)) := by
    intro b₁ b₂ hb
    have := R_192.series_injective hb
    funext k
    have hk := congrFun this k
    by_cases h1 : b₁ k <;> by_cases h2 : b₂ k <;> simp [h1, h2] at hk ⊢
  exact Uncountable.not_countable (α := ℕ → Bool) hinj.countable

/-- DART records `PROP_000149` ("countable") as directly input `false` for `RING_000192`. -/
@[dart_ring_property]
theorem not_P_149_R_192 : ¬ P_149 R_192 := by
  dsimp [P_149]
  exact R_192_not_countable

end

section

open MonoidAlgebraStar

namespace R_192

/-! ### `RING_000192` (the Magnus algebra `ℚ⟪X, Y⟫`) is involutive

DART's recorded reason for `PROP_000163` is *"Reverse the monomials"*.  `R_192` is built in
`Def.lean` as the inverse limit of the tower `ℚ⟨X, Y⟩ ⧸ Iⁿ`, `I = (X, Y)`, so the involution is
assembled in three steps:

1. **On the free algebra.**  `ℚ⟨X, Y⟩` is `MonoidAlgebra ℚ (FreeMonoid (Fin 2))`, and word
   reversal is a monoid anti-automorphism of `FreeMonoid (Fin 2)`; `MonoidAlgebraStar.rev`
   turns it into an involutive anti-automorphism `revFA` of `ℚ⟨X, Y⟩`.
2. **It preserves `Iⁿ`.**  `revFA` fixes each generator and `I` is two-sided, so `revFA I ⊆ I`
   (`revFA_mem_augIdeal`, a `Submodule.span_induction`); reversing a product of `n` elements of
   `I` gives a product of `n` elements of `I`, so `revFA Iⁿ ⊆ Iⁿ` (`revFA_mem_pow`).  Hence it
   descends to each stage of the tower (`revQ`).
3. **It is compatible with the tower.**  `proj` commutes with `revQ` (`proj_revQ`), so the
   coordinatewise map preserves the inverse limit.
-/

/-! ### Step 1: reversal on the free algebra -/

/-- Word reversal, as a monoid anti-endomorphism `FreeMonoid σ →* (FreeMonoid σ)ᵐᵒᵖ`. -/
def revMonoid (σ : Type*) : FreeMonoid σ →* (FreeMonoid σ)ᵐᵒᵖ where
  toFun w := MulOpposite.op (star w)
  map_one' := rfl
  map_mul' a b := by rw [star_mul]; rfl

/-- Reversal of monomials on `ℚ⟨X, Y⟩`. -/
noncomputable def revFA : R_192Free → R_192Free := rev (θ := revMonoid (Fin 2))

theorem revFA_involutive : Function.Involutive revFA :=
  rev_involutive fun _m => star_star _

theorem revFA_zero : revFA 0 = 0 := rev_zero
theorem revFA_one : revFA 1 = 1 := rev_one
theorem revFA_add (a b : R_192Free) : revFA (a + b) = revFA a + revFA b := rev_add a b
theorem revFA_mul (a b : R_192Free) : revFA (a * b) = revFA b * revFA a := rev_mul a b

theorem revFA_gen (g : Fin 2) : revFA (FA.gen g) = FA.gen g := by
  change rev (θ := revMonoid (Fin 2)) (MonoidAlgebra.of ℚ (FreeMonoid (Fin 2)) (FreeMonoid.of g))
    = FA.gen g
  rw [rev_of]
  rfl

/-! ### Step 2: `revFA` preserves the powers of the augmentation ideal -/

theorem revFA_mem_augIdeal {x : R_192Free} (hx : x ∈ R_192I) : revFA x ∈ R_192I := by
  rw [R_192I, FA.augIdeal] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      rw [revFA_gen]
      exact FA.gen_mem_augIdeal g
  | zero => rw [revFA_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [revFA_add]; exact Ideal.add_mem _ ha hb
  | smul c a _ ha =>
      rw [smul_eq_mul, revFA_mul]
      exact Ideal.mul_mem_right _ _ ha

theorem revFA_mem_pow : ∀ (n : ℕ) {x : R_192Free}, x ∈ R_192I ^ n → revFA x ∈ R_192I ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx
      rw [Ideal.IsTwoSided.pow_succ]
      refine Submodule.mul_induction_on (C := fun y => revFA y ∈ R_192I * R_192I ^ n) hx
        ?_ ?_
      · intro a ha b hb
        rw [revFA_mul]
        exact Submodule.mul_mem_mul (revFA_mem_augIdeal hb) (ih ha)
      · intro a b ha hb
        rw [revFA_add]
        exact Submodule.add_mem _ ha hb

/-! ### Step 3: the descent to the tower, and the involution -/

/-- `a ↦ op (a^rev mod Iⁿ)`, a ring homomorphism into the opposite of the `n`-th stage. -/
noncomputable def revQuotHom (n : ℕ) : R_192Free →+* (R_192Quot n)ᵐᵒᵖ where
  toFun a := MulOpposite.op (mkQuot n (revFA a))
  map_one' := by rw [revFA_one, map_one, MulOpposite.op_one]
  map_mul' a b := by rw [revFA_mul, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [revFA_zero, map_zero, MulOpposite.op_zero]
  map_add' a b := by rw [revFA_add, map_add, MulOpposite.op_add]

/-- The descent of reversal to `ℚ⟨X, Y⟩ ⧸ Iⁿ`. -/
noncomputable def revQuot (n : ℕ) : R_192Quot n →+* (R_192Quot n)ᵐᵒᵖ :=
  Ideal.Quotient.lift (R_192I ^ n) (revQuotHom n) fun a ha => by
    change MulOpposite.op (mkQuot n (revFA a)) = 0
    rw [mkQuot_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (revFA_mem_pow n ha),
      MulOpposite.op_zero]

/-- Reversal on the `n`-th stage of the tower. -/
noncomputable def revQ (n : ℕ) (x : R_192Quot n) : R_192Quot n := (revQuot n x).unop

theorem revQ_mk (n : ℕ) (a : R_192Free) : revQ n (mkQuot n a) = mkQuot n (revFA a) := by
  rw [revQ, revQuot, mkQuot_apply, Ideal.Quotient.lift_mk]
  rfl

theorem revQ_mul (n : ℕ) (x y : R_192Quot n) : revQ n (x * y) = revQ n y * revQ n x := by
  rw [revQ, revQ, revQ, map_mul, MulOpposite.unop_mul]

theorem revQ_add (n : ℕ) (x y : R_192Quot n) : revQ n (x + y) = revQ n x + revQ n y := by
  rw [revQ, revQ, revQ, map_add, MulOpposite.unop_add]

theorem revQ_involutive (n : ℕ) (x : R_192Quot n) : revQ n (revQ n x) = x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show Ideal.Quotient.mk (R_192I ^ n) a = mkQuot n a from rfl, revQ_mk, revQ_mk,
    revFA_involutive a]

theorem proj_revQ (n : ℕ) (x : R_192Quot (n + 1)) :
    proj n (revQ (n + 1) x) = revQ n (proj n x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [show Ideal.Quotient.mk (R_192I ^ (n + 1)) a = mkQuot (n + 1) a from rfl, revQ_mk,
    proj_mkQuot, proj_mkQuot, revQ_mk]

/-- The involution of the Magnus algebra: reverse every monomial, level by level. -/
noncomputable def starFun (f : R_192) : R_192 :=
  ⟨fun n => revQ n (coeff f n), fun n => by rw [proj_revQ, coeff_proj]⟩

@[simp] theorem coeff_starFun (f : R_192) (n : ℕ) : coeff (starFun f) n = revQ n (coeff f n) :=
  rfl

/-- **Monomial reversal is an involutive anti-automorphism of `ℚ⟪X, Y⟫`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing R_192 where
  star := starFun
  star_involutive f := ext_coeff fun n => by rw [coeff_starFun, coeff_starFun, revQ_involutive]
  star_mul f g := ext_coeff fun n => by
    rw [coeff_starFun, coeff_mul, revQ_mul, coeff_mul, coeff_starFun, coeff_starFun]
  star_add f g := ext_coeff fun n => by
    rw [coeff_starFun, coeff_add, revQ_add, coeff_add, coeff_starFun, coeff_starFun]

end R_192

/-- **`PROP_000163` ("involutive") for `RING_000192`**, the Magnus algebra `ℚ⟪X, Y⟫`. -/
@[dart_ring_property]
theorem P_163_R_192 : P_163 R_192 := ⟨R_192.starRing⟩

end

section

/-! ### `RING_000192` is left semi-Noetherian (`PROP_000176`)

The Magnus algebra `ℚ⟪X, Y⟫` is local (`R_192_isLocalRing`) and separated for the order
filtration `F n = {f | coeff f n = 0}`: `F 0 = R` (`R_192Quot 0` is trivial), elements of `J(R)`
are nonunits, hence have vanishing constant term, so `J · F n ⊆ F (n + 1)`
(`coeff_mul_eq_zero`), and `⋂ F n = 0` (`ext_coeff`).  The local separated criterion (C4)
applies. -/

namespace R_192

open R_192

/-- The order filtration, as left ideals. -/
noncomputable def F (n : ℕ) : Ideal R_192 where
  carrier := {f | coeff f n = 0}
  add_mem' {a b} ha hb := by
    change coeff (a + b) n = 0
    rw [coeff_add, ha, hb, add_zero]
  zero_mem' := coeff_zero n
  smul_mem' c x hx := by
    change coeff (c * x) n = 0
    rw [coeff_mul, show coeff x n = 0 from hx, mul_zero]

theorem F_zero : F 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ => Subsingleton.elim _ _

theorem coeff_one_eq_zero_of_mem_jacobson {a : R_192} (ha : a ∈ Ring.jacobson R_192) :
    coeff a 1 = 0 := by
  by_contra h
  obtain ⟨u, rfl⟩ := isUnit_of_coeff_one_ne_zero h
  have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha) (-(↑u⁻¹ : R_192))
  rw [neg_mul, Units.inv_mul, add_neg_cancel] at this
  exact not_isUnit_zero this

theorem mul_mem_F (n : ℕ) (a : R_192) (ha : a ∈ Ring.jacobson R_192) (b : R_192)
    (hb : b ∈ F n) : a * b ∈ F (n + 1) := by
  have h := coeff_mul_eq_zero (coeff_one_eq_zero_of_mem_jacobson ha) (show coeff b n = 0 from hb)
  change coeff (a * b) (n + 1) = 0
  rwa [add_comm] at h

theorem eq_zero_of_mem_F (x : R_192) (hx : ∀ n, x ∈ F n) : x = 0 :=
  ext_coeff fun n => (hx n).trans (coeff_zero n).symm

end R_192

/-- **`RING_000192` is left semi-Noetherian**: local and separated (C4). -/
@[dart_ring_property]
theorem P_176_left_R_192 : P_176.left R_192 :=
  SemiNoetherianLocalSeparated.P_176_left_of_isLocalRing_of_filtration R_192.F
    R_192.F_zero R_192.mul_mem_F R_192.eq_zero_of_mem_F

end

section

namespace R_192

/-- The kernel of the level-`n` truncation `ℚ⟪X, Y⟫ → ℚ⟨X, Y⟩ ⧸ Iⁿ`, as a two-sided ideal. -/
noncomputable def truncKer (n : ℕ) : TwoSidedIdeal R_192 := TwoSidedIdeal.ker (evalHom n)

theorem X_ne_zero_p178 : (X : R_192) ≠ 0 := by
  intro h
  have hh : FA.IsHomog (FA.gen (K := ℚ) (0 : Fin 2)) 1 := by
    intro w hw
    simp only [FA.support_gen, Finset.mem_singleton] at hw
    subst hw
    rfl
  have := ordFn_ofFree_isHomog hh (FA.gen_ne_zero (0 : Fin 2))
  have h2 : ordFn (ofFree (FA.gen (0 : Fin 2))) = ⊤ := (ordFn_eq_top_iff _).mpr h
  rw [this] at h2
  exact absurd h2 (by simp)

theorem X_pow_mem_truncKer (n : ℕ) : X ^ n ∈ truncKer n := by
  rw [truncKer, TwoSidedIdeal.mem_ker, evalHom_apply, X, ← map_pow, coeff_ofFree, mkQuot_apply,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (FA.gen_mem_augIdeal 0) n

end R_192

/-- `RING_000192` (the Magnus algebra) is **not subdirectly irreducible** (`PROP_000178`): the
two-sided ideals `K_n = ker (ℚ⟪X, Y⟫ → ℚ⟨X, Y⟩ ⧸ Iⁿ)` are nonzero (they contain `Xⁿ ≠ 0`) and
have zero intersection, since an element of the inverse limit is its sequence of images. -/
@[dart_ring_property]
theorem not_P_178_R_192 : ¬ P_178 R_192 := by
  rintro ⟨I, hI, hmin⟩
  apply hI
  have hle : ∀ n, I ≤ R_192.truncKer n := fun n => hmin _ fun hbot => by
    have := R_192.X_pow_mem_truncKer n
    rw [hbot, TwoSidedIdeal.mem_bot] at this
    exact pow_ne_zero n R_192.X_ne_zero_p178 this
  refine le_bot_iff.mp fun x hx => ?_
  rw [TwoSidedIdeal.mem_bot]
  refine R_192.ext_coeff fun n => ?_
  have := (TwoSidedIdeal.mem_ker _).mp (hle n hx)
  simpa using this

end

end DartLean
