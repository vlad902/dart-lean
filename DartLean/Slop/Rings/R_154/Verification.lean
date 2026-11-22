module

public import DartLean.Slop.Rings.R_153.Def
public import DartLean.Slop.Annihilators.Annihilator
public import DartLean.Slop.Rings.R_154.P_67
public import Mathlib.Algebra.Module.FinitePresentation

@[expose] public section

namespace DartLean

open Complex R_154 GaussApprox SkewPowerSeries

/-! # `RING_000154`: corroboration bundle for the `RING_000154 × PROP_000087` cells

DART records `RING_000154 × PROP_000087` (coherent) as `false` on both sides, citing
G. Puninski, *Projective modules over the endomorphism ring of a biuniform module*,
J. Pure Appl. Algebra **188** (2004) 227–246, Lemma 7.2(5) (`CITE_000559`).
`DartLean/Slop/Rings/R_154/Properties.lean` proves the ring **is** coherent on both sides.
This file collects the independent checks that make the refutation airtight.

Puninski's sentence, verbatim (published version, p. 243):

> (5) It is readily checked that the right annihilator of `r = (2 + i, 0)` is equal to
> `(0, ϖ(1/(2 − i) V₁))` which is not finitely generated as an `S`-module (since
> `(1/(2−i))V₁/V₁` is not finitely generated `V`-module).  Thus `S` is not right coherent.
> Similarly `S` is not left coherent.

The *annihilator computation* is correct; the parenthetical is not.  Theorem-by-bullet map:

| A12 bullet | theorem |
| --- | --- |
| the ring genuinely has non-f.g. ideals, so coherence is a substantive restriction here | `R_154.Mideal_not_fg` |
| `R_154 ⧸ T` is cyclic but **not** finitely presented, so `Module.FinitePresentation` also discriminates over this very ring | `R_154.quotient_Mideal_not_finitePresentation` |
| the *literal right-handed sentence*: `r((2+i,0))` computed on the nose, and it is a **principal** right ideal | `R_154.rightAnnihilator_diagPiBar`, `R_154.rightAnnihilator_diagPiBar_fg` |
| the object Puninski named, `(1/(2−i))V₁/V₁`, is **cyclic** — his parenthetical is what fails | `R_154.mem_rightAnnihilator_diagPiBar` + `R_154.rightAnnihilator_diagPiBar` |
| `End(M) ≅ R_154`, i.e. our model really is his `S` (his Lemma 7.1, not just its conclusion) | `DartLean.R_153.endEquivR_154` |
| left and right Krull dimension `1`, his Lemma 7.2(4) | `DartLean.R_154_krullDim_eq` (and `_mop_eq`), in `Dimension.lean` |
| semilocal with two maximal ideals, his Lemma 7.2(1) | `DartLean.P_24_R_154`, in `P_24.lean` |

The mathematical content of the correction: the non-finitely-generated object in this ring is
`T = (0, N)`, `N = ℚ(i)/V₁ = ⋃ₙ (2−i)^{-n}V₁/V₁` — an increasing union of `n`-step pieces, and
`Mideal_not_fg` is exactly the statement that it is not f.g.  Puninski named the **one-step**
piece `(1/(2−i))V₁/V₁ ≅ V₁/(2−i)V₁ ≅ 𝔽₅` instead, which has five elements and is cyclic. -/

namespace R_154

/-! ### Check 3 — non-vacuity: the ring really does have a non-finitely-generated ideal -/

/-- **`M = T = (0, N)` is not a finitely generated left ideal of `RING_000154`.**

If it were, it would be principal (`isPrincipal_of_fg_le_Mideal`, since the principal left ideals
inside `M` form a chain), say `M = R·(0, v)`.  Pick `n` with `(2−i)ⁿ v ∈ V₁`
(`GaussApprox.exists_pow_mul_mem_V₁`).  Then `(0, (2−i)^{-(n+1)}) ∈ M` would be `(β̄, 0)·(0, v)`
modulo `V₁`, i.e. `β v − (2−i)^{-(n+1)} ∈ V₁` for some `β ∈ V`; multiplying through by `(2−i)^n`
exhibits `1/(2−i)` as an element of `V₁`, which it is not (`invPi_154_notMem_V₁`).

This is the ideal Puninski calls `T`, and the module `N = ℚ(i)/V₁` whose non-finite-generation his
Lemma 7.2(5) *meant*. -/
theorem Mideal_not_fg : ¬ (Mideal : Ideal R_154).FG := by
  intro hfg
  obtain ⟨z, hz⟩ := (isPrincipal_of_fg_le_Mideal hfg le_rfl).principal
  obtain ⟨y, rfl⟩ := mk_surjective z
  have hyM : mk y ∈ Mideal := by
    rw [hz]; exact Ideal.mem_span_singleton_self _
  have hαy : alpha y = 0 := mem_Mideal_mk.mp hyM
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_V₁ (vee_mem y)
  have hπ0 : piC ≠ 0 := piGauss_ne_zero_C
  have hπV₁ : piC ∈ V₁ := (gaussInt_mem_Vcap piGauss).1
  have hπGR : piC ∈ GaussRat := Vcap_le_GaussRat (gaussInt_mem_Vcap piGauss)
  have hpowGR : piC ^ (n + 1) ∈ GaussRat := Subring.pow_mem _ hπGR _
  have hpow0 : piC ^ (n + 1) ≠ 0 := pow_ne_zero _ hπ0
  have hinvGR : (piC ^ (n + 1))⁻¹ ∈ GaussRat := inv_mem_GaussRat hpowGR hpow0
  set w : R_154Sub := ⟨elem 0 (piC ^ (n + 1))⁻¹, elem_mem (Subring.zero_mem _) hinvGR⟩ with hwdef
  have hwM : mk w ∈ Mideal := mem_Mideal_mk.mpr (elem_apply_11 _ _)
  rw [hz] at hwM
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hwM
  obtain ⟨x, rfl⟩ := mk_surjective r
  rw [← map_mul] at hr
  obtain ⟨-, hv⟩ := mk_eq_mk_iff.mp hr
  set β : ℂ := (starRingEnd ℂ) (alpha x) with hβdef
  have hβ : β ∈ Vcap := conj_mem_Vcap (alpha_mem x)
  have hu : β * vee y - (piC ^ (n + 1))⁻¹ ∈ V₁ := by
    have hvxy : vee (x * y) = β * vee y := by
      rw [vee_mul, hαy, mul_zero, add_zero]
    have hvw : vee w = (piC ^ (n + 1))⁻¹ := elem_apply_01 _ _
    rwa [hvxy, hvw] at hv
  have key : invPi_154
      = β * (piC ^ n * vee y) - piC ^ n * (β * vee y - (piC ^ (n + 1))⁻¹) := by
    rw [invPi_154]
    field_simp
    ring
  refine invPi_154_notMem_V₁ ?_
  rw [key]
  exact Subring.sub_mem _ (Subring.mul_mem _ (Vcap_le_V₁ hβ) hn)
    (Subring.mul_mem _ (Subring.pow_mem _ hπV₁ _) hu)

/-- **`R_154 ⧸ T` is a cyclic left module that is not finitely presented.**

So `Module.FinitePresentation` genuinely discriminates over `RING_000154` itself, not merely
across the rings of DART's table: the coherence of this ring (`P_87_left_R_154`) is a real theorem
about finitely generated ideals, not a degenerate one. -/
theorem quotient_Mideal_not_finitePresentation :
    ¬ Module.FinitePresentation R_154 (R_154 ⧸ (Mideal : Ideal R_154)) := by
  intro h
  refine Mideal_not_fg ?_
  have := Module.FinitePresentation.fg_ker (Mideal : Ideal R_154).mkQ
    (Mideal : Ideal R_154).mkQ_surjective
  rwa [Submodule.ker_mkQ] at this

/-! ### Check 4 — Puninski's literal right-handed sentence -/

/-- Puninski's `r = (2 + i, 0)`. -/
def diagPiBar : R_154 := diag ⟨((piGaussBar : GaussianInt) : ℂ), gaussInt_mem_Vcap piGaussBar⟩

theorem alpha_diagPiBarSub :
    alpha (⟨elem ((piGaussBar : GaussianInt) : ℂ) 0,
      elem_mem (gaussInt_mem_Vcap piGaussBar) (Subring.zero_mem _)⟩ : R_154Sub)
      = ((piGaussBar : GaussianInt) : ℂ) := elem_apply_11 _ _

theorem diagPiBar_eq_mk : diagPiBar
    = mk ⟨elem ((piGaussBar : GaussianInt) : ℂ) 0,
        elem_mem (gaussInt_mem_Vcap piGaussBar) (Subring.zero_mem _)⟩ := rfl

theorem piGaussBar_ne_zero_C : ((piGaussBar : GaussianInt) : ℂ) ≠ 0 := by
  intro h
  exact absurd (GaussianInt.toComplex_eq_zero.mp h) (by decide)

theorem conj_piGaussBar_C :
    (starRingEnd ℂ) ((piGaussBar : GaussianInt) : ℂ) = piC := by
  rw [← GaussianInt.toComplex_star, star_piGaussBar]

/-- **The literal statement of Lemma 7.2(5), machine-checked**: the *right* annihilator of
`r = (2 + i, 0)` is the *principal* right ideal generated by `(0, 1/(2 − i))`.

This is Puninski's own sentence with no involution step in between: he computes this annihilator
as `(0, ϖ((1/(2−i))V₁))`, which — by his own displayed formula "if `α = 0` then `rS = (0, vV)`" —
is exactly `(0, 1/(2−i))·S`.  It is therefore finitely generated (indeed cyclic), and the
parenthetical justification in Lemma 7.2(5) is what fails. -/
theorem rightAnnihilator_diagPiBar :
    rightAnnihilator ({diagPiBar} : Set R_154)
      = Submodule.span R_154ᵐᵒᵖ ({u_154} : Set R_154) := by
  set d : R_154Sub := ⟨elem ((piGaussBar : GaussianInt) : ℂ) 0,
    elem_mem (gaussInt_mem_Vcap piGaussBar) (Subring.zero_mem _)⟩ with hd
  have hαd : alpha d = ((piGaussBar : GaussianInt) : ℂ) := elem_apply_11 _ _
  have hvd : vee d = 0 := elem_apply_01 _ _
  have hαu : alpha u_154Sub = 0 := elem_apply_11 _ _
  have hvu : vee u_154Sub = invPi_154 := elem_apply_01 _ _
  refine le_antisymm (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := mk_surjective y
    rw [mem_rightAnnihilator_singleton, diagPiBar_eq_mk, ← map_mul, mk_eq_zero_iff, alpha_mul,
      vee_mul, hαd, hvd, zero_mul, add_zero] at hy
    obtain ⟨h1, h2⟩ := hy
    have hαx : alpha x = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h piGaussBar_ne_zero_C
      · exact h
    rw [conj_piGaussBar_C] at h2
    -- `h2 : (2−i) * vee x ∈ V₁`; approximate it by a Gaussian integer mod `(2−i)V₁`
    obtain ⟨c, t, ht, hct⟩ := exists_gaussInt_approx h2 1
    set g : R_154Sub := ⟨elem ((c : GaussianInt) : ℂ) 0,
      elem_mem (gaussInt_mem_Vcap c) (Subring.zero_mem _)⟩ with hg
    have hαg : alpha g = ((c : GaussianInt) : ℂ) := elem_apply_11 _ _
    have hvg : vee g = 0 := elem_apply_01 _ _
    refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op (mk g), ?_⟩
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, u_154, ← map_mul]
    refine mk_eq_mk_iff.mpr ⟨by rw [alpha_mul, hαu, zero_mul, hαx], ?_⟩
    have hvprod : vee (u_154Sub * g) = invPi_154 * ((c : GaussianInt) : ℂ) := by
      rw [vee_mul, hαu, map_zero, zero_mul, zero_add, hvu, hαg]
    rw [hvprod]
    -- `hct : (2−i) * vee x - c = (2−i)^1 * t`, so `(1/(2−i))·c - vee x = -t ∈ V₁`
    have hπ0 : piC ≠ 0 := piGauss_ne_zero_C
    have hrw : invPi_154 * ((c : GaussianInt) : ℂ) - vee x = -t := by
      rw [invPi_154]
      field_simp
      linear_combination -hct
    rw [hrw]
    exact Subring.neg_mem _ ht
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_rightAnnihilator_singleton, diagPiBar_eq_mk, u_154, ← map_mul, mk_eq_zero_iff]
    refine ⟨by rw [alpha_mul, hαu, mul_zero], ?_⟩
    rw [vee_mul, hαd, hvd, hvu, hαu, mul_zero, add_zero, conj_piGaussBar_C, invPi_154,
      mul_inv_cancel₀ piGauss_ne_zero_C]
    exact Subring.one_mem _

/-- **Puninski's own description of the annihilator, spelled out.**  He writes it as
`(0, ϖ((1/(2−i))V₁))`; membership of `(α, v)` in it is `α = 0` together with
`(2−i)·v ∈ V₁`, i.e. `v ∈ (1/(2−i))V₁`.  Combined with `rightAnnihilator_diagPiBar`, this says
that the module he named — `(1/(2−i))V₁/V₁ ≅ V₁/(2−i)V₁ ≅ 𝔽₅` — **is cyclic**, generated by
`(0, 1/(2−i)) = u_154`.  That is precisely the parenthetical of Lemma 7.2(5) failing.  The
genuinely non-finitely-generated object of this ring is the *whole* of `N = ℚ(i)/V₁`, i.e.
`Mideal` — see `Mideal_not_fg`. -/
theorem mem_rightAnnihilator_diagPiBar {x : R_154Sub} :
    mk x ∈ rightAnnihilator ({diagPiBar} : Set R_154) ↔ alpha x = 0 ∧ piC * vee x ∈ V₁ := by
  have hαd : alpha (⟨elem ((piGaussBar : GaussianInt) : ℂ) 0,
      elem_mem (gaussInt_mem_Vcap piGaussBar) (Subring.zero_mem _)⟩ : R_154Sub)
      = ((piGaussBar : GaussianInt) : ℂ) := elem_apply_11 _ _
  have hvd : vee (⟨elem ((piGaussBar : GaussianInt) : ℂ) 0,
      elem_mem (gaussInt_mem_Vcap piGaussBar) (Subring.zero_mem _)⟩ : R_154Sub) = 0 :=
    elem_apply_01 _ _
  rw [mem_rightAnnihilator_singleton, diagPiBar_eq_mk, ← map_mul, mk_eq_zero_iff, alpha_mul,
    vee_mul, hαd, hvd, zero_mul, add_zero, conj_piGaussBar_C]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h piGaussBar_ne_zero_C
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, mul_zero], h2⟩

/-- **The right annihilator of `(2 + i, 0)` is finitely generated** — the direct contradiction of
Lemma 7.2(5)'s right-handed half. -/
theorem rightAnnihilator_diagPiBar_fg :
    (rightAnnihilator ({diagPiBar} : Set R_154)).FG :=
  ⟨{u_154}, by rw [rightAnnihilator_diagPiBar]; simp⟩

/-- Restated as "principal", the form Puninski's own calculation of principal right ideals gives. -/
theorem rightAnnihilator_diagPiBar_isPrincipal :
    Submodule.IsPrincipal (rightAnnihilator ({diagPiBar} : Set R_154)) :=
  ⟨⟨u_154, rightAnnihilator_diagPiBar⟩⟩

end R_154


/-! ### ★ Check 1 — `End(M) ≅ R_154`: the assumption underneath everything else

Everything above (and every earlier audit) verifies the *multiplication table* of `R_154` against
Puninski's Lemma 7.1 — not that the table is `End(M)`.  This section closes that gap by
constructing `M` from `RING_000153` and proving `End(M) ≃+* R_154` outright.

**Handedness.**  Puninski says explicitly (p. 242) "`M` is a uniserial **right** `R`-module" and
"we write morphisms on the left" (p. 233).  So `M` is a `Rᵐᵒᵖ`-module in Mathlib's language, its
endomorphism ring is `Module.End Rᵐᵒᵖ M`, whose product is *composition*; and since
`φ_r ∘ φ_s = φ_{rs}`, the isomorphism to `R_154` carries **no** `ᵐᵒᵖ` twist.  (Had `M` been taken
as a left module — i.e. `R ⧸ Rx` — the answer would have been `R_154ᵐᵒᵖ`, and indeed `Rx ≠ xR`
here.  The convention that makes Puninski's Lemma 7.1 come out on the nose is the one he states.)

The proof follows his: `r x ∈ xR` forces `ᾱ₀ ∈ V₁`, hence `α₀ ∈ V = V₁ ∩ V₂`
(`R_153.mem_Idlz_iff_mul_X`); `xR` is the set of series with `α₀ = 0`, `α₁ ∈ V₁`
(`R_153.mem_xIdeal_iff`); and `r ↦ (α₀, ϖ(α₁))` identifies `R'/xR` with `R_154`
(`R_153.Theta`). -/

noncomputable section

namespace R_153

abbrev Rp := ↥R_153Sub

/-- `n`-th coefficient of an element of `R`, as a complex number. -/
def cf (f : Rp) (n : ℕ) : ℂ := (((f : R_153Series).coeff n : GaussRat) : ℂ)

theorem cf_mem_GaussRat (f : Rp) (n : ℕ) : cf f n ∈ GaussRat := ((f : R_153Series).coeff n).property
theorem cf_zero_mem_V₁ (f : Rp) : cf f 0 ∈ V₁ := f.property

@[simp] theorem cf_mul_zero (f g : Rp) : cf (f * g) 0 = cf f 0 * cf g 0 := by
  simp [cf]
theorem cf_mul_one (f g : Rp) :
    cf (f * g) 1 = (starRingEnd ℂ) (cf f 0) * cf g 1 + cf f 1 * cf g 0 := by
  simp [cf, SkewPowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
@[simp] theorem cf_add (f g : Rp) (n : ℕ) : cf (f + g) n = cf f n + cf g n := by simp [cf]
@[simp] theorem cf_sub (f g : Rp) (n : ℕ) : cf (f - g) n = cf f n - cf g n := by simp [cf]
@[simp] theorem cf_one_zero : cf (1 : Rp) 0 = 1 := by simp [cf]
@[simp] theorem cf_one_one : cf (1 : Rp) 1 = 0 := by simp [cf]
@[simp] theorem cf_zero (n : ℕ) : cf (0 : Rp) n = 0 := by simp [cf]
@[simp] theorem cf_X_zero : cf (R_153X : Rp) 0 = 0 := by simp [cf]
@[simp] theorem cf_X_one : cf (R_153X : Rp) 1 = 1 := by simp [cf]

theorem cf_injective_two {f g : Rp} (h0 : cf f 0 = cf g 0) : ((f : R_153Series).coeff 0) = ((g : R_153Series).coeff 0) :=
  Subtype.ext h0


/-- The right ideal `xR` of `R = R_153`. -/
def xIdeal : Submodule Rpᵐᵒᵖ Rp := Submodule.span Rpᵐᵒᵖ {(R_153X : Rp)}

theorem mem_xIdeal_iff {f : Rp} : f ∈ xIdeal ↔ cf f 0 = 0 ∧ cf f 1 ∈ V₁ := by
  constructor
  · intro hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hf
    rw [MulOpposite.smul_eq_mul_unop] at ha
    subst ha
    refine ⟨by simp, ?_⟩
    have : cf ((R_153X : Rp) * a.unop) 1 = cf a.unop 0 := by
      rw [cf_mul_one]; simp
    rw [this]
    exact cf_zero_mem_V₁ _
  · rintro ⟨h0, h1⟩
    refine Submodule.mem_span_singleton.mpr ⟨MulOpposite.op ⟨SkewPowerSeries.ofCoeff
      (fun n => (f : R_153Series).coeff (n + 1)), ?_⟩, ?_⟩
    · change (((SkewPowerSeries.ofCoeff (fun n => (f : R_153Series).coeff (n + 1)) :
        R_153Series).coeff 0 : GaussRat) : ℂ) ∈ V₁
      exact h1
    · rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      refine Subtype.ext ?_
      change (SkewPowerSeries.X : R_153Series) * _ = (f : R_153Series)
      refine SkewPowerSeries.ext fun n => ?_
      cases n with
      | zero =>
        rw [SkewPowerSeries.coeff_zero_mul]
        have hX0 : (SkewPowerSeries.X : R_153Series).coeff 0 = 0 := by simp
        rw [hX0, zero_mul]
        exact (Subtype.ext h0.symm : (0 : GaussRat) = (f : R_153Series).coeff 0)
      | succ n => exact SkewPowerSeries.coeff_succ_X_mul _ n


/-- `xR` is a right ideal, and it absorbs multiplication by the idealizer on the left. -/
theorem xIdeal_mul_mem {a : Rp} (ha : a ∈ xIdeal) (b : Rp) : a * b ∈ xIdeal := by
  rw [mem_xIdeal_iff] at ha ⊢
  refine ⟨by simp [ha.1], ?_⟩
  rw [cf_mul_one, ha.1, map_zero, zero_mul, zero_add]
  exact Subring.mul_mem _ ha.2 (cf_zero_mem_V₁ b)

/-- **The idealizer** `R' = {r ∈ R : r x ∈ xR}`, presented by Puninski's own conclusion
`α₀ ∈ V`. -/
def Idlz : Subring Rp where
  carrier := {f | cf f 0 ∈ Vcap}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, cf_add] at *
    exact Subring.add_mem _ ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    have : cf (-a) 0 = -cf a 0 := by simp [cf]
    rw [this]; exact Subring.neg_mem _ ha
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, cf_mul_zero] at *
    exact Subring.mul_mem _ ha hb

theorem mem_Idlz {f : Rp} : f ∈ Idlz ↔ cf f 0 ∈ Vcap := Iff.rfl

/-- **Puninski's Lemma 7.1, first half**: `{r ∈ R : rx ∈ xR}` is exactly the set of series whose
constant term lies in `V = V₁ ∩ V₂`. -/
theorem mem_Idlz_iff_mul_X {f : Rp} : f ∈ Idlz ↔ f * R_153X ∈ xIdeal := by
  rw [mem_Idlz, mem_xIdeal_iff]
  have h0 : cf (f * R_153X) 0 = 0 := by simp
  have h1 : cf (f * R_153X) 1 = (starRingEnd ℂ) (cf f 0) := by
    rw [cf_mul_one]; simp
  rw [h0, h1]
  constructor
  · intro h; exact ⟨rfl, conj_mem_V₁ h.2⟩
  · rintro ⟨-, h⟩
    exact ⟨cf_zero_mem_V₁ f, by simpa using conj_mem_V₂ h⟩

theorem Idlz_mul_xIdeal {r : Rp} (hr : r ∈ Idlz) {a : Rp} (ha : a ∈ xIdeal) : r * a ∈ xIdeal := by
  rw [mem_xIdeal_iff] at ha ⊢
  refine ⟨by simp [ha.1], ?_⟩
  rw [cf_mul_one, ha.1, mul_zero, add_zero]
  exact Subring.mul_mem _ (Vcap_le_V₁ (conj_mem_Vcap hr)) ha.2

/-- `M = R/xR`, Puninski's biuniform (indeed uniserial) **right** `R`-module. -/
abbrev M153 : Type := Rp ⧸ xIdeal

/-- Left multiplication by `r`, as a right-`R`-linear endomorphism of `R`. -/
def lmul (r : Rp) : Rp →ₗ[Rpᵐᵒᵖ] Rp where
  toFun s := r * s
  map_add' s t := by simp [mul_add]
  map_smul' c s := by
    change r * (s * c.unop) = (r * s) * c.unop
    rw [mul_assoc]


/-- **Left multiplication as an endomorphism of `M = R/xR`.**  Puninski writes endomorphisms on
the left and `M` is a *right* `R`-module, so `Module.End Rᵐᵒᵖ M` (whose product is composition)
matches his `S` with **no** opposite-ring twist: `φ_r ∘ φ_s = φ_{rs}`. -/
def phiAux (r : Idlz) : Module.End Rpᵐᵒᵖ M153 :=
  Submodule.mapQ xIdeal xIdeal (lmul r.val) (by intro a ha; exact Idlz_mul_xIdeal r.property ha)

theorem phiAux_mk (r : Idlz) (t : Rp) :
    phiAux r (Submodule.Quotient.mk t) = Submodule.Quotient.mk (r.val * t) :=
  Submodule.mapQ_apply _ _ _ t

theorem phiAux_ext {F G : Module.End Rpᵐᵒᵖ M153}
    (h : ∀ t : Rp, F (Submodule.Quotient.mk t) = G (Submodule.Quotient.mk t)) : F = G := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective xIdeal m
  exact h t

def phi : Idlz →+* Module.End Rpᵐᵒᵖ M153 where
  toFun := phiAux
  map_one' := phiAux_ext fun t => by rw [phiAux_mk]; simp
  map_mul' r s := phiAux_ext fun t => by
    rw [mul_apply_eq_comp, phiAux_mk, phiAux_mk, phiAux_mk]
    change (Submodule.Quotient.mk ((r.val * s.val) * t) : M153) = Submodule.Quotient.mk (r.val * (s.val * t))
    rw [mul_assoc]
  map_zero' := phiAux_ext fun t => by rw [phiAux_mk]; simp
  map_add' r s := phiAux_ext fun t => by
    rw [LinearMap.add_apply, phiAux_mk, phiAux_mk, phiAux_mk]
    change (Submodule.Quotient.mk ((r.val + s.val) * t) : M153) = _
    rw [add_mul]; rfl

theorem phi_apply_mk (r : Idlz) (t : Rp) :
    phi r (Submodule.Quotient.mk t) = Submodule.Quotient.mk (r.val * t) := phiAux_mk r t

/-- `φ_r = φ_s` exactly when `r − s ∈ xR`; in coefficients, when the constant terms agree and the
`x`-coefficients agree modulo `V₁`. -/
theorem phi_eq_iff (r s : Idlz) :
    phi r = phi s ↔ (cf r.val 0 = cf s.val 0 ∧ cf r.val 1 - cf s.val 1 ∈ V₁) := by
  constructor
  · intro h
    have h1 := congrArg (fun F : Module.End Rpᵐᵒᵖ M153 => F (Submodule.Quotient.mk 1)) h
    simp only [phi_apply_mk, mul_one] at h1
    have : (r.val - s.val) ∈ xIdeal := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, h1, sub_self]
    rw [mem_xIdeal_iff, cf_sub, cf_sub, sub_eq_zero] at this
    exact this
  · rintro ⟨h0, h1⟩
    have hmem : (r.val - s.val) ∈ xIdeal := by
      rw [mem_xIdeal_iff, cf_sub, cf_sub, sub_eq_zero]
      exact ⟨h0, h1⟩
    refine phiAux_ext fun t => ?_
    rw [phi_apply_mk, phi_apply_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero, ← sub_mul]
    exact xIdeal_mul_mem hmem t


/-- The two-term series `α₀ + xα₁` attached to a matrix `[[ᾱ, v], [0, α]]` of `R'`. -/
def twoTermSeries (y : R_154Sub) : R_153Series :=
  SkewPowerSeries.ofCoeff (fun n =>
    if n = 0 then (⟨alpha y, Vcap_le_GaussRat (alpha_mem y)⟩ : GaussRat)
    else if n = 1 then (⟨vee y, vee_mem y⟩ : GaussRat) else 0)

theorem twoTermSeries_mem (y : R_154Sub) : twoTermSeries y ∈ R_153Sub :=
  Vcap_le_V₁ (alpha_mem y)

/-- `α₀ + xα₁`, as an element of the idealizer `R'`. -/
def twoTerm (y : R_154Sub) : Idlz :=
  ⟨⟨twoTermSeries y, twoTermSeries_mem y⟩, alpha_mem y⟩

@[simp] theorem cf_twoTerm_zero (y : R_154Sub) : cf (twoTerm y).val 0 = alpha y := rfl
@[simp] theorem cf_twoTerm_one (y : R_154Sub) : cf (twoTerm y).val 1 = vee y := rfl

/-- `y ↦ (left multiplication by `α₀ + xα₁` on `M`)`, as a ring homomorphism `R' →+* End(M)`.
Multiplicativity is *not* true at the level of series — `(α₀+xα₁)(β₀+xβ₁)` has a nonzero `x²`
coefficient — but it is true after passing to `End(M)`, because `x²R ⊆ xR`. -/
def Xi : R_154Sub →+* Module.End Rpᵐᵒᵖ M153 where
  toFun y := phi (twoTerm y)
  map_one' := by
    rw [← map_one phi]
    refine (phi_eq_iff _ _).mpr ⟨by simp, by simp⟩
  map_mul' y z := by
    rw [← map_mul phi]
    have hcoe : ((twoTerm y * twoTerm z : Idlz) : Rp) = (twoTerm y : Rp) * (twoTerm z : Rp) := rfl
    refine (phi_eq_iff _ _).mpr ⟨by rw [cf_twoTerm_zero, hcoe, cf_mul_zero, cf_twoTerm_zero,
      cf_twoTerm_zero, alpha_mul], ?_⟩
    rw [cf_twoTerm_one, hcoe, cf_mul_one, cf_twoTerm_zero, cf_twoTerm_one, cf_twoTerm_zero,
      cf_twoTerm_one, vee_mul, sub_self]
    exact Subring.zero_mem _
  map_zero' := by
    rw [← map_zero phi]
    refine (phi_eq_iff _ _).mpr ⟨by simp, by simp⟩
  map_add' y z := by
    rw [← phi.map_add]
    have hcoe : ((twoTerm y + twoTerm z : Idlz) : Rp) = (twoTerm y : Rp) + (twoTerm z : Rp) := rfl
    refine (phi_eq_iff _ _).mpr ⟨by rw [cf_twoTerm_zero, hcoe, cf_add, cf_twoTerm_zero,
      cf_twoTerm_zero, alpha_add], ?_⟩
    rw [cf_twoTerm_one, hcoe, cf_add, cf_twoTerm_one, cf_twoTerm_one, vee_add, sub_self]
    exact Subring.zero_mem _

theorem Xi_le_ker : R_154Ideal.ringCon ≤ RingCon.ker Xi := by
  intro x y hxy
  change Xi x = Xi y
  rw [TwoSidedIdeal.rel_iff, mem_ideal_iff] at hxy
  refine (phi_eq_iff _ _).mpr ⟨?_, ?_⟩
  · rw [cf_twoTerm_zero, cf_twoTerm_zero, ← sub_eq_zero, ← alpha_sub]
    exact hxy.1
  · rw [cf_twoTerm_one, cf_twoTerm_one, ← vee_sub]
    exact hxy.2


/-- **Puninski's Lemma 7.1**: `End(M) ≅ R_154`, via the idealizer. -/
def Theta : R_154 →+* Module.End Rpᵐᵒᵖ M153 := R_154Ideal.ringCon.lift Xi Xi_le_ker

theorem Theta_mk (y : R_154Sub) : Theta (R_154.mk y) = phi (twoTerm y) :=
  RingCon.lift_mk' Xi_le_ker y

theorem Theta_injective : Function.Injective Theta := by
  intro a b hab
  obtain ⟨x, rfl⟩ := R_154.mk_surjective a
  obtain ⟨y, rfl⟩ := R_154.mk_surjective b
  rw [Theta_mk, Theta_mk] at hab
  obtain ⟨h0, h1⟩ := (phi_eq_iff _ _).mp hab
  rw [cf_twoTerm_zero, cf_twoTerm_zero] at h0
  rw [cf_twoTerm_one, cf_twoTerm_one] at h1
  exact R_154.mk_eq_mk_iff.mpr ⟨h0, h1⟩

theorem X_mem_xIdeal : (R_153X : Rp) ∈ xIdeal := Submodule.mem_span_singleton_self _

theorem Theta_surjective : Function.Surjective Theta := by
  intro F
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective xIdeal (F (Submodule.Quotient.mk 1))
  have key : ∀ t : Rp, F (Submodule.Quotient.mk t) = Submodule.Quotient.mk (r * t) := by
    intro t
    have hsm : (Submodule.Quotient.mk t : M153)
        = (MulOpposite.op t) • (Submodule.Quotient.mk (1 : Rp) : M153) := by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
    rw [hsm, map_smul, ← hr, ← Submodule.Quotient.mk_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
  have hrI : r ∈ Idlz := by
    have hX0 : (Submodule.Quotient.mk (R_153X : Rp) : M153) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]; exact X_mem_xIdeal
    rw [mem_Idlz_iff_mul_X, ← Submodule.Quotient.mk_eq_zero, ← key, hX0, map_zero]
  have hcfr : cf r 1 ∈ GaussRat := cf_mem_GaussRat r 1
  set y : R_154Sub := ⟨R_154.elem (cf r 0) (cf r 1), R_154.elem_mem hrI hcfr⟩ with hy
  refine ⟨R_154.mk y, ?_⟩
  rw [Theta_mk]
  have hphi : phi (twoTerm y) = phi ⟨r, hrI⟩ := by
    refine (phi_eq_iff _ _).mpr ⟨?_, ?_⟩
    · rw [cf_twoTerm_zero]; exact R_154.elem_apply_11 _ _
    · have hvy : vee y = cf r 1 := R_154.elem_apply_01 _ _
      rw [cf_twoTerm_one, hvy, sub_self]; exact Subring.zero_mem _
  rw [hphi]
  exact (phiAux_ext fun t => by rw [phi_apply_mk]; simpa using key t).symm

/-- **`End(M) ≃+* R_154`** — Puninski's Lemma 7.1, with `M = R₁₅₃/xR₁₅₃` a *right* module. -/
noncomputable def endEquivR_154 : Module.End Rpᵐᵒᵖ M153 ≃+* R_154 :=
  (RingEquiv.ofBijective Theta ⟨Theta_injective, Theta_surjective⟩).symm

end R_153

end

end DartLean
