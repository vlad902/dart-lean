module

public import DartLean.Slop.Rings.R_193.DimensionAux
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

open Polynomial

namespace DartLean

namespace R_193

/-! # `Int(ℤ)` as continuous functions on `ℤ_p`, and its maximal ideals above `p`

Two ingredients of Cahen–Chabert, *Integer-Valued Polynomials* (AMS Surveys and Monographs 48,
1997), for `R_193 = Int(ℤ)`:

* **the `p`-adic extension** — every integer-valued polynomial extends (uniquely) to a continuous
  map `ℤ_[p] → ℤ_[p]` (`evalPadic`, `padicExt`, `padicExtHom`).  The extension exists because `ℤ`
  is dense in `ℤ_[p]` and `ℤ_[p]` is closed in `ℚ_[p]`;
* **Proposition V.2.3** — the maximal ideals of `Int(ℤ)` containing a prime `p` are exactly the
  ideals `𝔐_{p,α} = {f : f(α) ∈ pℤ_p}` for `α ∈ ℤ_p` (`maxIdealAt`,
  `maxIdealAt_isMaximal`, `exists_eq_maxIdealAt`).

The proof of the classification given here is direct and avoids building the ring isomorphism
`Int(ℤ)/p·Int(ℤ) ≅ C(ℤ_p, 𝔽_p)`: if a maximal ideal `𝔐 ∋ p` were distinct from every
`𝔐_{p,α}`, then for each `α` maximality gives `f_α ∈ 𝔐` with `f_α(α)` a `p`-adic unit; the sets
where `f_α` is a unit form an open cover of the compact space `ℤ_p`, and the "Fermat idempotent"
`g = 1 - ∏_i (1 - f_i^{p-1})` built from a finite subcover lies in `𝔐` and satisfies
`g(z) ≡ 1 (mod p)` for every `z : ℤ`, whence `g - 1 ∈ p·Int(ℤ) ⊆ 𝔐`
(`R_193.dvd_of_forall_dvd_evalInt`) and `1 ∈ 𝔐`.
-/

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The `p`-adic extension of an integer-valued polynomial -/

/-- The value at `x : ℤ_[p]` of `f ∈ Int(ℤ)`, read in `ℚ_[p]`: push the coefficients of `f`
along `ℚ → ℚ_[p]` and evaluate. -/
noncomputable def evalQp (f : R_193) (x : ℤ_[p]) : ℚ_[p] :=
  ((f : ℚ[X]).map (Rat.castHom ℚ_[p])).eval (x : ℚ_[p])

theorem continuous_evalQp (f : R_193) : Continuous (evalQp (p := p) f) :=
  (Polynomial.continuous _).comp continuous_subtypeVal

/-- On integer points, the `p`-adic evaluation is the honest integer value `f(z)`. -/
theorem evalQp_intCast (f : R_193) (z : ℤ) :
    evalQp (p := p) f (z : ℤ_[p]) = ((evalInt z f : ℤ) : ℚ_[p]) := by
  have hz : ((z : ℤ_[p]) : ℚ_[p]) = (Rat.castHom ℚ_[p]) ((z : ℚ)) := by
    rw [PadicInt.coe_intCast]; simp
  rw [evalQp, hz, eval_map, Polynomial.eval₂_at_apply, Rat.coe_castHom, ← evalInt_apply z f]
  push_cast
  ring

/-- **`Int(ℤ)` takes `p`-adically integral values on all of `ℤ_[p]`.**  `ℤ` is dense in `ℤ_[p]`
and `{‖·‖ ≤ 1}` is closed, so the bound `‖f(z)‖ ≤ 1` valid at integers propagates. -/
theorem norm_evalQp_le_one (f : R_193) (x : ℤ_[p]) : ‖evalQp (p := p) f x‖ ≤ 1 := by
  have hclosed : IsClosed {y : ℤ_[p] | ‖evalQp (p := p) f y‖ ≤ 1} :=
    isClosed_le ((continuous_evalQp f).norm) continuous_const
  have hsub : Set.range (Int.cast : ℤ → ℤ_[p]) ⊆ {y : ℤ_[p] | ‖evalQp (p := p) f y‖ ≤ 1} := by
    rintro _ ⟨z, rfl⟩
    simpa [evalQp_intCast f z] using (Padic.norm_int_le_one (p := p) (evalInt z f))
  have h := hclosed.closure_subset_iff.mpr hsub
  rw [PadicInt.denseRange_intCast.closure_range] at h
  exact h (Set.mem_univ x)

/-- **Evaluation of an integer-valued polynomial at a `p`-adic integer**, as a ring homomorphism
`Int(ℤ) →+* ℤ_[p]`. -/
noncomputable def evalPadic (α : ℤ_[p]) : R_193 →+* ℤ_[p] where
  toFun f := ⟨evalQp f α, norm_evalQp_le_one f α⟩
  map_one' := by
    apply PadicInt.ext
    change evalQp 1 α = (1 : ℚ_[p])
    simp [evalQp]
  map_mul' f g := by
    apply PadicInt.ext
    change evalQp (f * g) α = evalQp f α * evalQp g α
    simp [evalQp]
  map_zero' := by
    apply PadicInt.ext
    change evalQp 0 α = (0 : ℚ_[p])
    simp [evalQp]
  map_add' f g := by
    apply PadicInt.ext
    change evalQp (f + g) α = evalQp f α + evalQp g α
    simp [evalQp]

@[simp] theorem coe_evalPadic (α : ℤ_[p]) (f : R_193) :
    ((evalPadic α f : ℤ_[p]) : ℚ_[p]) = evalQp f α := rfl

theorem continuous_evalPadic (f : R_193) : Continuous fun x : ℤ_[p] => evalPadic x f :=
  (continuous_evalQp f).subtype_mk _

/-- At an integer point the extension is the integer value of `f`. -/
theorem evalPadic_intCast (z : ℤ) (f : R_193) :
    evalPadic ((z : ℤ_[p])) f = ((evalInt z f : ℤ) : ℤ_[p]) :=
  PadicInt.ext (by simp [evalQp_intCast])

/-- **The `p`-adic extension of `f ∈ Int(ℤ)`**: the (unique, by `padicExt_unique`) continuous map
`ℤ_[p] → ℤ_[p]` agreeing with `z ↦ f(z)` on `ℤ`. -/
noncomputable def padicExt (f : R_193) : C(ℤ_[p], ℤ_[p]) :=
  ⟨fun x => evalPadic x f, continuous_evalPadic f⟩

@[simp] theorem padicExt_apply (f : R_193) (x : ℤ_[p]) : padicExt f x = evalPadic x f := rfl

/-- The extension is unique: `ℤ` is dense in `ℤ_[p]`, so a continuous map `ℤ_[p] → ℤ_[p]`
agreeing with `f` at the integers is `padicExt f`. -/
theorem padicExt_unique (f : R_193) (g : C(ℤ_[p], ℤ_[p]))
    (hg : ∀ z : ℤ, g (z : ℤ_[p]) = ((evalInt z f : ℤ) : ℤ_[p])) : g = padicExt f := by
  refine ContinuousMap.coe_injective (PadicInt.denseRange_intCast.equalizer
    (map_continuous _) (map_continuous _) (funext fun z => ?_))
  simp [hg z, evalPadic_intCast]

/-- The extension map `Int(ℤ) →+* C(ℤ_[p], ℤ_[p])`. -/
noncomputable def padicExtHom : R_193 →+* C(ℤ_[p], ℤ_[p]) where
  toFun := padicExt
  map_one' := by ext x; simp
  map_mul' f g := by ext x; simp
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp

@[simp] theorem padicExtHom_apply (f : R_193) : (padicExtHom (p := p)) f = padicExt f := rfl

/-! ### Reduction mod `p` and the maximal ideals `𝔐_{p,α}` -/

/-- `f ↦ f(α) mod p`, a ring homomorphism `Int(ℤ) →+* 𝔽_p`. -/
noncomputable def evalZMod (α : ℤ_[p]) : R_193 →+* ZMod p :=
  (PadicInt.toZMod).comp (evalPadic α)

theorem evalZMod_apply (α : ℤ_[p]) (f : R_193) :
    evalZMod α f = PadicInt.toZMod (evalPadic α f) := rfl

theorem evalZMod_intCast (z : ℤ) (f : R_193) :
    evalZMod ((z : ℤ_[p])) f = ((evalInt z f : ℤ) : ZMod p) := by
  rw [evalZMod_apply, evalPadic_intCast, map_intCast]

theorem evalZMod_surjective (α : ℤ_[p]) : Function.Surjective (evalZMod (p := p) α) :=
  ZMod.ringHom_surjective _

/-- **Cahen–Chabert Prop. V.2.3**, the ideals: `𝔐_{p,α} = {f ∈ Int(ℤ) : f(α) ∈ pℤ_p}`. -/
noncomputable def maxIdealAt (α : ℤ_[p]) : Ideal R_193 := RingHom.ker (evalZMod α)

theorem mem_maxIdealAt_iff {α : ℤ_[p]} {f : R_193} :
    f ∈ maxIdealAt α ↔ (p : ℤ_[p]) ∣ evalPadic α f := by
  rw [maxIdealAt, RingHom.mem_ker, evalZMod_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem notMem_maxIdealAt_iff_isUnit {α : ℤ_[p]} {f : R_193} :
    f ∉ maxIdealAt α ↔ IsUnit (evalPadic α f) := by
  rw [mem_maxIdealAt_iff, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.isUnit_iff]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt h),
    fun h hlt => absurd h (ne_of_lt hlt)⟩

/-- Each `𝔐_{p,α}` is a maximal ideal, with residue field `𝔽_p`. -/
theorem maxIdealAt_isMaximal (α : ℤ_[p]) : (maxIdealAt (p := p) α).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalZMod_surjective α)

theorem natCast_mem_maxIdealAt (α : ℤ_[p]) : ((p : ℕ) : R_193) ∈ maxIdealAt α := by
  rw [maxIdealAt, RingHom.mem_ker, map_natCast, ZMod.natCast_self]

/-! ### The classification of the maximal ideals above `p` -/

/-- A `p`-adic integer is a unit exactly when its norm exceeds `1/2`; this is the quantitative
form used to see that "`f` is a unit at `x`" is an *open* condition. -/
theorem not_dvd_iff_half_lt_norm {y : ℤ_[p]} : ¬ ((p : ℤ_[p]) ∣ y) ↔ 1 / 2 < ‖y‖ := by
  constructor
  · intro h
    have h1 : ‖y‖ = 1 := le_antisymm (PadicInt.norm_le_one y)
      (le_of_not_gt fun hlt => h ((PadicInt.norm_lt_one_iff_dvd y).mp hlt))
    rw [h1]; norm_num
  · rintro hlt ⟨z, rfl⟩
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm : ‖(p : ℤ_[p]) * z‖ ≤ ‖(p : ℤ_[p])‖ := by
      calc ‖(p : ℤ_[p]) * z‖ ≤ ‖(p : ℤ_[p])‖ * ‖z‖ := norm_mul_le _ _
        _ ≤ ‖(p : ℤ_[p])‖ * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one z) (norm_nonneg _)
        _ = ‖(p : ℤ_[p])‖ := mul_one _
    rw [PadicInt.norm_p] at hnorm
    have hle : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      have hmul : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt hppos)
      nlinarith [inv_nonneg.mpr hppos.le]
    linarith [hnorm.trans hle]

theorem isOpen_notMem_maxIdealAt (f : R_193) :
    IsOpen {x : ℤ_[p] | f ∉ maxIdealAt x} := by
  have hset : {x : ℤ_[p] | f ∉ maxIdealAt x}
      = (fun x : ℤ_[p] => ‖evalQp f x‖) ⁻¹' (Set.Ioi (1 / 2)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, mem_maxIdealAt_iff]
    rw [not_dvd_iff_half_lt_norm, PadicInt.norm_def, coe_evalPadic]
  rw [hset]
  exact (continuous_evalQp f).norm.isOpen_preimage _ isOpen_Ioi

/-- **Cahen–Chabert, Proposition V.2.3** (`D = ℤ`): every maximal ideal of `Int(ℤ)` containing the
prime `p` is `𝔐_{p,α}` for some `α ∈ ℤ_p`.

Proof: if not, maximality gives for every `α ∈ ℤ_p` an `f_α ∈ 𝔐` which is a `p`-adic unit at `α`.
The sets where `f_α` is a unit are open (`isOpen_notMem_maxIdealAt`) and cover the compact space
`ℤ_p`, so finitely many `f_1, …, f_r ∈ 𝔐` suffice; then
`g = 1 - ∏_i (1 - f_i^{p-1}) ∈ 𝔐` satisfies `g ≡ 1 (mod p)` at every point of `ℤ_p` — in
particular at every integer — so `g - 1 ∈ p·Int(ℤ) ⊆ 𝔐` by
`R_193.dvd_of_forall_dvd_evalInt`, forcing `1 ∈ 𝔐`. -/
theorem exists_eq_maxIdealAt {𝔐 : Ideal R_193} (h𝔐 : 𝔐.IsMaximal)
    (hp𝔐 : ((p : ℕ) : R_193) ∈ 𝔐) : ∃ α : ℤ_[p], 𝔐 = maxIdealAt α := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ α : ℤ_[p], ∃ f : R_193, f ∈ 𝔐 ∧ f ∉ maxIdealAt α := by
    intro α
    by_contra h
    push Not at h
    exact hcon α (h𝔐.eq_of_le (maxIdealAt_isMaximal α).ne_top h)
  choose F hF𝔐 hFα using key
  -- compactness
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun α : ℤ_[p] => {x : ℤ_[p] | F α ∉ maxIdealAt x})
    (fun α => isOpen_notMem_maxIdealAt (F α))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hFα x⟩)
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  set g : R_193 := 1 - ∏ α ∈ s, (1 - F α ^ (p - 1)) with hg
  -- `g ∈ 𝔐`
  have hg𝔐 : g ∈ 𝔐 := by
    have hq : (Ideal.Quotient.mk 𝔐) g = 0 := by
      have hprod : ∀ α ∈ s, (Ideal.Quotient.mk 𝔐) (1 - F α ^ (p - 1)) = 1 := by
        intro α _
        rw [map_sub, map_one, map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (hF𝔐 α),
          zero_pow hp1, sub_zero]
      rw [hg, map_sub, map_one, map_prod, Finset.prod_congr rfl hprod, Finset.prod_const_one,
        sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq
  -- `g ≡ 1 (mod p)` at every point of `ℤ_p`
  have hgval : ∀ x : ℤ_[p], evalZMod x g = 1 := by
    intro x
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hαs, hx⟩ := Set.mem_iUnion.mp hα
    have hne : evalZMod x (F α) ≠ 0 := by
      simpa [maxIdealAt, RingHom.mem_ker] using hx
    have hzero : ∏ β ∈ s, (1 - (evalZMod x (F β)) ^ (p - 1)) = 0 := by
      refine Finset.prod_eq_zero hαs ?_
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
    rw [hg, map_sub, map_one, map_prod]
    simp only [map_sub, map_one, map_pow] at hzero ⊢
    rw [hzero, sub_zero]
  -- hence `g - 1 ∈ p·Int(ℤ) ⊆ 𝔐`
  have hdvd : ((p : ℕ) : R_193) ∣ g - 1 := by
    have hz : ∀ z : ℤ, ((p : ℕ) : ℤ) ∣ evalInt z (g - 1) := by
      intro z
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← evalZMod_intCast, map_sub, map_one, hgval,
        sub_self]
    have := R_193.dvd_of_forall_dvd_evalInt (m := ((p : ℕ) : ℤ))
      (by exact_mod_cast hp.out.ne_zero) hz
    simpa using this
  have hsub : g - 1 ∈ 𝔐 := 𝔐.mem_of_dvd hdvd hp𝔐
  have hone : (1 : R_193) ∈ 𝔐 := by
    have := 𝔐.sub_mem hg𝔐 hsub
    simpa using this
  exact h𝔐.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

/-! ### The Pólya binomial polynomials and Mahler's basis

`padicExt` carries Pólya's binomial polynomials `binom n = X(X-1)⋯(X-n+1)/n!` to Mahler's basis
`mahler n` of `C(ℤ_[p], ℤ_[p])`.  This is the bridge that turns Mahler's theorem
(`Mathlib/NumberTheory/Padics/MahlerBasis.lean`) into *approximation of continuous functions on
`ℤ_p` by integer-valued polynomials*: truncate a Mahler series and round its coefficients to `ℤ`.
-/

/-- Pólya's `n`-th binomial polynomial as an element of `Int(ℤ)`. -/
noncomputable def binomialElt (n : ℕ) : R_193 := ⟨binomialPoly n, binomialPoly_mem_R_193 n⟩

@[simp] theorem coe_binomialElt (n : ℕ) : ((binomialElt n : R_193) : ℚ[X]) = binomialPoly n := rfl

theorem evalInt_binomialElt_natCast (n k : ℕ) :
    evalInt (k : ℤ) (binomialElt n) = (k.choose n : ℤ) := by
  have hf : ((n.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h : ((evalInt (k : ℤ) (binomialElt n) : ℤ) : ℚ) = ((k.choose n : ℕ) : ℚ) := by
    rw [evalInt_apply, coe_binomialElt, binomialPoly, eval_mul, eval_C]
    have hk : (((k : ℕ) : ℤ) : ℚ) = ((k : ℕ) : ℚ) := by push_cast; ring
    rw [hk, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  exact_mod_cast h

/-- **Pólya meets Mahler**: the `p`-adic extension of the `n`-th binomial polynomial is the `n`-th
Mahler basis function. -/
theorem padicExt_binomialElt (n : ℕ) :
    padicExt (p := p) (binomialElt n) = mahler n := by
  refine ContinuousMap.coe_injective (PadicInt.denseRange_natCast.equalizer
    (map_continuous _) (map_continuous _) (funext fun k => ?_))
  simp only [Function.comp_apply]
  rw [mahler_natCast_eq, padicExt_apply,
    show ((k : ℕ) : ℤ_[p]) = (((k : ℕ) : ℤ) : ℤ_[p]) by push_cast; ring,
    evalPadic_intCast, evalInt_binomialElt_natCast]
  push_cast
  ring

/-- A finite `ℤ`-combination of binomial polynomials extends to the corresponding combination of
Mahler basis functions.  Combined with Mahler's theorem (`PadicInt.mahlerEquiv`) and the density
of `ℤ` in `ℤ_[p]`, this is what lets one approximate an arbitrary continuous function
`ℤ_p → ℤ_p` uniformly by (extensions of) integer-valued polynomials. -/
theorem padicExtHom_sum_zsmul (s : Finset ℕ) (a : ℕ → ℤ) :
    (padicExtHom (p := p)) (∑ j ∈ s, a j • binomialElt j)
      = ∑ j ∈ s, a j • (mahler j : C(ℤ_[p], ℤ_[p])) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_zsmul, padicExtHom_apply, padicExt_binomialElt]

end R_193

end DartLean
