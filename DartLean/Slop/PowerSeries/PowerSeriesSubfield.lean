module

public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import DartLean.Slop.CommutativeAlgebra.SubfieldIntersection
public import DartLean.Slop.CommutativeAlgebra.DerivationExistence

@[expose] public section

universe u v w

namespace DartLean

/-! # Power series over a subfield, in exponents divisible by `p`

For a field `k` of characteristic `p` and a subfield `F ⊆ k`, this file studies the subring

`A_F = F⟦x₁ ^ p, …, x_n ^ p⟧ ⊆ A = k⟦x₁, …, x_n⟧`

of power series whose coefficients lie in `F` and which are supported in exponents divisible by
`p`.  This is the ring called `A_J` in Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5),
and the two facts proved here are the ones that tag needs:

* `MvPowerSeriesSub.finite_of_span` — if `k` is spanned over `F` by finitely many elements then
  `A` is a finite `A_F`-module (Stacks 0394 = Algebra 10.97.7 in this special case).  The spanning
  family is the expected one, `{e_j · x^E : 0 ≤ E < p}`.
* `MvPowerSeriesSub.mem_frobeniusRange_iff` — `A_{k ^ p}` is exactly the set of `p`-th powers in
  `A`, i.e. the image of the Frobenius.  This uses Mathlib's `MvPowerSeries.expand` and
  `MvPowerSeries.map_frobenius_expand`.
* `MvPowerSeriesSub.mem_coeffSubring_of_mul_mem` — the **division lemma**
  `Frac (A_F) ∩ A = A_F`, i.e. `f * v = u` with `u, v ∈ A_F`, `v ≠ 0` forces `f ∈ A_F`.  This is
  the half of Stacks 07P5(2) that turns the intersection of the `k_J` into an intersection of the
  `Frac (A_J)`.
-/

namespace MvPowerSeriesSub

open MvPowerSeries

variable {σ : Type u} {k : Type v} [Field k]

section Defs

/-- `pDvd p d` says that every exponent of the multi-index `d` is divisible by `p`. -/
def pDvd (p : ℕ) (d : σ →₀ ℕ) : Prop := ∀ i, p ∣ d i

instance (p : ℕ) (d : σ →₀ ℕ) [Fintype σ] : Decidable (pDvd p d) := by
  unfold pDvd; infer_instance

/-- The subring `F⟦x^p⟧` of `k⟦x⟧`: power series with coefficients in `F`, supported on
multi-indices all of whose exponents are divisible by `p`. -/
def coeffSubring (F : Subfield k) (p : ℕ) : Subring (MvPowerSeries σ k) where
  carrier := {f | (∀ d, coeff d f ∈ F) ∧ ∀ d, ¬ pDvd p d → coeff d f = 0}
  zero_mem' := ⟨fun d => by simp, fun d _ => by simp⟩
  one_mem' := by
    classical
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · by_cases h : d = 0 <;> simp [MvPowerSeries.coeff_one, h]
    · rw [MvPowerSeries.coeff_one]
      exact ite_eq_right fun h => hd (by simp [pDvd, h])
  add_mem' := fun {a b} ha hb =>
    ⟨fun d => by simpa using Subfield.add_mem _ (ha.1 d) (hb.1 d),
     fun d hd => by simp [ha.2 d hd, hb.2 d hd]⟩
  neg_mem' := fun {a} ha =>
    ⟨fun d => by simpa using Subfield.neg_mem _ (ha.1 d), fun d hd => by simp [ha.2 d hd]⟩
  mul_mem' := by
    classical
    intro a b ha hb
    constructor
    · intro d
      rw [MvPowerSeries.coeff_mul]
      exact sum_mem fun x _ => Subfield.mul_mem _ (ha.1 _) (hb.1 _)
    · intro d hd
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : pDvd p x.1
      · have h2 : ¬ pDvd p x.2 := by
          intro h2
          refine hd fun i => ?_
          have hxi : d i = x.1 i + x.2 i := by rw [← hx]; simp
          rw [hxi]
          exact Nat.dvd_add (h1 i) (h2 i)
        rw [hb.2 _ h2, mul_zero]
      · rw [ha.2 _ h1, zero_mul]

theorem mem_coeffSubring_iff {F : Subfield k} {p : ℕ} {f : MvPowerSeries σ k} :
    f ∈ coeffSubring F p ↔ (∀ d, coeff d f ∈ F) ∧ ∀ d, ¬ pDvd p d → coeff d f = 0 := Iff.rfl

end Defs

section Frobenius

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p]

omit hp in
theorem exists_nsmul_of_pDvd {d : σ →₀ ℕ} (h : pDvd p d) : ∃ m : σ →₀ ℕ, p • m = d :=
  ⟨d.mapRange (fun a => a / p) (by simp), by
    ext i
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mul_div_cancel' (h i) ⟩

theorem pow_mem_coeffSubring (f : MvPowerSeries σ k) :
    f ^ p ∈ coeffSubring (frobenius k p).fieldRange p := by
  have : ExpChar k p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hfe : f ^ p = map (frobenius k p) (expand p hp0 f) := (map_frobenius_expand p hp0).symm
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · rw [hfe, coeff_map]
    exact ⟨_, rfl⟩
  · obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ d i := by
      unfold pDvd at hd; push Not at hd; exact hd
    rw [hfe, coeff_map, coeff_expand_of_not_dvd p hp0 f hi]
    simp

theorem exists_pow_of_mem_coeffSubring {f : MvPowerSeries σ k}
    (hf : f ∈ coeffSubring (frobenius k p).fieldRange p) : ∃ g : MvPowerSeries σ k, g ^ p = f := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hroot : ∀ m : σ →₀ ℕ, ∃ c : k, c ^ p = coeff (p • m) f := by
    intro m
    obtain ⟨c, hc⟩ := hf.1 (p • m)
    exact ⟨c, hc⟩
  choose r hr using hroot
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries σ k, ∀ m, coeff m g = r m := ⟨fun m => r m, fun _ => rfl⟩
  refine ⟨g, ?_⟩
  have hfe : g ^ p = map (frobenius k p) (expand p hp0 g) := (map_frobenius_expand p hp0).symm
  rw [hfe]
  ext d
  rw [coeff_map]
  by_cases hd : pDvd p d
  · obtain ⟨m, rfl⟩ := exists_nsmul_of_pDvd hd
    rw [coeff_expand_smul, hg m]
    exact hr m
  · obtain ⟨i, hi⟩ : ∃ i, ¬ p ∣ d i := by
      unfold pDvd at hd; push Not at hd; exact hd
    rw [coeff_expand_of_not_dvd p hp0 _ hi, hf.2 d hd]
    simp

end Frobenius

section Finite

variable [Fintype σ] [DecidableEq σ]

/-- The multi-index attached to a family of exponents `< p`. -/
noncomputable def expIdx (p : ℕ) (E : σ → Fin p) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

omit [DecidableEq σ] in
@[simp]
theorem expIdx_apply (p : ℕ) (E : σ → Fin p) (i : σ) : expIdx p E i = (E i : ℕ) := rfl

/-- **Stacks [0394](https://stacks.math.columbia.edu/tag/0394) in the power series case.**
If `k` is spanned over the subfield `F` by `e₀, …, e_{r-1}`, then `k⟦x⟧` is spanned over
`F⟦x^p⟧` by the finitely many monomials `e_j · x^E` with `0 ≤ E < p`. -/
theorem exists_span_repr {F : Subfield k} {p : ℕ} (hp0 : 0 < p) {r : ℕ} (e : Fin r → k)
    (he : ∀ c : k, ∃ lam : Fin r → k, (∀ j, lam j ∈ F) ∧ ∑ j, lam j * e j = c)
    (f : MvPowerSeries σ k) :
    ∃ g : Fin r × (σ → Fin p) → MvPowerSeries σ k, (∀ x, g x ∈ coeffSubring F p) ∧
      ∑ x, MvPowerSeries.monomial (expIdx p x.2) (e x.1) * g x = f := by
  classical
  choose lam hlamF hlam using fun c => he c
  have hgex : ∀ x : Fin r × (σ → Fin p), ∃ gx : MvPowerSeries σ k,
      ∀ D, coeff D gx = if pDvd p D then lam (coeff (D + expIdx p x.2) f) x.1 else 0 :=
    fun x => ⟨fun D => if pDvd p D then lam (coeff (D + expIdx p x.2) f) x.1 else 0, fun _ => rfl⟩
  choose g hg using hgex
  refine ⟨g, fun x => ?_, ?_⟩
  · refine ⟨fun D => ?_, fun D hD => ?_⟩
    · rw [hg]
      split
      · exact hlamF _ _
      · exact zero_mem _
    · rw [hg, ite_eq_right hD]
  · ext D
    set E₀ : σ → Fin p := fun i => ⟨D i % p, Nat.mod_lt _ hp0⟩ with hE₀
    have hE₀le : expIdx p E₀ ≤ D := by
      rw [Finsupp.le_def]
      intro i
      simpa [hE₀] using Nat.mod_le (D i) p
    have hE₀dvd : pDvd p (D - expIdx p E₀) := by
      intro i
      rw [Finsupp.tsub_apply]
      simpa [hE₀] using Nat.dvd_sub_mod (D i)
    have hterm : ∀ x : Fin r × (σ → Fin p),
        coeff D (MvPowerSeries.monomial (expIdx p x.2) (e x.1) * g x)
          = if x.2 = E₀ then e x.1 * lam (coeff D f) x.1 else 0 := by
      intro x
      rw [MvPowerSeries.coeff_monomial_mul]
      by_cases hle : expIdx p x.2 ≤ D
      · rw [ite_eq_left hle, hg]
        by_cases hdvd : pDvd p (D - expIdx p x.2)
        · have hEE : x.2 = E₀ := by
            funext i
            apply Fin.ext
            obtain ⟨t, ht⟩ := hdvd i
            rw [Finsupp.tsub_apply, expIdx_apply] at ht
            have hEle : (x.2 i : ℕ) ≤ D i := by
              have := (Finsupp.le_def.mp hle) i
              simpa using this
            have hDi : D i = (x.2 i : ℕ) + p * t := by omega
            have : D i % p = (x.2 i : ℕ) := by
              rw [hDi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.2 i).isLt]
            simp [hE₀, this]
          rw [ite_eq_left hdvd, ite_eq_left hEE, tsub_add_cancel_of_le hle]
        · have hne : x.2 ≠ E₀ := fun hEE => hdvd (by rw [hEE]; exact hE₀dvd)
          rw [ite_eq_right hdvd, mul_zero, ite_eq_right hne]
      · have hne : x.2 ≠ E₀ := fun hEE => hle (by rw [hEE]; exact hE₀le)
        rw [ite_eq_right hle, ite_eq_right hne]
    rw [map_sum]
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    rw [Fintype.sum_prod_type]
    have : ∀ j : Fin r, (∑ E : σ → Fin p, if E = E₀ then e j * lam (coeff D f) j else 0)
        = e j * lam (coeff D f) j := by
      intro j
      rw [Finset.sum_ite_eq' Finset.univ E₀ fun _ => e j * lam (coeff D f) j]
      simp
    rw [Finset.sum_congr rfl fun j _ => this j]
    calc ∑ j, e j * lam (coeff D f) j
        = ∑ j, lam (coeff D f) j * e j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = coeff D f := hlam _

theorem subring_smul_def {R : Type*} [CommRing R] (S : Subring R) (c : ↥S) (x : R) :
    c • x = (c : R) * x := rfl

/-- A finite-dimensional subfield extension gives a finite spanning family, elementarily. -/
theorem exists_span_family (F : Subfield k) [FiniteDimensional ↥F k] :
    ∃ (r : ℕ) (e : Fin r → k),
      ∀ c : k, ∃ lam : Fin r → k, (∀ j, lam j ∈ F) ∧ ∑ j, lam j * e j = c := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ↥F k).FG)
  refine ⟨s.card, fun i => ((s.equivFin.symm i : {x // x ∈ s}) : k), fun c => ?_⟩
  have hrange : Set.range (fun i : Fin s.card => ((s.equivFin.symm i : {x // x ∈ s}) : k))
      = (s : Set k) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).property
    · intro hy; exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
  have hc : c ∈ Submodule.span ↥F
      (Set.range fun i : Fin s.card => ((s.equivFin.symm i : {x // x ∈ s}) : k)) := by
    rw [hrange, hs]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨lam, hlam⟩ := hc
  exact ⟨fun j => (lam j : k), fun j => (lam j).property, hlam⟩

omit [Fintype σ] [DecidableEq σ] in
/-- `k⟦x⟧` is a finite module over `F⟦x^p⟧` whenever `k` is finite over `F`. -/
theorem finite_coeffSubring {F : Subfield k} {p : ℕ} (hp0 : 0 < p) [FiniteDimensional ↥F k]
    [Finite σ] : Module.Finite ↥(coeffSubring (σ := σ) F p) (MvPowerSeries σ k) := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨r, e, he⟩ := exists_span_family F
  set b : Fin r × (σ → Fin p) → MvPowerSeries σ k :=
    fun x => MvPowerSeries.monomial (expIdx p x.2) (e x.1) with hb
  refine Module.Finite.of_fg_top ⟨Finset.univ.image b, ?_⟩
  rw [eq_top_iff]
  rintro f -
  have hcoe : ((Finset.univ.image b : Finset (MvPowerSeries σ k)) : Set (MvPowerSeries σ k))
      = Set.range b := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hcoe, Submodule.mem_span_range_iff_exists_fun]
  obtain ⟨g, hgmem, hgsum⟩ := exists_span_repr hp0 e he f
  refine ⟨fun x => ⟨g x, hgmem x⟩, ?_⟩
  rw [← hgsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [subring_smul_def]
  exact mul_comm _ _

end Finite

section Division

variable {p : ℕ}

/-- If `d = x₁ + x₂` and both `d` and `x₂` have all exponents divisible by `p`, so does `x₁`. -/
private theorem pDvd_fst {d x₁ x₂ : σ →₀ ℕ} (hx : x₁ + x₂ = d) (hd : pDvd p d)
    (h2 : pDvd p x₂) : pDvd p x₁ := by
  intro i
  have hdi : d i = x₂ i + x₁ i := by rw [← hx]; simp; omega
  have h : p ∣ x₂ i + x₁ i := by rw [← hdi]; exact hd i
  exact (Nat.dvd_add_right (h2 i)).mp h

private theorem pDvd_add {d x₁ x₂ : σ →₀ ℕ} (hx : x₁ + x₂ = d) (h1 : pDvd p x₁)
    (h2 : pDvd p x₂) : pDvd p d := by
  intro i
  have hdi : d i = x₁ i + x₂ i := by rw [← hx]; simp
  rw [hdi]
  exact Nat.dvd_add (h1 i) (h2 i)

/-- **The division lemma**: `Frac (A_F) ∩ A = A_F`.  If `f ∈ k⟦x⟧` satisfies `f * v = u` with
`u, v ∈ F⟦x ^ p⟧` and `v ≠ 0`, then `f ∈ F⟦x ^ p⟧`.

Two independent coefficientwise arguments.  For the *support*: the part of `f` living in
multi-indices not divisible by `p` still multiplies `v` to `0`, and `k⟦x⟧` is a domain.  For the
*coefficients*: an `F`-linear map `ψ : k → k` vanishing on `F` commutes with multiplication by `v`
(whose coefficients lie in `F`), so it kills `f` as well. -/
theorem mem_coeffSubring_of_mul_mem {F : Subfield k} {f v u : MvPowerSeries σ k}
    (hv : v ∈ coeffSubring F p) (hu : u ∈ coeffSubring F p) (hv0 : v ≠ 0)
    (heq : f * v = u) : f ∈ coeffSubring F p := by
  classical
  -- a uniform "cancel `v`" step
  have hcancel : ∀ g : MvPowerSeries σ k, (∀ e, coeff e (g * v) = 0) → ∀ e, coeff e g = 0 := by
    intro g hgv e
    have hz : g * v = 0 := by ext e'; simpa using hgv e'
    rcases mul_eq_zero.mp hz with h | h
    · rw [h]; simp
    · exact absurd h hv0
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · -- coefficients: apply an `F`-linear functional killing `F`
    by_contra hnot
    set Fsub : Submodule ↥F k := LinearMap.range (Algebra.linearMap ↥F k) with hFsub
    have hmemFsub : ∀ x : k, x ∈ F → x ∈ Fsub := fun x hx => ⟨⟨x, hx⟩, rfl⟩
    have hdnot : coeff d f ∉ Fsub := by
      rintro ⟨c, hc⟩
      exact hnot (hc ▸ c.property)
    obtain ⟨φ, hφne, hφmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hdnot inferInstance
    set ψ : k →ₗ[↥F] k := (Algebra.linearMap ↥F k).comp φ with hψdef
    have hψapp : ∀ x : k, ψ x = ((φ x : ↥F) : k) := fun _ => rfl
    have hψzero : ∀ x : k, x ∈ F → ψ x = 0 := by
      intro x hx
      have hmem : φ x ∈ Fsub.map φ := ⟨x, hmemFsub x hx, rfl⟩
      rw [hφmap] at hmem
      rw [hψapp, show φ x = 0 by simpa using hmem]
      simp
    have hψne : ψ (coeff d f) ≠ 0 := by
      rw [hψapp]
      simpa using hφne
    obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries σ k, ∀ e, coeff e g = ψ (coeff e f) :=
      ⟨fun e => ψ (coeff e f), fun _ => rfl⟩
    have hgv : ∀ e, coeff e (g * v) = 0 := by
      intro e
      rw [MvPowerSeries.coeff_mul]
      have hstep : ∀ x ∈ Finset.antidiagonal e,
          coeff x.1 g * coeff x.2 v = ψ (coeff x.1 f * coeff x.2 v) := by
        intro x _
        have hsmul : coeff x.1 f * coeff x.2 v
            = (⟨coeff x.2 v, hv.1 x.2⟩ : ↥F) • coeff x.1 f := by
          rw [SubfieldFamily.subfield_smul_def]; ring
        rw [hsmul, map_smul, SubfieldFamily.subfield_smul_def, hg]
        ring
      rw [Finset.sum_congr rfl hstep, ← map_sum, ← MvPowerSeries.coeff_mul, heq,
        hψzero _ (hu.1 e)]
    exact hψne (by rw [← hg d]; exact hcancel g hgv d)
  · -- support
    obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries σ k,
        ∀ e, coeff e g = if pDvd p e then 0 else coeff e f :=
      ⟨fun e => if pDvd p e then 0 else coeff e f, fun _ => rfl⟩
    have hg1 : ∀ e, ¬ pDvd p e → coeff e g = coeff e f := fun e he => by rw [hg, ite_eq_right he]
    have hg2 : ∀ e, pDvd p e → coeff e g = 0 := fun e he => by rw [hg, ite_eq_left he]
    have hgv : ∀ e, coeff e (g * v) = 0 := by
      intro e
      rw [MvPowerSeries.coeff_mul]
      by_cases he : pDvd p e
      · refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.mem_antidiagonal] at hx
        by_cases h2 : pDvd p x.2
        · rw [hg2 _ (pDvd_fst hx he h2), zero_mul]
        · rw [hv.2 _ h2, mul_zero]
      · have hcongr : ∀ x ∈ Finset.antidiagonal e,
            coeff x.1 g * coeff x.2 v = coeff x.1 f * coeff x.2 v := by
          intro x hx
          rw [Finset.mem_antidiagonal] at hx
          by_cases h2 : pDvd p x.2
          · have h1 : ¬ pDvd p x.1 := fun h1 => he (pDvd_add hx h1 h2)
            rw [hg1 _ h1]
          · rw [hv.2 _ h2, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hcongr, ← MvPowerSeries.coeff_mul, heq, hu.2 e he]
    rw [← hg1 d hd]
    exact hcancel g hgv d

/-- The coefficient subrings of a family of subfields intersect in the coefficient subring of the
intersection. -/
theorem mem_coeffSubring_of_forall {ι : Type w} {E : ι → Subfield k} {K₀ : Subfield k}
    [Nonempty ι] (hinter : ∀ x : k, (∀ a, x ∈ E a) → x ∈ K₀) {f : MvPowerSeries σ k}
    (hf : ∀ a, f ∈ coeffSubring (E a) p) : f ∈ coeffSubring K₀ p :=
  ⟨fun d => hinter _ fun a => (hf a).1 d,
   fun d hd => (hf (Classical.arbitrary ι)).2 d hd⟩

end Division

end MvPowerSeriesSub

open MvPowerSeries MvPowerSeriesSub

/-- **Stacks [07PH](https://stacks.math.columbia.edu/tag/07PH) when the coefficient field has
finite `p`-degree.**  Let `k` be a field of characteristic `p` with `[k : k ^ p] < ∞`, let `B` be a
domain which is module-finite over `A = k⟦x₁, …, x_n⟧`, and let `L = Frac B` have characteristic
`p`.  Then any `f ∈ B` which is not a `p`-th power in `L` is detected by a derivation `D : B → B`.

The point is that `A` is module-finite over its subring `A ^ p = k ^ p⟦x₁ ^ p, …, x_n ^ p⟧` of
`p`-th powers, so `exists_derivation_ne_zero_of_notMem_pow` applies with that subring as base.
For general (infinite `p`-degree) `k` one has to replace `k ^ p` by a finite-index subfield
`k' ⊆ k` chosen so that `f` avoids `L ^ p · Frac (k'⟦x ^ p⟧)`; that is done in
`DartLean/Slop/CommutativeAlgebra/DerivationExistenceGeneral.lean`, at the cost of assuming `A → B` injective. -/
theorem exists_derivation_ne_zero_of_notMem_pow_mvPowerSeries
    {n : ℕ} {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    [FiniteDimensional ↥((frobenius k p).fieldRange) k]
    {B : Type v} [CommRing B] [IsDomain B]
    [Algebra (MvPowerSeries (Fin n) k) B] [Module.Finite (MvPowerSeries (Fin n) k) B]
    {L : Type w} [Field L] [Algebra B L] [IsFractionRing B L] [CharP L p]
    {f : B} (hf : ∀ u : L, u ^ p ≠ algebraMap B L f) :
    ∃ D : Derivation ℤ B B, D f ≠ 0 := by
  classical
  set A' : Subring (MvPowerSeries (Fin n) k) := coeffSubring (frobenius k p).fieldRange p with hA'
  let : Algebra ↥A' B := ((algebraMap (MvPowerSeries (Fin n) k) B).comp A'.subtype).toAlgebra
  have : IsScalarTower ↥A' (MvPowerSeries (Fin n) k) B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite ↥A' (MvPowerSeries (Fin n) k) := finite_coeffSubring hp.out.pos
  have : Module.Finite ↥A' B := Module.Finite.trans (MvPowerSeries (Fin n) k) B
  refine exists_derivation_ne_zero_of_notMem_pow (A := ↥A') (p := p) ?_ hf
  intro a
  obtain ⟨g, hg⟩ := exists_pow_of_mem_coeffSubring a.property
  refine ⟨algebraMap B L (algebraMap (MvPowerSeries (Fin n) k) B g), ?_⟩
  rw [← map_pow, ← map_pow, hg]
  rfl

end DartLean
