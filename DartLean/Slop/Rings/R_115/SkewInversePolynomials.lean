module

public import DartLean.Slop.PowerSeries.LeftSkewPowerSeries
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace DartLean

open Finset

/-! # The Dischinger–Müller bimodule `E = [X⁻¹]K` of inverse polynomials

Let `K` be a field, `α : K →+* K` a ring endomorphism, and `S = K[[x; α]]` the
**left**-coefficient skew power series ring of `DartLean/Slop/PowerSeries/LeftSkewPowerSeries.lean`
(`x * a = α a * x`).  Dischinger–Müller, *Left PF is not right PF*, Comm. Algebra **14** (1986)
1223–1227, **p. 1224–1225**, construct an `S`-bimodule

`E := [X⁻¹]K = {∑_{i=0}^m X⁻ⁱ kᵢ : kᵢ ∈ K}`,  with `k X⁻ⁱ = X⁻ⁱ αⁱ(k)`,

so that `X⁰, X⁻¹, X⁻², …` is a right `K`-basis; here it is `ℕ →₀ K`, with the basis element
`X⁻ⁱ` recorded as `Finsupp.single i`.  The two actions are their equations **(4)** and **(5)**
(p. 1225):

* (4) `(kⱼ Xʲ) · (X⁻ⁱ kᵢ) := 0` if `i < j`, and `X^{-(i-j)} α^{i-j}(kⱼ) kᵢ` otherwise;
* (5) `(X⁻ⁱ kᵢ) · (k_h X^h) := 0` if `i < h`, and `X^{-(i-h)} β^h(kᵢ k_h)` otherwise,

where `β : K → K` is **additive only** (not a ring map), obtained on p. 1224 by choosing an
`α(K)`-subspace `U ⊆ K` with `K = α(K) ⊕ U`, letting `π : K ↠ α(K)` be the projection and setting
`β := α⁻¹π`.  The single property of `β` that makes (4) and (5) into a *bimodule* is their
equation **(6)**:

* (6) `βⁱ(k' · αⁱ(k)) = βⁱ(k') k` for all `k, k' ∈ K`.

## What this file abstracts

Only (6) — at `i = 1`, from which the general `i` follows by induction — is needed, so the input
here is packaged as `AlphaSection K α`: an additive `β : K → K` with `β (k' * α k) = β k' * k`.
`AlphaSection.ofInjective` produces one for *any* injective endomorphism of a field, which is
exactly Dischinger–Müller's own argument: `α(K)` is a subfield, `K` is an `α(K)`-vector space, and
the inclusion `α(K) ↪ K` of `α(K)`-modules has a left inverse `π` because every subspace of a
vector space is a direct summand — i.e. "we choose an `α(K)`-subspace `U` of `K` with
`K = α(K) ⊕ U`".  (6) is then just the `α(K)`-linearity of `π`.

## Indexing

Writing `e = ∑ᵢ X⁻ⁱ eᵢ` and `f = ∑_d f_d x^d` and putting `m` for the exponent of the *result*,
(4) and (5) become, with `i = m + d`:

* `(f · e)_m = ∑_d αᵐ(f_d) · e_{m+d}`
* `(e · f)_m = ∑_d β^d(e_{m+d} · f_d)`

Both sums are finite even though `S` is a power series ring, because `e` is finitely supported —
this is what makes `E` a `Finsupp` and not a second power series object.  `SkewInversePoly.shift`
packages that finiteness once, and `shift_coeff` lets the truncation bound be *any* `N` past which
`e` vanishes, which is what makes the associativity computations go through with a single `N` on
both sides.

Nothing here is Dischinger–Müller's (7)–(10) (`soc(ₛE) = X⁰K = soc(E_S)`, `ₛE` injective, hence
the minimal left cogenerator, `E_S` not injective, `S ≅ End(ₛE)`); this file is only the bimodule.
-/

/-! ## `β`: an additive section of `α` in the sense of Dischinger–Müller (6) -/

/-- An **`α`-section**: an additive map `β : K → K` satisfying Dischinger–Müller's equation (6)
at `i = 1`, `β (k' · α k) = β(k') · k` (p. 1225).  Their `β = α⁻¹π` for a projection
`π : K ↠ α(K)` along an `α(K)`-subspace complement is the motivating example, produced by
`AlphaSection.ofInjective`. -/
structure AlphaSection (K : Type*) [CommRing K] (α : K →+* K) where
  /-- The underlying function. -/
  toFun : K → K
  /-- `β` is additive. -/
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  /-- `β 0 = 0`. -/
  map_zero' : toFun 0 = 0
  /-- Dischinger–Müller (6) at `i = 1`. -/
  map_mul_alpha' : ∀ k' k : K, toFun (k' * α k) = toFun k' * k

namespace AlphaSection

variable {K : Type*} [CommRing K] {α : K →+* K}

instance : CoeFun (AlphaSection K α) (fun _ => K → K) := ⟨AlphaSection.toFun⟩

@[simp] theorem map_add (β : AlphaSection K α) (x y : K) : β (x + y) = β x + β y := β.map_add' x y
@[simp] theorem map_zero (β : AlphaSection K α) : β 0 = 0 := β.map_zero'

/-- Dischinger–Müller (6) at `i = 1`. -/
theorem map_mul_alpha (β : AlphaSection K α) (k' k : K) : β (k' * α k) = β k' * k :=
  β.map_mul_alpha' k' k

@[simp] theorem iterate_map_zero (β : AlphaSection K α) (i : ℕ) : (⇑β)^[i] (0 : K) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, β.map_zero, ih]

theorem iterate_map_add (β : AlphaSection K α) (i : ℕ) (x y : K) :
    (⇑β)^[i] (x + y) = (⇑β)^[i] x + (⇑β)^[i] y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, β.map_add, ih]

theorem iterate_map_sum (β : AlphaSection K α) (i : ℕ) {ι : Type*} (s : Finset ι) (F : ι → K) :
    (⇑β)^[i] (∑ j ∈ s, F j) = ∑ j ∈ s, (⇑β)^[i] (F j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, β.iterate_map_add, ih, Finset.sum_insert ha]

/-- **Dischinger–Müller (6)**, for every `i`: `βⁱ(k' · αⁱ(k)) = βⁱ(k') · k`. -/
theorem iterate_map_mul_alpha (β : AlphaSection K α) (i : ℕ) (k' k : K) :
    (⇑β)^[i] (k' * (⇑α)^[i] k) = (⇑β)^[i] k' * k := by
  induction i generalizing k' with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply' (f := ⇑α), Function.iterate_succ_apply (f := ⇑β),
      β.map_mul_alpha, ih, Function.iterate_succ_apply (f := ⇑β)]

/-! ### Existence: any injective endomorphism of a field admits an `α`-section

This is Dischinger–Müller's own construction (p. 1224): `α(K)` is a subfield of `K`, `K` is an
`α(K)`-vector space, and one *chooses* an `α(K)`-subspace `U` with `K = α(K) ⊕ U`.  Equivalently —
and this is what is done below — the inclusion `α(K) ↪ K` of `α(K)`-modules has an `α(K)`-linear
left inverse `π`, because a subspace of a vector space is always a direct summand.  Any complement
`U` gives such a `π` and any such `π` gives a complement (`ker π`), so nothing is lost or added by
working with `π`; the choice is made by `Classical.choice` exactly where the paper writes "we
choose".  Equation (6) is then `α(K)`-linearity of `π`. -/

section OfInjective

variable {K : Type*} [Field K] (α : K →+* K)

/-- **Dischinger–Müller's choice of complement, p. 1224**, in the equivalent form of a projection:
an `α(K)`-linear left inverse `π : K → α(K)` of the inclusion `α(K) ↪ K`.  It exists because the
inclusion is an injective map of vector spaces over the field `α(K)`, so `α(K)` is a direct
summand; `ker π` is the paper's complement `U`, and any `U` gives such a `π`. -/
theorem exists_proj :
    ∃ π : K →ₗ[α.fieldRange] α.fieldRange, ∀ y : α.fieldRange, π (y : K) = y := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap (α.fieldRange) K)
      (LinearMap.ker_eq_bot.2 (fun x y h => Subtype.ext h))
  exact ⟨g, fun y => LinearMap.congr_fun hg y⟩

/-- The chosen `α(K)`-linear projection `π : K ↠ α(K)` (Dischinger–Müller p. 1224). -/
noncomputable def proj : K →ₗ[α.fieldRange] α.fieldRange := (exists_proj α).choose

@[simp] theorem proj_coe (y : α.fieldRange) : proj α (y : K) = y := (exists_proj α).choose_spec y

/-- `π` is `α(K)`-linear, in the elementwise form that gives Dischinger–Müller's (6):
`π(k' · α k) = π(k') · α k`. -/
theorem coe_proj_mul_alpha (k' k : K) :
    ((proj α (k' * α k) : α.fieldRange) : K) = ((proj α k' : α.fieldRange) : K) * α k := by
  have hy : α k ∈ α.fieldRange := RingHom.mem_fieldRange_self α k
  have hsmul : k' * α k = (⟨α k, hy⟩ : α.fieldRange) • k' := by
    rw [Algebra.smul_def]
    exact mul_comm _ _
  rw [hsmul, map_smul, Algebra.smul_def]
  simp [mul_comm]

/-- `α ∘ α⁻¹π = π`: `α⁻¹` is applied only to elements of `α(K)`, where it is genuinely inverse. -/
theorem alpha_invFun_proj (x : K) :
    α (Function.invFun α ((proj α x : α.fieldRange) : K)) = ((proj α x : α.fieldRange) : K) :=
  Function.invFun_eq (RingHom.mem_fieldRange.1 (proj α x).property)

/-- **Existence of `β`**: every injective endomorphism of a field admits an `α`-section, namely
Dischinger–Müller's `β = α⁻¹π` (p. 1224). -/
noncomputable def _root_.DartLean.AlphaSection.ofInjective (hα : Function.Injective α) :
    AlphaSection K α where
  toFun x := Function.invFun α ((proj α x : α.fieldRange) : K)
  map_add' x y := hα <| by
    rw [_root_.map_add α, alpha_invFun_proj α, alpha_invFun_proj α,
      alpha_invFun_proj α, _root_.map_add (proj α)]
    simp
  map_zero' := hα <| by
    rw [alpha_invFun_proj α, _root_.map_zero (proj α)]
    simp
  map_mul_alpha' k' k := hα <| by
    rw [map_mul α, alpha_invFun_proj α, alpha_invFun_proj α]
    exact coe_proj_mul_alpha α k' k

end OfInjective

end AlphaSection


/-! ## `E = [X⁻¹]K`, the bimodule -/

/-- **Dischinger–Müller's `E := [X⁻¹]K`** (p. 1224–1225): the finite sums `∑_{i=0}^m X⁻ⁱ kᵢ`,
`kᵢ ∈ K`, with `k X⁻ⁱ = X⁻ⁱ αⁱ(k)`, so that `X⁰, X⁻¹, X⁻², …` is a right `K`-basis.  Here it is
`ℕ →₀ K` with `single i c` standing for `X⁻ⁱ c`, wrapped in a structure so that the `S`-bimodule
structure of (4) and (5) cannot collide with module structures `ℕ →₀ K` has in its own right. -/
structure SkewInversePoly (K : Type*) [Field K] (α : K →+* K) (β : AlphaSection K α) where
  /-- Build an element of `E` from its `X⁻ⁱ`-coefficient family. -/
  ofFinsupp ::
  /-- The `X⁻ⁱ`-coefficient family. -/
  toFinsupp : ℕ →₀ K

namespace SkewInversePoly

variable {K : Type*} [Field K] {α : K →+* K} {β : AlphaSection K α}

/-- The coefficient of `X⁻ⁱ` in `e ∈ E`. -/
def coeff (e : SkewInversePoly K α β) (i : ℕ) : K := e.toFinsupp i

@[ext] theorem ext {e f : SkewInversePoly K α β} (h : ∀ i, e.coeff i = f.coeff i) : e = f := by
  cases e; cases f; exact congrArg _ (Finsupp.ext h)

/-- `X⁻ⁱ c`, the basis element `X⁻ⁱ` scaled on the right by `c ∈ K`. -/
noncomputable def single (i : ℕ) (c : K) : SkewInversePoly K α β := ⟨Finsupp.single i c⟩

@[simp] theorem coeff_single (i : ℕ) (c : K) (m : ℕ) :
    (single i c : SkewInversePoly K α β).coeff m = if i = m then c else 0 := by
  simp [single, coeff, Finsupp.single_apply, eq_comm]

/-! ### The additive structure (pointwise) -/

noncomputable instance : Zero (SkewInversePoly K α β) := ⟨⟨0⟩⟩
noncomputable instance : Add (SkewInversePoly K α β) := ⟨fun e f => ⟨e.toFinsupp + f.toFinsupp⟩⟩
noncomputable instance : Neg (SkewInversePoly K α β) := ⟨fun e => ⟨-e.toFinsupp⟩⟩
noncomputable instance : Sub (SkewInversePoly K α β) := ⟨fun e f => ⟨e.toFinsupp - f.toFinsupp⟩⟩

@[simp] theorem coeff_zero (i : ℕ) : (0 : SkewInversePoly K α β).coeff i = 0 := rfl
@[simp] theorem coeff_add (e f : SkewInversePoly K α β) (i : ℕ) :
    (e + f).coeff i = e.coeff i + f.coeff i := rfl
@[simp] theorem coeff_neg (e : SkewInversePoly K α β) (i : ℕ) : (-e).coeff i = -e.coeff i := rfl
@[simp] theorem coeff_sub (e f : SkewInversePoly K α β) (i : ℕ) :
    (e - f).coeff i = e.coeff i - f.coeff i := rfl

noncomputable instance : AddCommGroup (SkewInversePoly K α β) where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  neg_add_cancel _ := by ext i; simp
  sub_eq_add_neg _ _ := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-! ### Truncation bounds

`E` is a `Finsupp`, so the sums `∑_d` of (4) and (5) are finite.  `bound` is a crude index past
which `e` vanishes; `coeff_shift` then allows *any* such index as the truncation, which is what
makes both sides of an associativity computation truncate at the same place. -/

/-- A crude index past which `e` vanishes. -/
def bound (e : SkewInversePoly K α β) : ℕ := e.toFinsupp.support.sup id

theorem coeff_eq_zero_of_bound_lt {e : SkewInversePoly K α β} {i : ℕ} (h : e.bound < i) :
    e.coeff i = 0 := by
  by_contra hne
  have hle : i ≤ e.bound := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
  omega

/-- `m ↦ ∑_d φ m d (e_{m+d})`, the common shape of (4) and (5). -/
noncomputable def shift (φ : ℕ → ℕ → K → K) (hφ : ∀ m d, φ m d 0 = 0)
    (e : SkewInversePoly K α β) : SkewInversePoly K α β :=
  ⟨Finsupp.onFinset (Finset.range (e.bound + 1))
    (fun m => ∑ d ∈ Finset.range (e.bound + 1), φ m d (e.coeff (m + d)))
    (by
      intro m hm
      by_contra hc
      simp only [Finset.mem_range, not_lt] at hc
      exact hm (Finset.sum_eq_zero fun d _ => by
        rw [coeff_eq_zero_of_bound_lt (by omega), hφ]))⟩

theorem coeff_shift_def (φ : ℕ → ℕ → K → K) (hφ : ∀ m d, φ m d 0 = 0)
    (e : SkewInversePoly K α β) (m : ℕ) :
    (shift φ hφ e).coeff m = ∑ d ∈ Finset.range (e.bound + 1), φ m d (e.coeff (m + d)) := rfl

/-- The truncation index in `shift` may be replaced by any larger one. -/
theorem sum_shift_mono {φ : ℕ → ℕ → K → K} (hφ : ∀ m d, φ m d 0 = 0)
    {e : SkewInversePoly K α β} {N M : ℕ} (hNM : N ≤ M) (hN : ∀ i, N < i → e.coeff i = 0)
    (m : ℕ) :
    ∑ d ∈ Finset.range (N + 1), φ m d (e.coeff (m + d))
      = ∑ d ∈ Finset.range (M + 1), φ m d (e.coeff (m + d)) := by
  refine Finset.sum_subset (fun d hd => ?_) ?_
  · simp only [Finset.mem_range] at hd ⊢
    omega
  intro d hd hdn
  simp only [Finset.mem_range] at hd hdn
  rw [hN (m + d) (by omega), hφ]

/-- **The coefficient formula for (4)/(5)**: the truncation may be taken at any `N` past which
`e` vanishes. -/
theorem coeff_shift {φ : ℕ → ℕ → K → K} (hφ : ∀ m d, φ m d 0 = 0)
    {e : SkewInversePoly K α β} {N : ℕ} (hN : ∀ i, N < i → e.coeff i = 0) (m : ℕ) :
    (shift φ hφ e).coeff m = ∑ d ∈ Finset.range (N + 1), φ m d (e.coeff (m + d)) := by
  rw [coeff_shift_def]
  rw [sum_shift_mono hφ (le_max_right N e.bound) (fun i hi => coeff_eq_zero_of_bound_lt hi) m,
    sum_shift_mono hφ (le_max_left N e.bound) hN m]

theorem coeff_shift_eq_zero {φ : ℕ → ℕ → K → K} (hφ : ∀ m d, φ m d 0 = 0)
    {e : SkewInversePoly K α β} {N : ℕ} (hN : ∀ i, N < i → e.coeff i = 0) {m : ℕ} (hm : N < m) :
    (shift φ hφ e).coeff m = 0 := by
  rw [coeff_shift hφ hN]
  exact Finset.sum_eq_zero fun d _ => by rw [hN (m + d) (by omega), hφ]

/-! ### A triangle-to-square reindexing

The product in `S` is a convolution (a sum over `i + j = d`) while an iterated action is a square
sum (over `i ≤ N`, `j ≤ N`); since every summand carries the factor `e_{m+i+j}`, which vanishes
once `i + j > N`, the two agree. -/

theorem sum_antidiagonal_range_eq_sum_square {M : Type*} [AddCommMonoid M] (N : ℕ)
    (T : ℕ → ℕ → M) (hT : ∀ i j, N < i + j → T i j = 0) :
    ∑ d ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal d, T ij.1 ij.2
      = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), T i j := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_of_injOn (fun x => x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, i, j⟩ hx ⟨d', i', j'⟩ hy hij
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal] at hx hy
    simp only [Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨d, i, j⟩ hx
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal] at hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨i, j⟩ hij hnot
    refine hT i j ?_
    by_contra hle
    refine hnot ⟨⟨i + j, (i, j)⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨by omega, trivial⟩
  · rintro ⟨d, i, j⟩ _
    rfl

/-! ### The two actions, Dischinger–Müller (4) and (5) -/

/-- **Dischinger–Müller (4)**, the left `S`-action on `E`, in coefficients:
`(f · e)_m = ∑_d αᵐ(f_d) · e_{m+d}`. -/
noncomputable def leftAct (f : LeftSkewPowerSeries K α) (e : SkewInversePoly K α β) :
    SkewInversePoly K α β :=
  shift (fun m d c => (⇑α)^[m] (f.coeff d) * c) (fun _ _ => mul_zero _) e

/-- **Dischinger–Müller (5)**, the right `S`-action on `E`, in coefficients:
`(e · f)_m = ∑_d β^d(e_{m+d} · f_d)`. -/
noncomputable def rightAct (e : SkewInversePoly K α β) (f : LeftSkewPowerSeries K α) :
    SkewInversePoly K α β :=
  shift (fun _ d c => (⇑β)^[d] (c * f.coeff d))
    (fun _ d => by rw [zero_mul, β.iterate_map_zero]) e

theorem coeff_leftAct (f : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {N : ℕ}
    (hN : ∀ i, N < i → e.coeff i = 0) (m : ℕ) :
    (leftAct f e).coeff m
      = ∑ d ∈ Finset.range (N + 1), (⇑α)^[m] (f.coeff d) * e.coeff (m + d) :=
  coeff_shift _ hN m

theorem coeff_rightAct (f : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {N : ℕ}
    (hN : ∀ i, N < i → e.coeff i = 0) (m : ℕ) :
    (rightAct e f).coeff m
      = ∑ d ∈ Finset.range (N + 1), (⇑β)^[d] (e.coeff (m + d) * f.coeff d) :=
  coeff_shift _ hN m

theorem coeff_leftAct_eq_zero (f : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {N : ℕ}
    (hN : ∀ i, N < i → e.coeff i = 0) {m : ℕ} (hm : N < m) : (leftAct f e).coeff m = 0 :=
  coeff_shift_eq_zero _ hN hm

theorem coeff_rightAct_eq_zero (f : LeftSkewPowerSeries K α) {e : SkewInversePoly K α β} {N : ℕ}
    (hN : ∀ i, N < i → e.coeff i = 0) {m : ℕ} (hm : N < m) : (rightAct e f).coeff m = 0 :=
  coeff_shift_eq_zero _ hN hm

/-- (4) on a basis element, in the paper's own indexing: `f · (X⁻ⁱ c)` has `X⁻ᵐ`-coefficient
`αᵐ(f_{i-m}) c` for `m ≤ i`, and `0` for `m > i`. -/
theorem coeff_leftAct_single (f : LeftSkewPowerSeries K α) (i : ℕ) (c : K) (m : ℕ) :
    (leftAct f (single i c : SkewInversePoly K α β)).coeff m
      = if m ≤ i then (⇑α)^[m] (f.coeff (i - m)) * c else 0 := by
  rw [coeff_leftAct (N := i) f (fun j hj => by simp [coeff_single, show i ≠ j by omega])]
  have hzero : ∀ d, i ≠ m + d → (single i c : SkewInversePoly K α β).coeff (m + d) = 0 :=
    fun d hd => by simp [coeff_single, hd]
  by_cases hmi : m ≤ i
  · have hc : (single i c : SkewInversePoly K α β).coeff (m + (i - m)) = c := by
      simp [coeff_single, show m + (i - m) = i by omega]
    rw [Finset.sum_eq_single (i - m), hc]
    · simp [hmi]
    · exact fun d _ hne => by rw [hzero d (by omega), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.2 (show i - m < i + 1 by omega)) hmem
  · rw [Finset.sum_eq_zero fun d _ => by rw [hzero d (by omega), mul_zero]]
    simp [hmi]

/-- (5) on a basis element: `(X⁻ⁱ c) · f` has `X⁻ᵐ`-coefficient `β^{i-m}(c · f_{i-m})` for
`m ≤ i`, and `0` for `m > i`. -/
theorem coeff_rightAct_single (f : LeftSkewPowerSeries K α) (i : ℕ) (c : K) (m : ℕ) :
    (rightAct (single i c : SkewInversePoly K α β) f).coeff m
      = if m ≤ i then (⇑β)^[i - m] (c * f.coeff (i - m)) else 0 := by
  rw [coeff_rightAct (N := i) f (fun j hj => by simp [coeff_single, show i ≠ j by omega])]
  have hzero : ∀ d, i ≠ m + d → (single i c : SkewInversePoly K α β).coeff (m + d) = 0 :=
    fun d hd => by simp [coeff_single, hd]
  by_cases hmi : m ≤ i
  · have hc : (single i c : SkewInversePoly K α β).coeff (m + (i - m)) = c := by
      simp [coeff_single, show m + (i - m) = i by omega]
    rw [Finset.sum_eq_single (i - m), hc]
    · simp [hmi]
    · exact fun d _ hne => by rw [hzero d (by omega), zero_mul, β.iterate_map_zero]
    · intro hmem
      exact absurd (Finset.mem_range.2 (show i - m < i + 1 by omega)) hmem
  · rw [Finset.sum_eq_zero fun d _ => by
      rw [hzero d (by omega), zero_mul, β.iterate_map_zero]]
    simp [hmi]

/-! ### The bimodule structure -/

noncomputable instance : Module (LeftSkewPowerSeries K α) (SkewInversePoly K α β) where
  smul := leftAct
  one_smul e := by
    ext m
    change (leftAct 1 e).coeff m = e.coeff m
    rw [coeff_leftAct 1 (fun i hi => coeff_eq_zero_of_bound_lt hi),
      Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      simp [hd]
    · intro hmem
      exact absurd (Finset.mem_range.2 (by omega)) hmem
  mul_smul f g e := by
    ext m
    set N := e.bound with hNdef
    have hNe : ∀ i, N < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
    have hNge : ∀ i, N < i → (leftAct g e).coeff i = 0 := fun i hi =>
      coeff_leftAct_eq_zero g hNe hi
    change (leftAct (f * g) e).coeff m = (leftAct f (leftAct g e)).coeff m
    have hL : (leftAct (f * g) e).coeff m
        = ∑ d ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal d,
            (⇑α)^[m] (f.coeff ij.1) * (⇑α)^[m + ij.1] (g.coeff ij.2) *
              e.coeff (m + ij.1 + ij.2) := by
      rw [coeff_leftAct (f * g) hNe]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [LeftSkewPowerSeries.coeff_mul, LeftSkewPowerSeries.iterate_map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      subst hij
      rw [_root_.iterate_map_mul, ← Function.iterate_add_apply, ← add_assoc]
    have hR : (leftAct f (leftAct g e)).coeff m
        = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (⇑α)^[m] (f.coeff i) * (⇑α)^[m + i] (g.coeff j) * e.coeff (m + i + j) := by
      rw [coeff_leftAct f hNge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_leftAct g hNe, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rw [hL, sum_antidiagonal_range_eq_sum_square (M := K) N
      (fun i j => (⇑α)^[m] (f.coeff i) * (⇑α)^[m + i] (g.coeff j) * e.coeff (m + i + j))
      (fun i j hij => by rw [hNe (m + i + j) (by omega), mul_zero]), hR]
  smul_zero f := by
    ext m
    change (leftAct f (0 : SkewInversePoly K α β)).coeff m = 0
    rw [coeff_leftAct (N := 0) f (fun i _ => rfl)]
    exact Finset.sum_eq_zero fun d _ => by rw [coeff_zero, mul_zero]
  smul_add f e₁ e₂ := by
    ext m
    change (leftAct f (e₁ + e₂)).coeff m = (leftAct f e₁).coeff m + (leftAct f e₂).coeff m
    have h₁ : ∀ i, e₁.bound + e₂.bound < i → e₁.coeff i = 0 := fun i hi =>
      coeff_eq_zero_of_bound_lt (by omega)
    have h₂ : ∀ i, e₁.bound + e₂.bound < i → e₂.coeff i = 0 := fun i hi =>
      coeff_eq_zero_of_bound_lt (by omega)
    rw [coeff_leftAct f (fun i hi => by rw [coeff_add, h₁ i hi, h₂ i hi, add_zero]),
      coeff_leftAct f h₁, coeff_leftAct f h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [coeff_add, mul_add]
  add_smul f g e := by
    ext m
    change (leftAct (f + g) e).coeff m = (leftAct f e).coeff m + (leftAct g e).coeff m
    have hNe : ∀ i, e.bound < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
    rw [coeff_leftAct (f + g) hNe, coeff_leftAct f hNe, coeff_leftAct g hNe,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LeftSkewPowerSeries.coeff_add, LeftSkewPowerSeries.iterate_map_add', add_mul]
  zero_smul e := by
    ext m
    change (leftAct 0 e).coeff m = 0
    rw [coeff_leftAct 0 (fun i hi => coeff_eq_zero_of_bound_lt hi)]
    exact Finset.sum_eq_zero fun d _ => by
      rw [LeftSkewPowerSeries.coeff_zero, _root_.iterate_map_zero, zero_mul]

noncomputable instance : Module (LeftSkewPowerSeries K α)ᵐᵒᵖ (SkewInversePoly K α β) where
  smul f e := rightAct e f.unop
  one_smul e := by
    ext m
    change (rightAct e 1).coeff m = e.coeff m
    rw [coeff_rightAct 1 (fun i hi => coeff_eq_zero_of_bound_lt hi), Finset.sum_eq_single 0]
    · simp
    · intro d _ hd
      simp [hd]
    · intro hmem
      exact absurd (Finset.mem_range.2 (by omega)) hmem
  mul_smul x y e := by
    ext m
    set f := x.unop with hf
    set g := y.unop with hg
    set N := e.bound with hNdef
    have hNe : ∀ i, N < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
    have hNeg : ∀ i, N < i → (rightAct e g).coeff i = 0 := fun i hi =>
      coeff_rightAct_eq_zero g hNe hi
    change (rightAct e (g * f)).coeff m = (rightAct (rightAct e g) f).coeff m
    have hL : (rightAct e (g * f)).coeff m
        = ∑ d ∈ Finset.range (N + 1), ∑ ij ∈ Finset.antidiagonal d,
            (⇑β)^[ij.2] ((⇑β)^[ij.1] (e.coeff (m + ij.1 + ij.2) * g.coeff ij.1) *
              f.coeff ij.2) := by
      rw [coeff_rightAct (g * f) hNe]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [LeftSkewPowerSeries.coeff_mul, Finset.mul_sum, β.iterate_map_sum]
      refine Finset.sum_congr rfl ?_
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      subst hij
      rw [← mul_assoc, ← add_assoc, add_comm i j, Function.iterate_add_apply,
        β.iterate_map_mul_alpha]
    have hR : (rightAct (rightAct e g) f).coeff m
        = ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
            (⇑β)^[j] ((⇑β)^[i] (e.coeff (m + i + j) * g.coeff i) * f.coeff j) := by
      rw [coeff_rightAct f hNeg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_rightAct g hNe, Finset.sum_mul, β.iterate_map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [add_right_comm]
    rw [hL, sum_antidiagonal_range_eq_sum_square (M := K) N
      (fun i j => (⇑β)^[j] ((⇑β)^[i] (e.coeff (m + i + j) * g.coeff i) * f.coeff j))
      (fun i j hij => by
        rw [hNe (m + i + j) (by omega), zero_mul, β.iterate_map_zero, zero_mul,
          β.iterate_map_zero]), hR]
    exact Finset.sum_comm
  smul_zero x := by
    ext m
    change (rightAct (0 : SkewInversePoly K α β) x.unop).coeff m = 0
    rw [coeff_rightAct (N := 0) x.unop (fun i _ => rfl)]
    exact Finset.sum_eq_zero fun d _ => by
      rw [coeff_zero, zero_mul, β.iterate_map_zero]
  smul_add x e₁ e₂ := by
    ext m
    change (rightAct (e₁ + e₂) x.unop).coeff m
      = (rightAct e₁ x.unop).coeff m + (rightAct e₂ x.unop).coeff m
    have h₁ : ∀ i, e₁.bound + e₂.bound < i → e₁.coeff i = 0 := fun i hi =>
      coeff_eq_zero_of_bound_lt (by omega)
    have h₂ : ∀ i, e₁.bound + e₂.bound < i → e₂.coeff i = 0 := fun i hi =>
      coeff_eq_zero_of_bound_lt (by omega)
    rw [coeff_rightAct x.unop (fun i hi => by rw [coeff_add, h₁ i hi, h₂ i hi, add_zero]),
      coeff_rightAct x.unop h₁, coeff_rightAct x.unop h₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by
      rw [coeff_add, add_mul, β.iterate_map_add]
  add_smul x y e := by
    ext m
    change (rightAct e (x.unop + y.unop)).coeff m
      = (rightAct e x.unop).coeff m + (rightAct e y.unop).coeff m
    have hNe : ∀ i, e.bound < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
    rw [coeff_rightAct _ hNe, coeff_rightAct _ hNe, coeff_rightAct _ hNe,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LeftSkewPowerSeries.coeff_add, mul_add, β.iterate_map_add]
  zero_smul e := by
    ext m
    change (rightAct e (0 : LeftSkewPowerSeries K α)).coeff m = 0
    rw [coeff_rightAct 0 (fun i hi => coeff_eq_zero_of_bound_lt hi)]
    exact Finset.sum_eq_zero fun d _ => by
      rw [LeftSkewPowerSeries.coeff_zero, mul_zero, β.iterate_map_zero]

/-- The two actions commute, i.e. (4) and (5) really make `E` an `S`-**bimodule**
(Dischinger–Müller p. 1225, the sentence after (6)).  Note that they do *not* agree, so `E` is not
a central bimodule: `IsCentralScalar` fails, which is why `RING_000115` is noncommutative. -/
instance : SMulCommClass (LeftSkewPowerSeries K α) (LeftSkewPowerSeries K α)ᵐᵒᵖ
    (SkewInversePoly K α β) where
  smul_comm f x e := by
    ext m
    set g := x.unop with hg
    set N := e.bound with hNdef
    have hNe : ∀ i, N < i → e.coeff i = 0 := fun i hi => coeff_eq_zero_of_bound_lt hi
    have hNeg : ∀ i, N < i → (rightAct e g).coeff i = 0 := fun i hi =>
      coeff_rightAct_eq_zero g hNe hi
    have hNfe : ∀ i, N < i → (leftAct f e).coeff i = 0 := fun i hi =>
      coeff_leftAct_eq_zero f hNe hi
    change (leftAct f (rightAct e g)).coeff m = (rightAct (leftAct f e) g).coeff m
    have hL : (leftAct f (rightAct e g)).coeff m
        = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (⇑α)^[m] (f.coeff i) * (⇑β)^[j] (e.coeff (m + i + j) * g.coeff j) := by
      rw [coeff_leftAct f hNeg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_rightAct g hNe, Finset.mul_sum]
    have hR : (rightAct (leftAct f e) g).coeff m
        = ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
            (⇑α)^[m] (f.coeff i) * (⇑β)^[j] (e.coeff (m + i + j) * g.coeff j) := by
      rw [coeff_rightAct g hNfe]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_leftAct f hNe, Finset.sum_mul, β.iterate_map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, add_right_comm, mul_comm ((⇑α)^[m + j] (f.coeff i)),
        add_comm m j, Function.iterate_add_apply, β.iterate_map_mul_alpha, mul_comm]
    rw [hL, hR]
    exact Finset.sum_comm

@[simp] theorem smul_def (f : LeftSkewPowerSeries K α) (e : SkewInversePoly K α β) :
    f • e = leftAct f e := rfl

@[simp] theorem op_smul_def (f : LeftSkewPowerSeries K α) (e : SkewInversePoly K α β) :
    (MulOpposite.op f) • e = rightAct e f := rfl

end SkewInversePoly

end DartLean
