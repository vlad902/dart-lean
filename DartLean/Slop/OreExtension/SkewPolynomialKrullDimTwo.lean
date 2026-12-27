module

public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.OreExtension.SkewPolynomialConstantCoeff
public import DartLean.Slop.OreExtension.SkewPolynomialLeftNoetherian
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.PID
public import DartLean.Slop.OreExtension.SkewPolynomialRightACCP

@[expose] public section

namespace DartLean

/-! # Classical Krull dimension `2` for `O[Y; α]` over a PID `O` with `α(c) ~ c`

Let `O` be a commutative principal ideal domain which is not a field, and `α` an injective
endomorphism of `O` such that

* `α(c)` and `c` are associates (`c ∈ O·α(c)` and `α(c) ∈ O·c` for every `c`), and
* some `x ∈ O` has pairwise distinct iterates `x, α(x), α²(x), …`.

Then the skew polynomial ring `R = O[Y; α]` has **classical Krull dimension `2`**
(`ringClassicalKrullDim_eq_two`).  This is the shape of Bergman's ring `RING_000073`, with
`O = ⋂_{n ∈ S} ℚ[X]_{(Φₙ)}`, `α(r(X)) = r(X²)`, `x = X`.

**Lower bound.**  `0 ⊊ ker(R → O) ⊊ ker(R → O/𝔪)` for a nonzero maximal ideal `𝔪` of `O`; the maps
are "constant coefficient", and their targets are domains.

**Upper bound.**  For a prime `P` write `I(P) = {c ∈ O : c ∈ P}`.
1. `I(P)` is a prime of `O`: `a·(eYⁿ)·b = e·w·(ab)·Yⁿ` as `αⁿ(b) = w·b`.
2. If `P ≠ 0` and `Y ∉ P` then `I(P) ≠ 0`: for `f ∈ P` of minimal degree `n`,
   `αⁿ(x)·f − f·x ∈ P` has smaller degree, so vanishes, which forces `f = d·Yⁿ`; then
   `d·R·Yⁿ ⊆ P` (as `d ∈ O·αʲ(d)`), so `d ∈ P` or `Yⁿ ∈ P`, and `Yⁿ ∈ P` forces `Y ∈ P`.
3. If `P` contains a nonzero constant `c` and an element `g` with leading coefficient `1`,
   then `R/P` is a finitely generated `O/(c)`-module (left division by `g`), hence Artinian.
4. Given primes `P₁ ⊊ P₂ ⊊ P₃` with `P₁ ≠ 0`, `P₂` satisfies 3 (if `Y ∉ P₂`, then `I(P₁) = I(P₂)`
   is maximal and an element of `P₂ ∖ P₁` of minimal degree has a unit leading coefficient mod
   `I(P₂)`), so `R/P₂` is Artinian and `P₂` is maximal among proper ideals — contradiction. -/

namespace SkewKrullTwo

open TwoSidedIdeal

section General

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem eq_sum_monomial (f : SkewPolynomial R) :
    f = ∑ n ∈ f.support, SkewPolynomial.monomial n (f.coeff n) := by
  conv_lhs => rw [← SkewPolynomial.sum_monomial f]
  rw [SkewPolynomial.sum_def]

/-- A skew polynomial all of whose monomials lie in `P` lies in `P`. -/
theorem mem_of_monomial_mem {P : TwoSidedIdeal (SkewPolynomial R)} {f : SkewPolynomial R}
    (h : ∀ n, SkewPolynomial.monomial n (f.coeff n) ∈ P) : f ∈ P := by
  rw [eq_sum_monomial f]
  exact sum_mem fun n _ => h n

/-- To check `a·r·b ∈ P` for all `r` it suffices to check monomials. -/
theorem forall_mul_mem_of_monomial {P : TwoSidedIdeal (SkewPolynomial R)} {a b : SkewPolynomial R}
    (h : ∀ n d, a * SkewPolynomial.monomial n d * b ∈ P) (r : SkewPolynomial R) :
    a * r * b ∈ P := by
  rw [eq_sum_monomial r, Finset.mul_sum, Finset.sum_mul]
  exact sum_mem fun n _ => h n _

theorem C_mul_X_pow (c : R) (n : ℕ) :
    SkewPolynomial.C c * (SkewPolynomial.X : SkewPolynomial R) ^ n
      = SkewPolynomial.monomial n c := by
  rw [← SkewPolynomial.monomial_one_right_eq_X_pow, ← SkewPolynomial.CRingHom_eq_C,
    SkewPolynomial.CRingHom_eq_C, SkewPolynomial.C_mul_monomial, mul_one]

theorem coeff_X_pow (n m : ℕ) :
    SkewPolynomial.coeff ((SkewPolynomial.X : SkewPolynomial R) ^ n) m
      = if n = m then 1 else 0 := by
  rw [← SkewPolynomial.monomial_one_right_eq_X_pow, SkewPolynomial.coeff_monomial]
  by_cases h : n = m
  · rw [h]
  · simp [h, Ne.symm h]

/-- `⊥` is prime in a ring without zero divisors. -/
theorem isPrimeIdeal_bot {A : Type*} [Ring A] [Nontrivial A] [NoZeroDivisors A] :
    IsPrimeIdeal (⊥ : TwoSidedIdeal A) := by
  refine ⟨bot_ne_top, fun a b hab => ?_⟩
  have h := hab 1
  rw [mul_one, TwoSidedIdeal.mem_bot] at h
  simpa [TwoSidedIdeal.mem_bot] using mul_eq_zero.mp h

/-- Two strict inclusions of primes give `dim ≥ 2`. -/
theorem two_le_ringClassicalKrullDim_of_lt {A : Type*} [Ring A] {Q₀ Q₁ Q₂ : TwoSidedIdeal A}
    (h₀ : IsPrimeIdeal Q₀) (h₁ : IsPrimeIdeal Q₁) (h₂ : IsPrimeIdeal Q₂) (h01 : Q₀ < Q₁)
    (h12 : Q₁ < Q₂) : 2 ≤ ringClassicalKrullDim A := by
  let a : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨Q₀, h₀⟩
  let b : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨Q₁, h₁⟩
  let c : {P : TwoSidedIdeal A // IsPrimeIdeal P} := ⟨Q₂, h₂⟩
  have hab : Order.height a + 1 ≤ Order.height b := Order.height_add_one_le (Subtype.mk_lt_mk.mpr h01)
  have hbc : Order.height b + 1 ≤ Order.height c := Order.height_add_one_le (Subtype.mk_lt_mk.mpr h12)
  have h2 : (2 : ℕ∞) ≤ Order.height c := by
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ Order.height a + 1 + 1 := by gcongr; exact zero_le
      _ ≤ Order.height b + 1 := by gcongr
      _ ≤ Order.height c := hbc
  refine le_trans ?_ (Order.height_le_krullDim c)
  exact WithBot.coe_le_coe.mpr h2

end General

section Main

variable {O : Type*} [CommRing O] [MulSemiringAction (Multiplicative ℕ) O]

local notation "α" => (SkewPolynomial.φ : O →+* O)

/-- The constants lying in a two-sided ideal of `O[Y; α]`. -/
noncomputable def constIdeal (P : TwoSidedIdeal (SkewPolynomial O)) : Ideal O :=
  Ideal.comap SkewPolynomial.CRingHom P.asIdeal

theorem mem_constIdeal {P : TwoSidedIdeal (SkewPolynomial O)} {c : O} :
    c ∈ constIdeal P ↔ SkewPolynomial.C c ∈ P := by
  rw [constIdeal, Ideal.mem_comap, TwoSidedIdeal.mem_asIdeal, SkewPolynomial.CRingHom_eq_C]

theorem monomial_mem_of_mem_constIdeal {P : TwoSidedIdeal (SkewPolynomial O)} {c : O}
    (hc : c ∈ constIdeal P) (n : ℕ) : SkewPolynomial.monomial n c ∈ P := by
  rw [← C_mul_X_pow]
  exact P.mul_mem_right _ _ (mem_constIdeal.mp hc)

/-- **Step 1.** The constants of a prime form a prime of `O`. -/
theorem constIdeal_isPrime (hw : ∀ c : O, ∃ w, α c = w * c) {P : TwoSidedIdeal (SkewPolynomial O)}
    (hP : IsPrimeIdeal P) : (constIdeal P).IsPrime := by
  refine ⟨fun h => hP.1 ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : O) ∈ constIdeal P := h ▸ Submodule.mem_top
    rw [mem_constIdeal, SkewPolynomial.C_1] at h1
    exact (one_mem_iff P).mp h1
  · rw [mem_constIdeal] at hab
    rw [mem_constIdeal, mem_constIdeal]
    refine hP.2 _ _ (forall_mul_mem_of_monomial fun n d => ?_)
    obtain ⟨w, hw'⟩ := DartLean.SkewRightACCP.exists_iterate_eq_mul hw n b
    have : SkewPolynomial.C a * SkewPolynomial.monomial n d * SkewPolynomial.C b
        = SkewPolynomial.C (d * w) * SkewPolynomial.C (a * b) * SkewPolynomial.X ^ n := by
      rw [← SkewPolynomial.C_mul, C_mul_X_pow, mul_assoc, SkewPolynomial.monomial_mul_C,
        SkewPolynomial.C_mul_monomial, hw']
      congr 1
      ring
    rw [this]
    exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hab)

/-- In a prime, `Yᵏ⁺¹ ∈ P` forces `Y ∈ P`. -/
theorem X_mem_of_X_pow_mem {P : TwoSidedIdeal (SkewPolynomial O)} (hP : IsPrimeIdeal P) :
    ∀ k : ℕ, SkewPolynomial.X ^ (k + 1) ∈ P → SkewPolynomial.X ∈ P
  | 0, h => by simpa using h
  | k + 1, h => by
    refine (hP.2 _ _ (forall_mul_mem_of_monomial fun j e => ?_)).elim id
      (X_mem_of_X_pow_mem hP k)
    have : SkewPolynomial.X * SkewPolynomial.monomial j e * SkewPolynomial.X ^ (k + 1)
        = SkewPolynomial.C (α e) * SkewPolynomial.X ^ j * SkewPolynomial.X ^ (k + 1 + 1) := by
      rw [← SkewPolynomial.monomial_one_one_eq_X, SkewPolynomial.monomial_mul_monomial,
        SkewPolynomial.monomial_one_one_eq_X, mul_assoc, ← pow_add, C_mul_X_pow,
        SkewPolynomial.monomial_mul_X_pow, show 1 + j + (k + 1) = j + (k + 1 + 1) by omega]
      simp
    rw [this]
    exact P.mul_mem_left _ _ h

/-- **Step 2.** A nonzero prime not containing `Y` contains a nonzero constant. -/
theorem constIdeal_ne_bot [IsDomain O] (hu : ∀ c : O, ∃ u, c = u * α c)
    (hx : ∃ x : O, ∀ i n, i < n → (⇑α)^[i] x ≠ (⇑α)^[n] x)
    {P : TwoSidedIdeal (SkewPolynomial O)} (hP : IsPrimeIdeal P) (hP0 : P ≠ ⊥)
    (hY : SkewPolynomial.X ∉ P) : constIdeal P ≠ ⊥ := by
  classical
  obtain ⟨x, hx⟩ := hx
  have hex : ∃ n, ∃ f ∈ P, f ≠ 0 ∧ SkewPolynomial.natDegree f = n := by
    obtain ⟨f, hf, hf0⟩ : ∃ f ∈ P, f ≠ 0 := by
      by_contra! h
      exact hP0 (TwoSidedIdeal.ext fun f => ⟨fun hf => (TwoSidedIdeal.mem_bot _).mpr (h f hf),
        fun hf => by rw [(TwoSidedIdeal.mem_bot _).mp hf]; exact P.zero_mem⟩)
    exact ⟨_, f, hf, hf0, rfl⟩
  obtain ⟨f, hfP, hf0, hfn⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  set g := SkewPolynomial.C ((⇑α)^[n] x) * f - f * SkewPolynomial.C x with hg
  have hgP : g ∈ P := P.sub_mem (P.mul_mem_left _ _ hfP) (P.mul_mem_right _ _ hfP)
  have hgc : ∀ i, g.coeff i = f.coeff i * ((⇑α)^[n] x - (⇑α)^[i] x) := by
    intro i
    rw [hg, SkewPolynomial.coeff_sub, SkewPolynomial.coeff_C_mul, DartLean.SkewPolynomial.coeff_mul_C]
    ring
  have hg0 : g = 0 := by
    by_contra hg0
    have h1 : SkewPolynomial.natDegree g < n :=
      SkewPolynomial.natDegree_lt_of_forall_coeff_eq_zero hg0 fun m hm => by
        rw [hgc]
        rcases hm.eq_or_lt with rfl | hm
        · rw [sub_self, mul_zero]
        · rw [SkewPolynomial.coeff_eq_zero_of_natDegree_lt (hfn ▸ hm), zero_mul]
    exact Nat.find_min hex h1 ⟨g, hgP, hg0, rfl⟩
  have hlow : ∀ i, i < n → f.coeff i = 0 := fun i hi => by
    have := hgc i
    rw [hg0, SkewPolynomial.coeff_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (sub_ne_zero.mpr (hx i n hi).symm)
  set d := f.coeff n with hd
  have hd0 : d ≠ 0 := by
    rw [hd, ← hfn]
    exact SkewPolynomial.leadingCoeff_ne_zero hf0
  have hfm : f = SkewPolynomial.monomial n d := by
    refine SkewPolynomial.ext_iff.mpr fun i => ?_
    rw [SkewPolynomial.coeff_monomial]
    rcases lt_trichotomy i n with h | rfl | h
    · rw [hlow i h, ite_eq_right (by omega)]
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (by omega), SkewPolynomial.coeff_eq_zero_of_natDegree_lt (hfn ▸ h)]
  have key : ∀ r, SkewPolynomial.C d * r * SkewPolynomial.X ^ n ∈ P := by
    refine forall_mul_mem_of_monomial fun j e => ?_
    obtain ⟨u, hu'⟩ := SkewLeftNoetherian.exists_eq_mul_iterate hu j d
    have hXf : SkewPolynomial.X ^ j * f ∈ P := P.mul_mem_left _ _ hfP
    have : SkewPolynomial.C d * SkewPolynomial.monomial j e * SkewPolynomial.X ^ n
        = SkewPolynomial.C (e * u) * (SkewPolynomial.X ^ j * f) := by
      rw [hfm, SkewPolynomial.X_pow_mul_monomial, SkewPolynomial.C_mul_monomial,
        SkewPolynomial.C_mul_monomial, SkewPolynomial.monomial_mul_X_pow, mul_assoc, ← hu',
        add_comm n j, mul_comm d e]
    rw [this]
    exact P.mul_mem_left _ _ hXf
  rcases hP.2 _ _ key with h | h
  · intro hbot
    have : d ∈ constIdeal P := mem_constIdeal.mpr h
    rw [hbot, Ideal.mem_bot] at this
    exact hd0 this
  · rcases hk : n with _ | k
    · rw [hk, pow_zero] at h
      exact absurd ((one_mem_iff P).mp h) hP.1
    · rw [hk] at h
      exact absurd (X_mem_of_X_pow_mem hP k h) hY

/-- Left division by an element `g ∈ P` with top coefficient `1` in degree `m`: every element
is congruent mod `P` to one of degree `< m`. -/
theorem exists_reduce {P : TwoSidedIdeal (SkewPolynomial O)} {g : SkewPolynomial O} {m : ℕ}
    (hgP : g ∈ P) (hgm : g.coeff m = 1) (hgt : ∀ i, m < i → g.coeff i = 0)
    (f : SkewPolynomial O) : ∃ r, f - r ∈ P ∧ ∀ i, m ≤ i → r.coeff i = 0 := by
  induction hk : SkewPolynomial.natDegree f using Nat.strong_induction_on generalizing f with
  | _ k ih =>
  by_cases hfk : k < m
  · exact ⟨f, by rw [sub_self]; exact P.zero_mem, fun i hi =>
      SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  push Not at hfk
  set f' := f - SkewPolynomial.monomial (k - m) (f.coeff k) * g with hf'
  have hmP : SkewPolynomial.monomial (k - m) (f.coeff k) * g ∈ P := P.mul_mem_left _ _ hgP
  have hf'c : ∀ i, k ≤ i → f'.coeff i = 0 := by
    intro i hi
    rw [hf', SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial_mul, ite_eq_left (by omega)]
    rcases hi.eq_or_lt with rfl | hi
    · rw [show k - (k - m) = m by omega, hgm, iterate_map_one, mul_one, sub_self]
    · rw [SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega), hgt _ (by omega),
        iterate_map_zero, mul_zero, sub_zero]
  by_cases hf'0 : f' = 0
  · refine ⟨0, ?_, fun i _ => SkewPolynomial.coeff_zero i⟩
    rw [hf', sub_eq_zero] at hf'0
    rw [sub_zero, hf'0]
    exact hmP
  · obtain ⟨r, hr, hri⟩ := ih _ (by
      have := SkewPolynomial.natDegree_lt_of_forall_coeff_eq_zero hf'0 hf'c
      omega) f' rfl
    refine ⟨r, ?_, hri⟩
    have : f - r = (f' - r) + SkewPolynomial.monomial (k - m) (f.coeff k) * g := by
      rw [hf']; abel
    rw [this]
    exact P.add_mem hr hmP

/-- **Step 3.** If `P` contains a nonzero constant `c` and an element with top coefficient `1`,
then `O[Y; α] ⧸ P` is left Artinian: it is a quotient of `(O ⧸ (c))ᵐ`, and `O ⧸ (c)` has finite
length (`O` is a one-dimensional Noetherian domain). -/
theorem isArtinianRing_quotient [IsDomain O] [IsPrincipalIdealRing O] {P : TwoSidedIdeal (SkewPolynomial O)}
    {c : O} (hc : c ≠ 0) (hcP : SkewPolynomial.C c ∈ P) {g : SkewPolynomial O} {m : ℕ}
    (hgP : g ∈ P) (hgm : g.coeff m = 1) (hgt : ∀ i, m < i → g.coeff i = 0) :
    IsArtinianRing (SkewPolynomial O ⧸ P.asIdeal) := by
  classical
  let π : SkewPolynomial O →ₗ[O] SkewPolynomial O ⧸ P.asIdeal :=
    (Submodule.mkQ P.asIdeal).restrictScalars O
  let ψ : ℕ → (O →ₗ[O] SkewPolynomial O ⧸ P.asIdeal) := fun i => π ∘ₗ SkewPolynomial.monomial i
  have hψ : ∀ i, Ideal.span {c} ≤ LinearMap.ker (ψ i) := fun i => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    simp only [ψ, π, LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, TwoSidedIdeal.mem_asIdeal]
    rw [← C_mul_X_pow]
    exact P.mul_mem_right _ _ hcP
  let Φ : (Fin m → O ⧸ Ideal.span {c}) →ₗ[O] SkewPolynomial O ⧸ P.asIdeal :=
    ∑ i : Fin m, ((Ideal.span {c}).liftQ (ψ i) (hψ i)) ∘ₗ LinearMap.proj i
  have hΦ : Function.Surjective Φ := by
    intro y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨r, hr, hri⟩ := exists_reduce hgP hgm hgt f
    refine ⟨fun i => Submodule.Quotient.mk (r.coeff i), ?_⟩
    have hr' : r = ∑ i : Fin m, SkewPolynomial.monomial i (r.coeff i) := by
      refine SkewPolynomial.ext_iff.mpr fun n => ?_
      rw [SkewPolynomial.coeff_finset_sum]
      simp only [SkewPolynomial.coeff_monomial]
      rw [Fin.sum_univ_eq_sum_range (fun j => if n = j then r.coeff j else 0) m,
        Finset.sum_ite_eq (Finset.range m) n (fun j => r.coeff j)]
      split_ifs with h
      · rfl
      · exact hri n (by simpa using h)
    have : Φ (fun i => Submodule.Quotient.mk (r.coeff i))
        = ∑ i : Fin m, π (SkewPolynomial.monomial i (r.coeff i)) := by
      simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply]
      exact Finset.sum_congr rfl fun i _ => Submodule.liftQ_apply _ _ _
    rw [this, ← map_sum, ← hr']
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [← neg_sub, TwoSidedIdeal.mem_asIdeal]
    exact P.neg_mem hr
  have : IsArtinian O (O ⧸ Ideal.span {c}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (isFiniteLength_quotient_span_singleton O (mem_nonZeroDivisors_of_ne_zero hc))).2
  have : IsArtinian O (SkewPolynomial O ⧸ P.asIdeal) := isArtinian_of_surjective _ Φ hΦ
  have : IsArtinian (SkewPolynomial O) (SkewPolynomial O ⧸ P.asIdeal) :=
    isArtinian_of_tower O inferInstance
  exact isArtinian_of_tower (SkewPolynomial O) inferInstance

/-- **Step 4.** Given `P₁ ⊊ P₂` with `I(P₂)` maximal and `I(P₂) ⊆ I(P₁)`, `P₂` contains an
element with top coefficient `1`. -/
theorem exists_monic_mem {P₁ P₂ : TwoSidedIdeal (SkewPolynomial O)} (hle : P₁ ≤ P₂)
    (hne : ¬ P₂ ≤ P₁) (hmax : (constIdeal P₂).IsMaximal) (hsub : constIdeal P₂ ≤ constIdeal P₁) :
    ∃ g ∈ P₂, ∃ m, g.coeff m = 1 ∧ ∀ i, m < i → g.coeff i = 0 := by
  classical
  have hex : ∃ k, ∃ f ∈ P₂, f ∉ P₁ ∧ SkewPolynomial.natDegree f = k := by
    obtain ⟨f, hf2, hf1⟩ := Set.not_subset.mp hne
    exact ⟨_, f, hf2, hf1, rfl⟩
  obtain ⟨f, hf2, hf1, hfk⟩ := Nat.find_spec hex
  set k := Nat.find hex with hk
  have hdI : f.coeff k ∉ constIdeal P₂ := by
    intro hdm
    have hm1 : SkewPolynomial.monomial k (f.coeff k) ∈ P₁ :=
      monomial_mem_of_mem_constIdeal (hsub hdm) k
    set f' := f - SkewPolynomial.monomial k (f.coeff k) with hf'
    have h1 : f' ∉ P₁ := fun h => hf1 (by simpa [hf'] using P₁.add_mem h hm1)
    have h2 : f' ∈ P₂ := P₂.sub_mem hf2 (hle hm1)
    have hf'0 : f' ≠ 0 := fun h => h1 (h ▸ P₁.zero_mem)
    have hlt : SkewPolynomial.natDegree f' < k :=
      SkewPolynomial.natDegree_lt_of_forall_coeff_eq_zero hf'0 fun i hi => by
        rw [hf', SkewPolynomial.coeff_sub, SkewPolynomial.coeff_monomial]
        rcases hi.eq_or_lt with rfl | hi
        · rw [ite_eq_left rfl, sub_self]
        · rw [ite_eq_right (by omega), SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    exact Nat.find_min hex hlt ⟨f', h2, h1, rfl⟩
  obtain ⟨e, i, hi, hei⟩ := hmax.exists_inv hdI
  refine ⟨SkewPolynomial.C e * f - SkewPolynomial.monomial k (e * f.coeff k - 1),
    P₂.sub_mem (P₂.mul_mem_left _ _ hf2) (monomial_mem_of_mem_constIdeal ?_ k), k, ?_,
    fun j hj => ?_⟩
  · have : e * f.coeff k - 1 = -i := by linear_combination hei
    rw [this]
    exact neg_mem hi
  · rw [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_C_mul, SkewPolynomial.coeff_monomial,
      ite_eq_left rfl]
    ring
  · rw [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_C_mul, SkewPolynomial.coeff_monomial,
      ite_eq_right (by omega), SkewPolynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero,
      sub_zero]

variable [IsDomain O] [IsPrincipalIdealRing O]

/-- **No chain of primes of length `3`.** -/
theorem not_chain (hu : ∀ c : O, ∃ u, c = u * α c) (hw : ∀ c : O, ∃ w, α c = w * c)
    (hx : ∃ x : O, ∀ i n, i < n → (⇑α)^[i] x ≠ (⇑α)^[n] x)
    {P₀ P₁ P₂ P₃ : TwoSidedIdeal (SkewPolynomial O)} (h₁ : IsPrimeIdeal P₁)
    (h₂ : IsPrimeIdeal P₂) (h₃ : IsPrimeIdeal P₃) (h01 : P₀ < P₁) (h12 : P₁ < P₂)
    (h23 : P₂ < P₃) : False := by
  have hP1 : P₁ ≠ ⊥ := ne_bot_of_gt h01
  obtain ⟨c, hc0, hcP⟩ : ∃ c : O, c ≠ 0 ∧ SkewPolynomial.C c ∈ P₂ := by
    by_cases hY1 : SkewPolynomial.X ∈ P₁
    · obtain ⟨f, hf2, hf1⟩ := exists_mem_notMem_of_lt h12
      have hr : f - SkewPolynomial.C (f.coeff 0) ∈ P₁ := mem_of_monomial_mem fun n => by
        rw [SkewPolynomial.coeff_sub, SkewPolynomial.coeff_C]
        rcases n with _ | n
        · rw [ite_eq_left rfl, sub_self, SkewPolynomial.monomial_zero_right]
          exact P₁.zero_mem
        · rw [ite_eq_right (Nat.succ_ne_zero n), sub_zero, ← C_mul_X_pow, pow_succ]
          exact P₁.mul_mem_left _ _ (P₁.mul_mem_left _ _ hY1)
      refine ⟨f.coeff 0, fun h0 => hf1 ?_, ?_⟩
      · rw [h0, SkewPolynomial.C_0, sub_zero] at hr
        exact hr
      · have := P₂.sub_mem hf2 (h12.le hr)
        rwa [sub_sub_cancel] at this
    · obtain ⟨c, hc, hc0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (constIdeal_ne_bot hu hx h₁ hP1 hY1)
      exact ⟨c, hc0, h12.le (mem_constIdeal.mp hc)⟩
  obtain ⟨g, hgP, m, hgm, hgt⟩ :
      ∃ g ∈ P₂, ∃ m, g.coeff m = 1 ∧ ∀ i, m < i → g.coeff i = 0 := by
    by_cases hY2 : SkewPolynomial.X ∈ P₂
    · exact ⟨_, hY2, 1, by simp [SkewPolynomial.coeff_X],
        fun i hi => SkewPolynomial.coeff_X_of_ne_one (by omega)⟩
    · have hY1 : SkewPolynomial.X ∉ P₁ := fun h => hY2 (h12.le h)
      have hI2 := constIdeal_isPrime hw h₂
      have hmax1 : (constIdeal P₁).IsMaximal :=
        (constIdeal_isPrime hw h₁).isMaximal (constIdeal_ne_bot hu hx h₁ hP1 hY1)
      have hle : constIdeal P₁ ≤ constIdeal P₂ := fun c hc =>
        mem_constIdeal.mpr (h12.le (mem_constIdeal.mp hc))
      have heq : constIdeal P₁ = constIdeal P₂ := hmax1.eq_of_le hI2.ne_top hle
      exact exists_monic_mem h12.le (not_le_of_gt h12) (heq ▸ hmax1) heq.ge
  have := isArtinianRing_quotient hc0 hcP hgP hgm hgt
  exact (not_le_of_gt h23) (le_of_isPrimeIdeal_of_isArtinianRing_quotient h₂ h₃.1 h23.le)

/-- **`O[Y; α]` has classical Krull dimension `2`** for a principal ideal domain `O` that is not a
field, with `α` injective, `α(c)` associate to `c` for all `c`, and some `x` with pairwise
distinct iterates `αⁱ(x)`. -/
theorem ringClassicalKrullDim_eq_two (hinj : Function.Injective α)
    (hu : ∀ c : O, ∃ u, c = u * α c) (hw : ∀ c : O, ∃ w, α c = w * c)
    (hx : ∃ x : O, ∀ i n, i < n → (⇑α)^[i] x ≠ (⇑α)^[n] x) {t : O} (ht0 : t ≠ 0)
    (ht : ¬ IsUnit t) : ringClassicalKrullDim (SkewPolynomial O) = 2 := by
  have := SkewPolynomial.isDomain_of_injective hinj
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    by_contra hlt
    have h3 : 3 ≤ p.length := by
      by_contra h
      exact hlt (by exact_mod_cast (show p.length ≤ 2 by omega))
    have hs : ∀ i j (hi : i ≤ p.length) (hj : j ≤ p.length), i < j →
        (p ⟨i, by omega⟩).val < (p ⟨j, by omega⟩).val := fun i j hi hj hij =>
      p.strictMono (Fin.mk_lt_mk.mpr hij)
    exact not_chain hu hw hx (p _).property (p _).property (p _).property (hs 0 1 (by omega) (by omega) (by omega))
      (hs 1 2 (by omega) (by omega) (by omega)) (hs 2 3 (by omega) (by omega) (by omega))
  · obtain ⟨𝔪, h𝔪, ht𝔪⟩ := Ideal.exists_le_maximal (Ideal.span {t})
      (fun h => ht (Ideal.span_singleton_eq_top.mp h))
    have htm : t ∈ 𝔪 := ht𝔪 (Ideal.mem_span_singleton_self t)
    have := h𝔪.isPrime
    let κ : SkewPolynomial O →+* O := SkewPolynomial.constantCoeffHom
    have hκ : Function.Surjective κ := fun a =>
      ⟨SkewPolynomial.C a, by simp [κ, SkewPolynomial.coeff_C]⟩
    let κ' : SkewPolynomial O →+* O ⧸ 𝔪 := (Ideal.Quotient.mk 𝔪).comp κ
    have hκ' : Function.Surjective κ' := Ideal.Quotient.mk_surjective.comp hκ
    have hQ1 := isPrimeIdeal_comap_of_surjective κ hκ (isPrimeIdeal_bot (A := O))
    have hQ2 := isPrimeIdeal_comap_of_surjective κ' hκ' (isPrimeIdeal_bot (A := O ⧸ 𝔪))
    refine two_le_ringClassicalKrullDim_of_lt isPrimeIdeal_bot hQ1 hQ2 ?_ ?_
    · refine lt_of_le_not_ge bot_le fun h => SkewPolynomial.X_ne_zero
        ((TwoSidedIdeal.mem_bot _).mp (h ?_))
      rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
      simp [κ, SkewPolynomial.coeff_X]
    · refine lt_of_le_not_ge (fun f hf => ?_) fun h => ht0 ?_
      · rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at hf ⊢
        simp only [κ', RingHom.comp_apply, hf, map_zero]
      · have h1 : SkewPolynomial.C t ∈ (⊥ : TwoSidedIdeal (O ⧸ 𝔪)).comap κ' := by
          rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
          simp [κ', κ, SkewPolynomial.coeff_C, Ideal.Quotient.eq_zero_iff_mem.mpr htm]
        have := h h1
        rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at this
        simpa [κ, SkewPolynomial.coeff_C] using this

end Main

end SkewKrullTwo

end DartLean
