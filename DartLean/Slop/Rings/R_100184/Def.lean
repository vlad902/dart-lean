module

public import DartLean.Slop.PowerSeries.SkewPowerSeries
public import DartLean.Slop.PowerSeries.SkewPowerSeriesMulC
public import Mathlib.Basic.Complex.Basic
public import DartLean.RingProperties.P_68.Def
public import DartLean.Slop.RingProperties.P_67.Meta

@[expose] public section

/-! # A Bézout domain whose centre is not Bézout (Cohn's `A + x K[[x; σ]]`)

P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, CUP 2006, Prop. 6.3.1
(p. 351) and Thm. 6.3.7 (p. 354): for a commutative Bézout domain `A` with field of fractions
`K` and an automorphism `σ` of `A`, the ring `A + x K[x; σ]` is a Bézout domain with centre
`A^σ`.  We use the power-series variant

  `R = A + x K[[x; σ]] = { f ∈ K[[x; σ]] : f₀ ∈ A }`

(coefficients on the right, `a x = x σ(a)`, `SkewPowerSeries`), with

* `A = ℂ[T, T⁻¹]` (a PID), `σ = ` complex conjugation of the coefficients composed with
  `T ↦ T⁻¹` (an involution);
* `A^σ ≅ ℝ[x, y]/(x² + y² − 1)` (`x = (T + T⁻¹)/2`, `y = (T − T⁻¹)/2i`), the real circle ring,
  which is **not** Bézout.  We never need the identification: we only show directly
  (`no_fixed_gcd`) that the two fixed elements `a₀ = T − 2 + T⁻¹` (`= 2(x − 1)`) and
  `b₀ = i(T − T⁻¹)` (`= −2y`) have no `σ`-fixed generator of `a₀A + b₀A`.  (In `A` that
  ideal is `(T − 1)`, and `σ(w(T − 1)) = w(T − 1)` has no unit solution `w = cTᵏ`, by parity.)

**Left Bézout** (`isBezout_R`).  For `f, g ∈ R` let `k` be the least index at which `f` or `g` has
a nonzero coefficient, and let `d ∈ K` generate the `A`-submodule `A fₖ + A gₖ ⊆ K` (`A` Bézout,
`K = Frac A`).  Then `h = xᵏ d ∈ R` (for `k = 0`, `d ∈ A`) and `Rf + Rg = Rh`: `f, g` are left
multiples of `h` by skew power series with constant term in `A` (`exists_mul_eq_left`), and `h`
is a left multiple (constant term `1`) of `σ⁻ᵏ(a) f + σ⁻ᵏ(b) g`, whose `k`-th coefficient is `d`.

**Centre.**  The constant-term map `R → K` restricted to `Z(R)` lands in `A^σ` (a central `z`
commutes with `x`), and every `c ∈ A^σ` is central.  A generator of `aa R' + bb R'` in `Z(R)`
would therefore give a `σ`-fixed generator of `a₀A + b₀A`, which `no_fixed_gcd` rules out.
So `Z(R)` is not Bézout — refuting `MP_10` for `P_68` (Bézout domain) and `P_15` (semifir). -/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace DartLean

namespace R_100184

/-! ### The coefficient ring `A = ℂ[T, T⁻¹]` and its involution -/

/-- `A = ℂ[T, T⁻¹]`. -/
abbrev A := LaurentPolynomial ℂ

/-- `ℂ[T, T⁻¹]` is a PID: every ideal is the extension of its contraction to the PID `ℂ[X]`. -/
instance : IsPrincipalIdealRing A := by
  constructor
  intro J
  have hmap := IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    (LaurentPolynomial ℂ) J
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (Ideal.under (Polynomial ℂ) J)
  refine ⟨algebraMap (Polynomial ℂ) (LaurentPolynomial ℂ) a, ?_⟩
  rw [← hmap, ha, Ideal.map_span, Set.image_singleton]

theorem T_one_mul_T_neg_one : (T 1 * T (-1) : A) = 1 := by rw [← T_add]; simp

/-- The unit `T⁻¹`. -/
noncomputable def tInv : Aˣ :=
  ⟨T (-1), T 1, by rw [← T_add]; simp, T_one_mul_T_neg_one⟩

theorem tInv_zpow (n : ℤ) : ((tInv ^ n : Aˣ) : A) = T (-n) := by
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change T (-(n : ℤ)) * T (-1) = T (-((n : ℤ) + 1))
    rw [← T_add]; congr 1; ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change T (-(-(n : ℤ))) * T 1 = T (-(-(n : ℤ) - 1))
    rw [← T_add]; congr 1; ring

/-- `σ`: conjugate the coefficients and send `T ↦ T⁻¹`. -/
noncomputable def σA : A →+* A :=
  eval₂ ((C : ℂ →+* A).comp (starRingEnd ℂ)) tInv

@[simp] theorem σA_C (r : ℂ) : σA (C r) = C ((starRingEnd ℂ) r) := by
  simp [σA]

@[simp] theorem σA_T (n : ℤ) : σA (T n) = T (-n) := by
  simp [σA, tInv_zpow]

theorem σA_σA (f : A) : σA (σA f) = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n a => simp

/-- `σ` as a ring automorphism (it is an involution). -/
noncomputable def σAe : A ≃+* A :=
  RingEquiv.ofRingHom σA σA (RingHom.ext σA_σA) (RingHom.ext σA_σA)

@[simp] theorem σAe_apply (f : A) : σAe f = σA f := rfl

/-! ### No `σ`-fixed gcd of `a₀ = T − 2 + T⁻¹` and `b₀ = i(T − T⁻¹)` -/

/-- `a₀ = T − 2 + T⁻¹ = 2(x − 1)` on the circle. -/
noncomputable def a₀ : A := T 1 - 2 + T (-1)

/-- `b₀ = i(T − T⁻¹) = −2y` on the circle. -/
noncomputable def b₀ : A := C Complex.I * (T 1 - T (-1))

theorem σA_a₀ : σA a₀ = a₀ := by
  simp only [a₀, map_add, map_sub, σA_T, map_ofNat, neg_neg]; ring

theorem σA_b₀ : σA b₀ = b₀ := by
  simp only [b₀, map_mul, map_sub, σA_T, σA_C, Complex.conj_I, neg_neg, map_neg]; ring

theorem T_one_sub_one_ne_zero : (T 1 - 1 : A) ≠ 0 := by
  intro h
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (2 : ℂ) (by norm_num))) h
  rw [map_sub, LaurentPolynomial.eval₂_T, map_one, map_zero] at this
  norm_num at this

/-- **Units of `ℂ[T, T⁻¹]` are monomials.** -/
theorem eq_C_mul_T_of_mul_eq_one {w w' : A} (h : w * w' = 1) : ∃ c : ℂ, ∃ k : ℤ, w = C c * T k := by
  obtain ⟨n, p, hp⟩ := exists_T_pow w
  obtain ⟨m, q, hq⟩ := exists_T_pow w'
  have hpq : p * q = Polynomial.X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
    calc w * T n * (w' * T m) = (w * w') * (T n * T m) := by ring
      _ = T ((n + m : ℕ) : ℤ) := by rw [h, one_mul, ← T_add]; push_cast; rfl
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp ⟨q, hpq.symm⟩
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨r, (i : ℤ) - n, ?_⟩
  have h1 : w * T n = C r * T i := by
    rw [← hp, ← hu, ← hr, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]; ring
  calc w = w * T n * T (-(n : ℤ)) := by rw [mul_assoc, ← T_add]; simp
    _ = C r * T ((i : ℤ) - n) := by rw [h1, mul_assoc, ← T_add]; rfl

/-- **The key parity obstruction.**  No `σ`-fixed `d ∈ A` divides both `a₀` and `b₀` while lying
in `a₀A + b₀A`. -/
theorem no_fixed_gcd (d u v : A) (hd : σA d = d) (ha : d ∣ a₀) (hb : d ∣ b₀)
    (huv : d = u * a₀ + v * b₀) : False := by
  have hts : (T 1 * T (-1) : A) = 1 := T_one_mul_T_neg_one
  have hI : C Complex.I * C Complex.I = (-1 : A) := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hh : 2 * C (1 / 2 : ℂ) = (1 : A) := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  -- `T − 1` divides `a₀`, `b₀`, and lies in `a₀A + b₀A`
  have ha₀ : a₀ = (T 1 - 1) * (1 - T (-1)) := by
    rw [a₀]; linear_combination hts
  have hb₀ : b₀ = (T 1 - 1) * (C Complex.I * (1 + T (-1))) := by
    rw [b₀]; linear_combination (-C Complex.I) * hts
  have htm : (T 1 - 1 : A) = (-(C (1 / 2 : ℂ)) * T 1) * a₀
      + (-(C (1 / 2 : ℂ)) * C Complex.I * T 1) * b₀ := by
    rw [a₀, b₀]
    linear_combination (1 - T 1) * hh + 2 * C (1 / 2 : ℂ) * hts +
      (C (1 / 2 : ℂ) * T 1 ^ 2 - C (1 / 2 : ℂ) * T 1 * T (-1)) * hI
  have hd1 : d ∣ T 1 - 1 := by
    rw [htm]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
  have h1d : T 1 - 1 ∣ d := by
    rw [huv, ha₀, hb₀]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨w, hw⟩ := h1d
  obtain ⟨w', hw'⟩ := hd1
  have hww : w * w' = 1 := by
    have : (T 1 - 1) * (w * w' - 1) = 0 := by
      linear_combination (-w') * hw - hw'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h T_one_sub_one_ne_zero
    · exact sub_eq_zero.mp h
  obtain ⟨c, k, rfl⟩ := eq_C_mul_T_of_mul_eq_one hww
  -- `σ` of `(T − 1) c Tᵏ` is `(T⁻¹ − 1) c̄ T⁻ᵏ`
  have hσ := hd
  rw [hw] at hσ
  simp only [map_mul, map_sub, map_one, σA_T, σA_C] at hσ
  have hsk : (T (-k - 1) : A) = T (-1) * T (-k) := by rw [← T_add]; congr 1; ring
  have h0 : (T 1 - 1) * (C c * T k + C ((starRingEnd ℂ) c) * T (-k - 1)) = (0 : A) := by
    rw [hsk]
    linear_combination (-1 : A) * hσ + (C ((starRingEnd ℂ) c) * T (-k)) * hts
  rcases mul_eq_zero.mp h0 with h | h
  · exact T_one_sub_one_ne_zero h
  have hc : c = 0 := by
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T] at h
    have := congrArg (fun f : A => f.coeff k) h
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_apply] at this
    simpa [show ¬(-k - 1 = k) by omega] using this
  subst hc
  have := congrArg (fun f : A => f.eval₂ (RingHom.id ℂ) 1) hww
  simp at this

/-! ### The fraction field `K = ℂ(T)` and the extended twist -/

/-- `K = Frac A = ℂ(T)`. -/
abbrev K := FractionRing A

/-- The involution `σ` extended to `K`. -/
noncomputable def σK : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv σAe

theorem σK_alg (a : A) : σK (algebraMap A K a) = algebraMap A K (σA a) := by
  simp [σK]

theorem σK_symm_alg (a : A) : σK.symm (algebraMap A K a) = algebraMap A K (σA a) := by
  rw [RingEquiv.symm_apply_eq, σK_alg, σA_σA]

/-- The twist of the skew power series ring, as a ring hom. -/
noncomputable abbrev tw : K →+* K := σK.toRingHom

theorem tw_iterate_mem (n : ℕ) {x : K} (hx : x ∈ (algebraMap A K).range) :
    (⇑tw)^[n] x ∈ (algebraMap A K).range := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, ha⟩ := ih
    exact ⟨σA a, by rw [← ha]; exact (σK_alg a).symm⟩

theorem symm_iterate_mem (n : ℕ) {x : K} (hx : x ∈ (algebraMap A K).range) :
    (⇑σK.symm)^[n] x ∈ (algebraMap A K).range := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, ha⟩ := ih
    exact ⟨σA a, by rw [← ha]; exact (σK_symm_alg a).symm⟩

/-- **`A` is Bézout, so finitely generated `A`-submodules of `K` are cyclic**: `Au + Av = Ad`. -/
theorem frac_gcd (u v : K) : ∃ d : K, ∃ a b p q : A,
    d = algebraMap A K a * u + algebraMap A K b * v ∧
      u = algebraMap A K p * d ∧ v = algebraMap A K q * d := by
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) u
  obtain ⟨q, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A) v
  have hs0 : algebraMap A K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have ht0 : algebraMap A K t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span {p * t, q * s})).principal
  have hgmem : g ∈ Ideal.span {p * t, q * s} := hg ▸ Submodule.mem_span_singleton_self g
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp hgmem
  have hP : p * t ∈ Submodule.span A {g} := hg ▸ Ideal.subset_span (by simp)
  have hQ : q * s ∈ Submodule.span A {g} := hg ▸ Ideal.subset_span (by simp)
  obtain ⟨p', hp'⟩ := Ideal.mem_span_singleton'.mp hP
  obtain ⟨q', hq'⟩ := Ideal.mem_span_singleton'.mp hQ
  have e1 := congrArg (algebraMap A K) hαβ
  have e2 := congrArg (algebraMap A K) hp'
  have e3 := congrArg (algebraMap A K) hq'
  simp only [map_add, map_mul] at e1 e2 e3
  refine ⟨algebraMap A K g / (algebraMap A K s * algebraMap A K t), α, β, p', q', ?_, ?_, ?_⟩
  · field_simp
    linear_combination -e1
  · rw [← mul_div_mul_right _ _ ht0, ← e2, mul_div_assoc]
  · rw [mul_comm (algebraMap A K s), ← mul_div_mul_right _ _ hs0, ← e3, mul_div_assoc]

/-! ### The ring `R = A + x K[[x; σ]]` -/

/-- `K[[x; σ]]`, coefficients on the right, `a x = x σ(a)`. -/
abbrev S := SkewPowerSeries K tw

instance : IsDomain S := SkewPowerSeries.isDomain_of_injective (σ := tw) σK.injective

/-- `R = { f ∈ K[[x; σ]] : f₀ ∈ A }`. -/
def Rsub : Subring S where
  carrier := {f | f.coeff 0 ∈ (algebraMap A K).range}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_zero_mul] at *
    exact mul_mem hf hg
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_one]
    exact one_mem _
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_add] at *
    exact add_mem hf hg
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_zero]
    exact zero_mem _
  neg_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq, SkewPowerSeries.coeff_neg] at *
    exact neg_mem hf

/-- **The witness ring** `R = A + x K[[x; σ]]`. -/
abbrev R := ↥Rsub

theorem mem_Rsub {f : S} : f ∈ Rsub ↔ f.coeff 0 ∈ (algebraMap A K).range := Iff.rfl

theorem C_mem {x : K} (hx : x ∈ (algebraMap A K).range) : SkewPowerSeries.C x ∈ Rsub := by
  rw [mem_Rsub]; simpa using hx

theorem X_mem : (SkewPowerSeries.X : S) ∈ Rsub := by
  rw [mem_Rsub]; simp only [SkewPowerSeries.coeff_X]; exact zero_mem _

/-- Left multiplication by a constant twists it: `(c f)ₙ = σⁿ(c) fₙ`. -/
theorem coeff_C_mul (x : K) (f : S) (n : ℕ) :
    (SkewPowerSeries.C x * f).coeff n = (⇑tw)^[n] x * f.coeff n := by
  rw [SkewPowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    have hp : p ≠ 0 := by
      rintro rfl
      exact hne (by simp only [zero_add] at hpq; rw [hpq])
    simp [hp]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h

/-- **`R` is left Bézout** (Cohn, *FIR*, Prop. 6.3.1). -/
theorem isBezout_R : IsBezout R := by
  classical
  refine IsBezout.of_span_pair_isPrincipal fun f g => ?_
  have hτ : ∀ y, tw (σK.symm y) = y := fun y => σK.apply_symm_apply y
  by_cases h0 : ∃ n, (f : S).coeff n ≠ 0 ∨ (g : S).coeff n ≠ 0
  swap
  · push Not at h0
    have hf : f = 0 := Subtype.ext (SkewPowerSeries.ext fun n => by simpa using (h0 n).1)
    have hg : g = 0 := Subtype.ext (SkewPowerSeries.ext fun n => by simpa using (h0 n).2)
    subst hf hg
    exact ⟨⟨0, by rw [Set.pair_eq_singleton]⟩⟩
  set k := Nat.find h0 with hk
  have hlow : ∀ q < k, (f : S).coeff q = 0 ∧ (g : S).coeff q = 0 := fun q hq => by
    have := Nat.find_min h0 hq
    push Not at this
    exact this
  have hspec : (f : S).coeff k ≠ 0 ∨ (g : S).coeff k ≠ 0 := Nat.find_spec h0
  obtain ⟨d, a, b, p, q, hd, hp, hq⟩ := frac_gcd ((f : S).coeff k) ((g : S).coeff k)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hp hq
    exact hspec.elim (· hp) (· hq)
  have hdR : k = 0 → d ∈ (algebraMap A K).range := by
    intro hk0
    have hf0 : (f : S).coeff 0 ∈ (algebraMap A K).range := f.property
    have hg0 : (g : S).coeff 0 ∈ (algebraMap A K).range := g.property
    rw [hd, hk0]
    exact add_mem (mul_mem ⟨a, rfl⟩ hf0) (mul_mem ⟨b, rfl⟩ hg0)
  set H : S := SkewPowerSeries.ofCoeff fun n => if n = k then d else 0 with hH
  have hHk : H.coeff k = d := by simp [hH]
  have hHlow : ∀ q < k, H.coeff q = 0 := fun q hq => by simp [hH, hq.ne]
  have hHmem : H ∈ Rsub := by
    rw [mem_Rsub]
    by_cases hk0 : k = 0
    · rw [hH, SkewPowerSeries.coeff_ofCoeff]; simpa [hk0] using hdR hk0
    · have h0k : (if 0 = k then d else 0) = 0 := by simp [Ne.symm hk0]
      rw [hH, SkewPowerSeries.coeff_ofCoeff, h0k]
      exact zero_mem _
  -- `f` and `g` are left multiples of `h = xᵏ d`
  have hdiv : ∀ x : R, ∀ c : A, (x : S).coeff k = algebraMap A K c * d →
      (∀ q < k, (x : S).coeff q = 0) → x ∈ Ideal.span {(⟨H, hHmem⟩ : R)} := by
    intro x c hx hxlow
    obtain ⟨e, he, he0⟩ := SkewPowerSeries.exists_mul_eq_left hτ (x : S) H k d⁻¹
      (by rw [hHk, inv_mul_cancel₀ hd0]) hHlow hxlow
    have hemem : e ∈ Rsub := by
      rw [mem_Rsub, he0, hx, mul_assoc, mul_inv_cancel₀ hd0, mul_one]
      exact symm_iterate_mem k ⟨c, rfl⟩
    exact Ideal.mem_span_singleton'.mpr ⟨⟨e, hemem⟩, Subtype.ext he⟩
  -- `h` is a left multiple of `σ⁻ᵏ(a) f + σ⁻ᵏ(b) g`
  set a' := (⇑σK.symm)^[k] (algebraMap A K a) with ha'
  set b' := (⇑σK.symm)^[k] (algebraMap A K b) with hb'
  have ha'm : SkewPowerSeries.C a' ∈ Rsub := C_mem (symm_iterate_mem k ⟨a, rfl⟩)
  have hb'm : SkewPowerSeries.C b' ∈ Rsub := C_mem (symm_iterate_mem k ⟨b, rfl⟩)
  set E : S := SkewPowerSeries.C a' * (f : S) + SkewPowerSeries.C b' * (g : S) with hE
  have hEk : E.coeff k = d := by
    rw [hE, SkewPowerSeries.coeff_add, coeff_C_mul, coeff_C_mul, ha', hb',
      SkewPowerSeries.iterate_section hτ, SkewPowerSeries.iterate_section hτ, hd]
  have hElow : ∀ q < k, E.coeff q = 0 := fun q hq => by
    rw [hE, SkewPowerSeries.coeff_add, coeff_C_mul, coeff_C_mul, (hlow q hq).1, (hlow q hq).2]
    simp
  obtain ⟨e, he, he0⟩ := SkewPowerSeries.exists_mul_eq_left hτ H E k d⁻¹
    (by rw [hEk, inv_mul_cancel₀ hd0]) hElow hHlow
  have hemem : e ∈ Rsub := by
    rw [mem_Rsub, he0, hHk, mul_inv_cancel₀ hd0, iterate_map_one]
    exact one_mem _
  refine ⟨⟨⟨H, hHmem⟩, le_antisymm ?_ ?_⟩⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact hdiv x p hp fun q hq => (hlow q hq).1
    · exact hdiv x q hq fun q hq => (hlow q hq).2
  · change Ideal.span {(⟨H, hHmem⟩ : R)} ≤ Ideal.span {f, g}
    rw [Ideal.span_singleton_le_iff_mem]
    refine Submodule.mem_span_pair.mpr
      ⟨⟨e, hemem⟩ * ⟨_, ha'm⟩, ⟨e, hemem⟩ * ⟨_, hb'm⟩, Subtype.ext ?_⟩
    simp only [smul_eq_mul, Subring.coe_add, Subring.coe_mul]
    rw [← he, hE]
    noncomm_ring

theorem P_68_left_R : P_68.left R := ⟨inferInstance, isBezout_R⟩

/-! ### The centre of `R` maps onto `A^σ`, which is not Bézout -/

/-- The constant term `R → K`. -/
noncomputable def cst : R →+* K := SkewPowerSeries.constantCoeff.comp Rsub.subtype

theorem cst_mem (x : R) : cst x ∈ (algebraMap A K).range := x.property

@[simp] theorem cst_C {x : K} (hx : SkewPowerSeries.C x ∈ Rsub) :
    cst ⟨SkewPowerSeries.C x, hx⟩ = x := by
  change (SkewPowerSeries.C x : S).coeff 0 = x
  simp

/-- The constant term of a central element is `σ`-fixed: compare the `x`-coefficients of
`z x = x z`. -/
theorem tw_cst_of_mem_center {z : R} (hz : z ∈ Subring.center R) : tw (cst z) = cst z := by
  have h := Subring.mem_center_iff.mp hz ⟨SkewPowerSeries.X, X_mem⟩
  have h1 := congrArg (fun y : R => (y : S).coeff 1) h
  simp only [Subring.coe_mul] at h1
  have hl : ((SkewPowerSeries.X : S) * (z : S)).coeff (0 + 1) = (z : S).coeff 0 :=
    SkewPowerSeries.coeff_succ_X_mul _ 0
  have hr : ((z : S) * SkewPowerSeries.X).coeff 1 = tw ((z : S).coeff 0) := by
    rw [SkewPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp
  rw [zero_add] at hl
  change tw ((z : S).coeff 0) = (z : S).coeff 0
  rw [← hr, ← hl, h1]

/-- Every `σ`-fixed element of `A` is central in `R`. -/
theorem C_mem_center {c : A} (hc : σA c = c) :
    (⟨SkewPowerSeries.C (algebraMap A K c), C_mem ⟨c, rfl⟩⟩ : R) ∈ Subring.center R := by
  refine Subring.mem_center_iff.mpr fun g => Subtype.ext (SkewPowerSeries.ext fun n => ?_)
  have hfix : tw (algebraMap A K c) = algebraMap A K c := by
    change σK _ = _; rw [σK_alg, hc]
  simp only [Subring.coe_mul]
  rw [SkewPowerSeries.coeff_mul_C, coeff_C_mul, Function.iterate_fixed hfix, mul_comm]

/-- **`Z(R)` is not Bézout.** -/
theorem not_isBezout_center : ¬ IsBezout (Subring.center R) := by
  intro hB
  let aa : Subring.center R := ⟨_, C_mem_center σA_a₀⟩
  let bb : Subring.center R := ⟨_, C_mem_center σA_b₀⟩
  obtain ⟨z, hz⟩ := Submodule.IsPrincipal.principal (Ideal.span ({aa, bb} : Set (Subring.center R)))
  have ha : aa ∈ Submodule.span (Subring.center R) {z} := hz ▸ Ideal.subset_span (by simp)
  have hb : bb ∈ Submodule.span (Subring.center R) {z} := hz ▸ Ideal.subset_span (by simp)
  have hzm : z ∈ Ideal.span ({aa, bb} : Set (Subring.center R)) :=
    hz ▸ Submodule.mem_span_singleton_self z
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hzm
  let φ : Subring.center R →+* K := cst.comp (Subring.center R).subtype
  have hφ : ∀ x, φ x ∈ (algebraMap A K).range := fun x => cst_mem x.val
  have hφa : φ aa = algebraMap A K a₀ := cst_C (C_mem ⟨a₀, rfl⟩)
  have hφb : φ bb = algebraMap A K b₀ := cst_C (C_mem ⟨b₀, rfl⟩)
  obtain ⟨d, hd⟩ := hφ z
  obtain ⟨r₀, hr₀⟩ := hφ r
  obtain ⟨r₀', hr₀'⟩ := hφ r'
  obtain ⟨u₀, hu₀⟩ := hφ u
  obtain ⟨v₀, hv₀⟩ := hφ v
  have inj := IsFractionRing.injective A K
  have e1 := congrArg φ hr
  have e2 := congrArg φ hr'
  have e3 := congrArg φ huv
  rw [map_mul, hφa, ← hr₀, ← hd, ← map_mul] at e1
  rw [map_mul, hφb, ← hr₀', ← hd, ← map_mul] at e2
  rw [map_add, map_mul, map_mul, hφa, hφb, ← hu₀, ← hv₀, ← hd, ← map_mul, ← map_mul,
    ← map_add] at e3
  have hfix : σA d = d := by
    apply inj
    rw [← σK_alg, hd]
    exact tw_cst_of_mem_center z.property
  exact no_fixed_gcd d u₀ v₀ hfix ⟨r₀, by rw [mul_comm]; exact (inj e1).symm⟩
    ⟨r₀', by rw [mul_comm]; exact (inj e2).symm⟩ (inj e3).symm

theorem not_P_68_left_center : ¬ P_68.left (Subring.center R) := fun h => not_isBezout_center h.2

end R_100184

end DartLean
