module

public import DartLean.Slop.Rings.R_193.Def
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Data.EReal.Inv

@[expose] public section

open Polynomial

namespace DartLean

/-! # `ringKrullDim Int(ℤ) = 2` (DART `RING_000193`, `DIM_000001`)

DART records classical Krull dimension `2` for `RING_000193 = Int(ℤ)`, and that value is correct:
Cahen–Chabert, *Integer-Valued Polynomials* (AMS Surveys and Monographs **48**, 1997),
Remark VI.1.8(i), p. 127 — "*whenever `D` is Noetherian, `dim(Int(D)) = dim(D) + 1`
[Proposition V.1.8]; in particular `Int(Z)` is a two-dimensional Prüfer domain*".

## The route taken here (and why it is *not* Proposition V.1.8)

Proposition V.1.8 (p. 102) proves `dim(Int(E,D)) = dim(D[X]) = dim(D) + 1` for a **Jaffard**
domain `D` by a *valuative dimension* squeeze: `D[dX] ⊆ Int(E,D)` inside `K(X)`, so every overring
of `Int(E,D)` is an overring of `D[dX]`, whence
`dim(Int(E,D)) ≤ dimᵥ(Int(E,D)) ≤ dimᵥ(D[dX]) = dim(D) + 1`, and Proposition V.1.5 supplies the
reverse inequality.  That argument is short on paper but its upper bound rests entirely on
`dimᵥ(ℤ[X]) = dim(ℤ[X])`, i.e. on *Jaffard's theorem that a Noetherian domain has valuative
dimension equal to its Krull dimension* — a genuine piece of valuation theory (every valuation
overring of a Noetherian domain of dimension `n` has rank `≤ n`).  Neither the valuative dimension
nor that theorem exists in Mathlib, so the V.1.8 route is **more** expensive here, not less.

Instead we run the fiber argument of §V.1 directly, which for `D = ℤ` needs no valuation theory,
no `p`-adic integers and no classification of the maximal ideals:

* **Upper bound.**  Let `𝔓` be a prime of `Int(ℤ)`.
  * If `𝔓` contains a nonzero *integer constant* `m`, then `𝔓` is **maximal**
    (`R_193_isMaximal_of_intCast_mem`).  This is Cahen–Chabert's Lemma V.1.9 specialised to
    `D = ℤ`, `a = mℤ`, and its proof is elementary: for `f ∈ Int(ℤ)` the product
    `∏_{i<m} (f - i)` takes values in `mℤ`, hence is `m` times an element of `Int(ℤ)`, hence lies
    in `𝔓`; primeness then puts some `f - i` in `𝔓`, so `Int(ℤ)/𝔓` has at most `m` elements and a
    finite domain is a field.  (Lemma V.1.10's "pseudo-principal" reduction is invisible here
    because `mℤ` is literally principal, so `Int(ℤ, mℤ) = m·Int(ℤ)`.)
  * Otherwise `𝔓` is disjoint from `ℤ ∖ {0}`, and extending along the localization
    `Int(ℤ)[1/ℤ] = ℚ[X]` embeds the poset of such primes, order-strictly, into `Spec ℚ[X]`
    (`R_193_extend`).  `ℚ[X]` is a PID, so those primes carry chains of length at most `1`.
  * A chain `𝔓₀ ⊊ 𝔓₁ ⊊ 𝔓₂ ⊊ 𝔓₃` would have `𝔓₀, 𝔓₁, 𝔓₂` all non-maximal, hence all disjoint from
    `ℤ ∖ {0}`, hence a chain of length `2` in `Spec ℚ[X]`: impossible.
* **Lower bound.**  The explicit chain `(0) ⊊ ker(ev₀) ⊊ ev₀⁻¹(2ℤ)`, where `ev₀ : Int(ℤ) ↠ ℤ` is
  evaluation at `0`.  Note that the chain suggested earlier — `(0) ⊊ p·Int(ℤ) ⊊
  𝔐_{p,0}` — does **not** work: `p·Int(ℤ)` is *not* prime (it is the intersection of the
  uncountably many maximal ideals `𝔐_{p,α}`, `α ∈ ℤ_p`).

`R_193_krullDim_eq` is the resulting `ringKrullDim R_193 = 2`.
-/

namespace R_193

/-! ### Integer constants and clearing denominators -/

/-- The image of the integer constant `n` in `ℚ[X]`. -/
theorem coe_intCast (n : ℤ) : ((n : R_193) : ℚ[X]) = C (n : ℚ) := by
  rw [C_eq_intCast]
  exact map_intCast (R_193.subtype) n

/-- `ℤ[X] ⊆ Int(ℤ)`. -/
theorem intPoly_map_mem (q : ℤ[X]) : q.map (Int.castRingHom ℚ) ∈ R_193 := by
  intro z
  refine ⟨q.eval z, ?_⟩
  rw [eval_map, eval₂_at_intCast]
  simp

/-- **Clearing denominators**: every `g ∈ ℚ[X]` has a nonzero integer multiple in `Int(ℤ)`. -/
theorem exists_intCast_mul_mem (g : ℚ[X]) : ∃ n : ℤ, n ≠ 0 ∧ C (n : ℚ) * g ∈ R_193 := by
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  have hsm : b • g = C ((b : ℚ)) * g := by
    rw [zsmul_eq_mul, C_eq_intCast]
  rw [← hsm, ← hspec]
  have : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := rfl
  rw [this]
  exact intPoly_map_mem _

/-! ### Divisibility by an integer constant -/

/-- If every integer value of `g ∈ Int(ℤ)` is divisible by `m`, then `g` is `m` times an element
of `Int(ℤ)`.  (For `m = p` prime this says `Int(ℤ, pℤ) = p·Int(ℤ)`.) -/
theorem dvd_of_forall_dvd_evalInt {m : ℤ} (hm : m ≠ 0) {g : R_193}
    (h : ∀ z : ℤ, m ∣ evalInt z g) : (m : R_193) ∣ g := by
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmem : C ((m : ℚ))⁻¹ * (g : ℚ[X]) ∈ R_193 := by
    intro z
    obtain ⟨k, hk⟩ := h z
    refine ⟨k, ?_⟩
    rw [eval_mul, eval_C, ← evalInt_apply z g, hk]
    push_cast
    field_simp
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change (g : ℚ[X]) = ((m : R_193) : ℚ[X]) * (C ((m : ℚ))⁻¹ * (g : ℚ[X]))
  rw [coe_intCast, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hmQ, map_one, one_mul]

/-! ### Primes meeting `ℤ` nontrivially are maximal (Cahen–Chabert Lemma V.1.9) -/

/-- **Cahen–Chabert Lemma V.1.9 for `D = ℤ`**: a prime ideal of `Int(ℤ)` that contains a nonzero
integer constant is maximal, because the quotient is a finite domain. -/
theorem R_193_isMaximal_of_intCast_mem {M : Ideal R_193} [hM : M.IsPrime] {n : ℤ} (hn : n ≠ 0)
    (hmem : (n : R_193) ∈ M) : M.IsMaximal := by
  classical
  set m : ℕ := n.natAbs with hmdef
  have hm0 : 0 < m := Int.natAbs_pos.mpr hn
  have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmM : ((m : ℤ) : R_193) ∈ M := by
    rcases Int.natAbs_eq n with h | h
    · rw [hmdef, ← h]; exact hmem
    · have he : ((m : ℤ) : R_193) = -((n : ℤ) : R_193) := by
        rw [hmdef]
        rw [show ((n.natAbs : ℤ)) = -n by omega]
        push_cast
        ring
      rw [he]
      exact M.neg_mem hmem
  -- every element of `Int(ℤ)` is congruent mod `M` to one of `0, …, m-1`
  have key : ∀ f : R_193, ∃ i : ℕ, i < m ∧ f - ((i : ℕ) : R_193) ∈ M := by
    intro f
    have hdvd : ((m : ℤ) : R_193) ∣ ∏ i ∈ Finset.range m, (f - ((i : ℕ) : R_193)) := by
      refine dvd_of_forall_dvd_evalInt hmZ ?_
      intro z
      rw [map_prod]
      set a : ℤ := evalInt z f with ha
      have hlt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a (by exact_mod_cast hm0)
      have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hmZ
      set i₀ : ℕ := (a % (m : ℤ)).toNat with hi₀
      have hi₀Z : ((i₀ : ℕ) : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg hnn
      have hi₀mem : i₀ ∈ Finset.range m := by
        refine Finset.mem_range.mpr ?_
        omega
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hi₀mem)
      have hstep : a - ((i₀ : ℕ) : ℤ) = (m : ℤ) * (a / (m : ℤ)) := by
        rw [hi₀Z]
        have h := Int.mul_ediv_add_emod a (m : ℤ)
        linarith
      have : evalInt z (f - ((i₀ : ℕ) : R_193)) = a - ((i₀ : ℕ) : ℤ) := by
        rw [map_sub, map_natCast]
      rw [this, hstep]
      exact Dvd.intro _ rfl
    obtain ⟨c, hc⟩ := hdvd
    have hprod : (∏ i ∈ Finset.range m, (f - ((i : ℕ) : R_193))) ∈ M := by
      rw [hc]
      exact M.mul_mem_right c hmM
    obtain ⟨i, hi, hiM⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    exact ⟨i, Finset.mem_range.mp hi, hiM⟩
  have hsurj : Function.Surjective
      (fun i : Fin m => Ideal.Quotient.mk M ((i : ℕ) : R_193)) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨i, hi, hiM⟩ := key f
    refine ⟨⟨i, hi⟩, ?_⟩
    refine Ideal.Quotient.eq.mpr ?_
    have := M.neg_mem hiM
    simpa using this
  have : Finite (R_193 ⧸ M) := Finite.of_surjective _ hsurj
  have : IsDomain (R_193 ⧸ M) := Ideal.Quotient.isDomain M
  exact Ideal.Quotient.maximal_of_isField M (Finite.isField_of_domain _)

/-- A prime of `Int(ℤ)` that is not maximal contains no nonzero integer constant. -/
theorem R_193_noConst_of_not_isMaximal {P : Ideal R_193} [P.IsPrime] (h : ¬ P.IsMaximal)
    {n : ℤ} (hn : n ≠ 0) : (n : R_193) ∉ P :=
  fun hmem => h (R_193_isMaximal_of_intCast_mem hn hmem)

/-! ### Primes disjoint from `ℤ ∖ {0}` extend to `ℚ[X]` -/

/-- The extension of `P` to `ℚ[X] = Int(ℤ)[1/ℤ]`: the polynomials some nonzero integer multiple of
which lies in `P`. -/
noncomputable def R_193_extend (P : Ideal R_193) : Ideal ℚ[X] where
  carrier := {g | ∃ f ∈ P, ∃ n : ℤ, n ≠ 0 ∧ C (n : ℚ) * g = (f : ℚ[X])}
  zero_mem' := ⟨0, P.zero_mem, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hf₁, n₁, hn₁, he₁⟩ ⟨f₂, hf₂, n₂, hn₂, he₂⟩
    refine ⟨((n₂ : ℤ) : R_193) * f₁ + ((n₁ : ℤ) : R_193) * f₂,
      P.add_mem (P.mul_mem_left _ hf₁) (P.mul_mem_left _ hf₂), n₁ * n₂, mul_ne_zero hn₁ hn₂, ?_⟩
    change C ((n₁ * n₂ : ℤ) : ℚ) * (g₁ + g₂) =
      ((((n₂ : ℤ) : R_193) * f₁ + ((n₁ : ℤ) : R_193) * f₂ : R_193) : ℚ[X])
    rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, coe_intCast, coe_intCast,
      ← he₁, ← he₂]
    push_cast [C_mul]
    ring
  smul_mem' := by
    rintro c g ⟨f, hf, n, hn, he⟩
    obtain ⟨m, hm, hmem⟩ := exists_intCast_mul_mem c
    refine ⟨(⟨C ((m : ℤ) : ℚ) * c, hmem⟩ : R_193) * f, P.mul_mem_left _ hf, m * n,
      mul_ne_zero hm hn, ?_⟩
    change C ((m * n : ℤ) : ℚ) * (c * g) =
      (((⟨C ((m : ℤ) : ℚ) * c, hmem⟩ : R_193) * f : R_193) : ℚ[X])
    rw [Subring.coe_mul, ← he]
    change C ((m * n : ℤ) : ℚ) * (c * g) = (C ((m : ℤ) : ℚ) * c) * (C ((n : ℤ) : ℚ) * g)
    push_cast [C_mul]
    ring

theorem mem_R_193_extend {P : Ideal R_193} {g : ℚ[X]} :
    g ∈ R_193_extend P ↔ ∃ f ∈ P, ∃ n : ℤ, n ≠ 0 ∧ C (n : ℚ) * g = (f : ℚ[X]) := Iff.rfl

variable {P : Ideal R_193}

/-- Contracting the extension recovers `P`, provided `P` is prime and disjoint from the nonzero
integer constants. -/
theorem coe_mem_R_193_extend_iff [hP : P.IsPrime] (hc : ∀ n : ℤ, n ≠ 0 → ((n : ℤ) : R_193) ∉ P)
    (f : R_193) : (f : ℚ[X]) ∈ R_193_extend P ↔ f ∈ P := by
  constructor
  · rintro ⟨f', hf', n, hn, he⟩
    have hfe : ((n : ℤ) : R_193) * f = f' := by
      apply Subtype.ext
      rw [Subring.coe_mul, coe_intCast, he]
    have : ((n : ℤ) : R_193) * f ∈ P := hfe ▸ hf'
    rcases hP.mem_or_mem this with h | h
    · exact absurd h (hc n hn)
    · exact h
  · intro hf
    exact ⟨f, hf, 1, one_ne_zero, by simp⟩

theorem R_193_extend_isPrime [hP : P.IsPrime] (hc : ∀ n : ℤ, n ≠ 0 → ((n : ℤ) : R_193) ∉ P) :
    (R_193_extend P).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : ℚ[X]) ∈ R_193_extend P := htop ▸ Submodule.mem_top
    have h1' : ((1 : R_193) : ℚ[X]) ∈ R_193_extend P := by simpa using h1
    exact hP.ne_top (Ideal.eq_top_iff_one P |>.mpr ((coe_mem_R_193_extend_iff hc 1).mp h1'))
  · rintro g₁ g₂ ⟨f, hf, n, hn, he⟩
    obtain ⟨m₁, hm₁, hmem₁⟩ := exists_intCast_mul_mem g₁
    obtain ⟨m₂, hm₂, hmem₂⟩ := exists_intCast_mul_mem g₂
    set a₁ : R_193 := ⟨C ((m₁ : ℤ) : ℚ) * g₁, hmem₁⟩ with ha₁
    set a₂ : R_193 := ⟨C ((m₂ : ℤ) : ℚ) * g₂, hmem₂⟩ with ha₂
    have hkey : ((n : ℤ) : R_193) * (a₁ * a₂) = ((m₁ * m₂ : ℤ) : R_193) * f := by
      apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, coe_intCast, coe_intCast, ha₁, ha₂]
      change C ((n : ℤ) : ℚ) * ((C ((m₁ : ℤ) : ℚ) * g₁) * (C ((m₂ : ℤ) : ℚ) * g₂)) =
        C ((m₁ * m₂ : ℤ) : ℚ) * (f : ℚ[X])
      rw [← he]
      push_cast [C_mul]
      ring
    have hmemP : ((n : ℤ) : R_193) * (a₁ * a₂) ∈ P := by
      rw [hkey]; exact P.mul_mem_left _ hf
    rcases hP.mem_or_mem hmemP with h | h
    · exact absurd h (hc n hn)
    rcases hP.mem_or_mem h with h' | h'
    · exact Or.inl ⟨a₁, h', m₁, hm₁, rfl⟩
    · exact Or.inr ⟨a₂, h', m₂, hm₂, rfl⟩

theorem R_193_extend_mono {P Q : Ideal R_193} (h : P ≤ Q) : R_193_extend P ≤ R_193_extend Q := by
  rintro g ⟨f, hf, n, hn, he⟩
  exact ⟨f, h hf, n, hn, he⟩

theorem R_193_extend_lt {P Q : Ideal R_193} [P.IsPrime] [Q.IsPrime]
    (hcP : ∀ n : ℤ, n ≠ 0 → ((n : ℤ) : R_193) ∉ P) (h : P < Q) :
    R_193_extend P < R_193_extend Q := by
  refine lt_of_le_of_ne (R_193_extend_mono h.le) ?_
  intro heq
  obtain ⟨f, hfQ, hfP⟩ := IsConcreteLE.exists_of_lt h
  have hmem : (f : ℚ[X]) ∈ R_193_extend Q := ⟨f, hfQ, 1, one_ne_zero, by simp⟩
  rw [← heq] at hmem
  exact hfP ((coe_mem_R_193_extend_iff hcP f).mp hmem)

/-! ### The dimension -/

theorem R_193_ringKrullDim_le : ringKrullDim R_193 ≤ 2 := by
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun s => ?_
  have hlen : s.length ≤ 2 := by
    by_contra hc
    push Not at hc
    have h3 : 3 ≤ s.length := hc
    -- four primes in a chain
    have hlt01 : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
    have hlt12 : s ⟨1, by omega⟩ < s ⟨2, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
    have hlt23 : s ⟨2, by omega⟩ < s ⟨3, by omega⟩ := s.strictMono (by simp [Fin.lt_def])
    set P₀ := (s ⟨0, by omega⟩).asIdeal with hP₀
    set P₁ := (s ⟨1, by omega⟩).asIdeal with hP₁
    set P₂ := (s ⟨2, by omega⟩).asIdeal with hP₂
    set P₃ := (s ⟨3, by omega⟩).asIdeal with hP₃
    have : P₀.IsPrime := (s ⟨0, by omega⟩).isPrime
    have : P₁.IsPrime := (s ⟨1, by omega⟩).isPrime
    have : P₂.IsPrime := (s ⟨2, by omega⟩).isPrime
    have : P₃.IsPrime := (s ⟨3, by omega⟩).isPrime
    have h01 : P₀ < P₁ := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt01
    have h12 : P₁ < P₂ := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt12
    have h23 : P₂ < P₃ := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt23
    -- `P₀`, `P₁`, `P₂` are not maximal, hence contain no nonzero integer constant
    have hnm : ∀ {A B : Ideal R_193}, B.IsPrime → A < B → ¬ A.IsMaximal := by
      intro A B hB hAB hA
      exact hAB.ne (hA.eq_of_le hB.ne_top hAB.le)
    have hc₀ := fun (n : ℤ) (hn : n ≠ 0) =>
      R_193_noConst_of_not_isMaximal (P := P₀) (hnm inferInstance h01) hn
    have hc₁ := fun (n : ℤ) (hn : n ≠ 0) =>
      R_193_noConst_of_not_isMaximal (P := P₁) (hnm inferInstance h12) hn
    have hc₂ := fun (n : ℤ) (hn : n ≠ 0) =>
      R_193_noConst_of_not_isMaximal (P := P₂) (hnm inferInstance h23) hn
    have : (R_193_extend P₁).IsPrime := R_193_extend_isPrime hc₁
    have : (R_193_extend P₂).IsPrime := R_193_extend_isPrime hc₂
    have e01 : R_193_extend P₀ < R_193_extend P₁ := R_193_extend_lt hc₀ h01
    have e12 : R_193_extend P₁ < R_193_extend P₂ := R_193_extend_lt hc₁ h12
    have hne : R_193_extend P₁ ≠ ⊥ := ne_bot_of_gt e01
    have hmax : (R_193_extend P₁).IsMaximal := IsPrime.to_maximal_ideal hne
    have := hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) e12.le
    exact absurd this e12.ne
  exact_mod_cast hlen

/-- Evaluation at `0` as the source of the lower-bound chain. -/
private noncomputable def q₁ : Ideal R_193 := Ideal.comap (evalInt 0) ⊥

private noncomputable def q₂ : Ideal R_193 := Ideal.comap (evalInt 0) (Ideal.span {(2 : ℤ)})

private instance : q₁.IsPrime := by
  have : (⊥ : Ideal ℤ).IsPrime := Ideal.isPrime_bot
  exact Ideal.IsPrime.comap _

private instance : q₂.IsPrime := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  exact Ideal.IsPrime.comap _

private theorem X_mem_R_193 : (X : ℚ[X]) ∈ R_193 := fun z => ⟨z, by simp⟩

private theorem bot_lt_q₁ : (⊥ : Ideal R_193) < q₁ := by
  refine lt_of_le_of_ne bot_le ?_
  intro heq
  have hmem : (⟨X, X_mem_R_193⟩ : R_193) ∈ q₁ := by
    change evalInt 0 (⟨X, X_mem_R_193⟩ : R_193) ∈ (⊥ : Ideal ℤ)
    have hq : ((evalInt 0 (⟨X, X_mem_R_193⟩ : R_193) : ℤ) : ℚ) = 0 := by
      rw [evalInt_apply]; simp
    have h0 : evalInt 0 (⟨X, X_mem_R_193⟩ : R_193) = 0 := by exact_mod_cast hq
    simp [h0]
  rw [← heq, Ideal.mem_bot] at hmem
  have hz' := congrArg (Subtype.val) hmem
  simp at hz'

private theorem q₁_lt_q₂ : q₁ < q₂ := by
  refine lt_of_le_of_ne (Ideal.comap_mono bot_le) ?_
  intro heq
  have hmem : ((2 : ℤ) : R_193) ∈ q₂ := by
    change evalInt 0 (((2 : ℤ) : R_193)) ∈ Ideal.span {(2 : ℤ)}
    rw [map_intCast]
    exact Ideal.mem_span_singleton_self _
  rw [← heq] at hmem
  have h0 : evalInt 0 (((2 : ℤ) : R_193)) = 0 := by
    simpa [q₁, Ideal.mem_comap] using hmem
  rw [map_intCast] at h0
  norm_num at h0

theorem R_193_two_le_ringKrullDim : (2 : WithBot ℕ∞) ≤ ringKrullDim R_193 := by
  have h1 : (1 : ℕ∞) ≤ q₁.height :=
    le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime bot_lt_q₁)
  have h2 : (2 : ℕ∞) ≤ q₂.height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime q₁_lt_q₂
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ q₁.height + 1 := by gcongr
      _ ≤ q₂.height := this
  calc (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ ((q₂.height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h2
    _ ≤ ringKrullDim R_193 := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

end R_193

end DartLean
