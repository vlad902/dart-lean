module

public import DartLean.Slop.Rings.R_73.BergmanReduction
public import DartLean.Slop.Rings.R_73.BergmanRightModule
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.RingProperties.P_74.Def

@[expose] public section

namespace DartLean

open _root_.Polynomial

/-! # `RING_000073` is right but **not** left primitive (`PROP_000074`)

DART records `PROP_000074` for `RING_000073` as `has_on_left = false`, `has_on_right = true`,
with `reason_left = reason_right = ` *Bergman "A ring primitive on the right but not on the left"
1964*.  This file formalises **both** cells, for the actual ring `R_73 = B`:

* `P_74_right_R_73` — Bergman's **Proposition 1**, *any subring `B ⊆ A = ℚ(X)[Y; α]` containing
  `X` and `Y` is right primitive*;
* `not_P_74_left_R_73` — Bergman's **Proposition 2**, *`B` is not left primitive*.

The second half is documented at its own section below; it rests on
`DartLean/Slop/Rings/R_73/BergmanReduction.lean` (clearing denominators, `B·d = d·B`),
`DartLean/Slop/Rings/R_73/CyclotomicResidue.lean` (the reduction `ℚ[X][Y; α] ↠ k_p[Y; ᾱ]` and the `Φ`-adic
primitive part) and `DartLean/Slop/OreExtension/SkewPolynomialDegree.lean` (the `Y`-degree theory and the left
division algorithm making `A` a left PID).

Per the side-code convention, `P_74.right R_73` unfolds to `P_74.left R_73ᵐᵒᵖ`, i.e. *there is
a faithful simple right `B`-module*, which is DART's own literal wording for `PROP_000074`.

## The module

`DartLean/Slop/Rings/R_73/BergmanRightModule.lean` puts a right `A`-module structure on `D = ℚ(X)` itself:
`D` acts by multiplication and `Y` acts by `r ↦ r*`, where `r*(X²) = (r(X) + r(−X))/2`
(`evenT`).  Restricting along `B ↪ A` makes `ℚ(X)` a left `Bᵐᵒᵖ`-module, and the faithful simple
module is

  `M = span_{Bᵐᵒᵖ} {X} ⊆ ℚ(X)`,

Bergman's `M`.  Two computations, both purely about coefficients of rational functions:

* **Simplicity** (`exists_smul_eq_Xr`).  Given `0 ≠ m = p/q`, pick `2^e > deg p` and put
  `k = 2^e − deg p ≥ 1`, `c = 1/lc(p)`.  Then `m · (c·q·X^k) = c·p·X^k =: f`, a *monic* polynomial
  of degree exactly `2^e` with zero constant term, and `f · Y^e = T^e f` picks out the
  coefficients of `f` in degrees `0, 2^e, 2·2^e, …`, i.e. is exactly `X`.  So every nonzero
  element of `ℚ(X)` generates a submodule containing `X`; `M` is therefore an atom.
* **Faithfulness** (`exists_mem_bergmanM_act_ne_zero`).  Given `0 ≠ b = ∑ᵢ rᵢ Yⁱ ∈ B`, clear
  denominators: `P = ∏ denom(rᵢ)` makes every `Rᵢ := P·rᵢ` a polynomial.  Let `j` be the least
  index with `Rⱼ ≠ 0`, pick `n ≥ j` with `2ⁿ > deg Rᵢ` for all `i`, and take
  `m = X^{K}·P ∈ M` with `K = 2ⁿ − deg Rⱼ ≥ 1`.  Then `m · b = ∑ᵢ Tⁱ(Rᵢ·X^K)` and the
  coefficient of `X^{2^{n−j}}` in it reads off `coeff_{2^{n−j+i}}(Rᵢ X^K)`, which vanishes for
  every `i > j` (that index is `≥ 2^{n+1} > K + deg Rᵢ`) and equals `lc(Rⱼ) ≠ 0` at `i = j`.

  (This is slightly cleaner bookkeeping than Bergman's own — he tracks the top surviving power of
  `X`, which forces the finer bound `2^{n−j−1} ≥ maxᵢ(deg Rᵢ − deg Rⱼ)`; reading off a single
  coefficient only needs `2ⁿ > maxᵢ deg Rᵢ`.)

-/

namespace R_73

variable {prm : R_73.Param}

/-- `X`, as an element of `ℚ(X)`. -/
noncomputable def Xr : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X

theorem algebraMap_ne_zero_of_ne_zero {u : ℚ[X]} (hu : u ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) u ≠ 0 := fun h =>
  hu ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [h, map_zero]))

theorem Xr_ne_zero : Xr ≠ 0 := algebraMap_ne_zero_of_ne_zero Polynomial.X_ne_zero

/-- `x · denom x = num x` in `ℚ(X)`. -/
theorem mul_denom_eq_num (x : RatFunc ℚ) :
    x * algebraMap ℚ[X] (RatFunc ℚ) x.denom = algebraMap ℚ[X] (RatFunc ℚ) x.num := by
  have hd : algebraMap ℚ[X] (RatFunc ℚ) x.denom ≠ 0 :=
    algebraMap_ne_zero_of_ne_zero x.denom_ne_zero
  have h := RatFunc.num_div_denom x
  have := congrArg (fun y => y * algebraMap ℚ[X] (RatFunc ℚ) x.denom) h
  simp only [div_mul_cancel₀ _ hd] at this
  exact this.symm

/-! ### Elements of `B` coming from polynomials -/

/-- `g(X)·Yᵉ ∈ B` for any polynomial `g`: every coefficient is a polynomial, hence `ν_n`-integral
for every `n`. -/
theorem monomial_polynomial_mem_R_73Sub (e : ℕ) (g : ℚ[X]) :
    (SkewPolynomial.monomial e (algebraMap ℚ[X] (RatFunc ℚ) g) : BergmanA) ∈ R_73Sub prm := by
  intro i
  rw [SkewPolynomial.coeff_monomial]
  split_ifs
  · exact polynomial_mem_bergmanO _
  · exact (bergmanO prm).zero_mem

variable (prm) in
/-- `g(X)·Yᵉ`, as an element of `Bᵐᵒᵖ`. -/
noncomputable def opMon (e : ℕ) (g : ℚ[X]) : (R_73 prm)ᵐᵒᵖ :=
  MulOpposite.op ⟨SkewPolynomial.monomial e (algebraMap ℚ[X] (RatFunc ℚ) g),
    monomial_polynomial_mem_R_73Sub e g⟩

theorem opMon_smul (e : ℕ) (g : ℚ[X]) (m : RatFunc ℚ) :
    opMon prm e g • m = evenT^[e] (m * algebraMap ℚ[X] (RatFunc ℚ) g) := by
  rw [R_73op_smul_def]
  exact act_monomial _ _ _

/-! ### Simplicity: every nonzero element of `ℚ(X)` generates `X` -/

theorem exists_smul_eq_Xr {m : RatFunc ℚ} (hm : m ≠ 0) : ∃ b : (R_73 prm)ᵐᵒᵖ, b • m = Xr := by
  classical
  set p : ℚ[X] := m.num with hpdef
  set q : ℚ[X] := m.denom with hqdef
  have hp : p ≠ 0 := RatFunc.num_ne_zero hm
  obtain ⟨e, he⟩ : ∃ e : ℕ, p.natDegree < 2 ^ e := ⟨p.natDegree, Nat.lt_two_pow_self⟩
  set k : ℕ := 2 ^ e - p.natDegree with hkdef
  have hk1 : 1 ≤ k := by omega
  set c : ℚ := (p.leadingCoeff)⁻¹ with hcdef
  have hc : c * p.leadingCoeff = 1 :=
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)
  set g : ℚ[X] := Polynomial.C c * q * Polynomial.X ^ k with hgdef
  set f : ℚ[X] := Polynomial.C c * p * Polynomial.X ^ k with hfdef
  have hmq : m * algebraMap ℚ[X] (RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) p :=
    mul_denom_eq_num m
  have hmf : m * algebraMap ℚ[X] (RatFunc ℚ) g = algebraMap ℚ[X] (RatFunc ℚ) f := by
    rw [hgdef, hfdef, map_mul, map_mul, map_mul, map_mul,
      show m * (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) *
          algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ k))
        = (m * algebraMap ℚ[X] (RatFunc ℚ) q) *
          (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) *
            algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ k)) by ring, hmq]
    ring
  have hfc : ∀ d : ℕ, f.coeff d = if k ≤ d then c * p.coeff (d - k) else 0 := by
    intro d
    rw [hfdef, Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
  refine ⟨opMon prm e g, ?_⟩
  rw [opMon_smul, hmf, evenT_iterate_algebraMap, Xr]
  congr 1
  ext n
  rw [contract_iterate_coeff, hfc, Polynomial.coeff_X]
  have hpowpos : 0 < 2 ^ e := Nat.two_pow_pos e
  split_ifs with h h1 h2
  · -- `k ≤ n·2^e` and `n = 1`
    subst h1
    rw [Nat.one_mul, show 2 ^ e - k = p.natDegree by omega, Polynomial.coeff_natDegree, hc]
  · -- `k ≤ n·2^e` and `n ≠ 1`
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · omega
      · exact absurd rfl h1
    · have hmul : 2 * 2 ^ e ≤ n * 2 ^ e := Nat.mul_le_mul_right _ hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · -- `¬(k ≤ n·2^e)` but `n = 1`
    subst h2
    exact absurd (show k ≤ 1 * 2 ^ e by omega) h
  · rfl

/-! ### Bergman's module `M = span_{Bᵐᵒᵖ} {X}` -/

variable (prm) in
/-- **Bergman's `M`**: the `B`-submodule of `ℚ(X)` generated by `X`. -/
noncomputable def bergmanM : Submodule (R_73 prm)ᵐᵒᵖ (RatFunc ℚ) :=
  Submodule.span (R_73 prm)ᵐᵒᵖ {Xr}

theorem Xr_mem_bergmanM : Xr ∈ bergmanM prm := Submodule.mem_span_singleton_self Xr

theorem X_mul_mem_bergmanM (g : ℚ[X]) :
    algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X * g) ∈ bergmanM prm := by
  have h : opMon prm 0 g • Xr = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X * g) := by
    rw [opMon_smul, Function.iterate_zero_apply, Xr, ← map_mul]
  rw [← h]
  exact Submodule.smul_mem _ _ Xr_mem_bergmanM

/-! ### Faithfulness -/

variable (prm) in
theorem exists_mem_bergmanM_act_ne_zero {b : BergmanA} (hb : b ≠ 0) :
    ∃ m ∈ bergmanM prm, act m b ≠ 0 := by
  classical
  set S : Finset ℕ := b.support with hSdef
  have hSne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    exact fun h => hb (SkewPolynomial.support_eq_empty.mp h)
  set den : ℕ → ℚ[X] := fun i => (b.coeff i).denom with hden
  have hden0 : ∀ i, den i ≠ 0 := fun i => (b.coeff i).denom_ne_zero
  set P : ℚ[X] := ∏ i ∈ S, den i with hP
  set R : ℕ → ℚ[X] := fun i => (b.coeff i).num * ∏ l ∈ S.erase i, den l with hR
  have hkey : ∀ i : ℕ, algebraMap ℚ[X] (RatFunc ℚ) P * b.coeff i
      = algebraMap ℚ[X] (RatFunc ℚ) (R i) := by
    intro i
    by_cases hi : i ∈ S
    · rw [hP, ← Finset.mul_prod_erase S den hi, hR, map_mul, map_mul]
      linear_combination (algebraMap ℚ[X] (RatFunc ℚ) (∏ l ∈ S.erase i, den l)) *
        mul_denom_eq_num (b.coeff i)
    · have h0 : b.coeff i = 0 := SkewPolynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero, hR]
      simp [h0]
  set j : ℕ := S.min' hSne with hjdef
  have hjS : j ∈ S := S.min'_mem hSne
  have hbj : b.coeff j ≠ 0 := SkewPolynomial.mem_support_iff.mp hjS
  have hRj : R j ≠ 0 := by
    rw [hR]
    exact mul_ne_zero (RatFunc.num_ne_zero hbj)
      (Finset.prod_ne_zero_iff.mpr fun l _ => hden0 l)
  set D : ℕ := S.sup (fun i => (R i).natDegree) with hD
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, D < 2 ^ n0 := ⟨D, Nat.lt_two_pow_self⟩
  set n : ℕ := max n0 j with hndef
  have hDn : D < 2 ^ n :=
    lt_of_lt_of_le hn0 (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hjn : j ≤ n := le_max_right _ _
  have hRjD : (R j).natDegree ≤ D := Finset.le_sup (f := fun i => (R i).natDegree) hjS
  set K : ℕ := 2 ^ n - (R j).natDegree with hK
  have hK1 : 1 ≤ K := by omega
  refine ⟨algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ K * P), ?_, ?_⟩
  · rw [show Polynomial.X ^ K * P = Polynomial.X * (Polynomial.X ^ (K - 1) * P) by
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega]
    exact X_mul_mem_bergmanM _
  · have hterm : ∀ i : ℕ,
        evenT^[i] (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ K * P) * b.coeff i)
          = algebraMap ℚ[X] (RatFunc ℚ)
              ((Polynomial.contract 2)^[i] (R i * Polynomial.X ^ K)) := by
      intro i
      have hstep : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ K * P) * b.coeff i
          = algebraMap ℚ[X] (RatFunc ℚ) (R i * Polynomial.X ^ K) := by
        rw [map_mul, map_mul,
          show algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ K) *
              algebraMap ℚ[X] (RatFunc ℚ) P * b.coeff i
            = (algebraMap ℚ[X] (RatFunc ℚ) P * b.coeff i) *
              algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ K) by ring, hkey i]
      rw [hstep, evenT_iterate_algebraMap]
    rw [act_eq_sum _ b Finset.Subset.rfl, Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum]
    intro hzero
    have hFzero : (∑ i ∈ S, (Polynomial.contract 2)^[i] (R i * Polynomial.X ^ K)) = 0 :=
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (by rw [hzero, map_zero])
    have hcoeff := congrArg (fun u => u.coeff (2 ^ (n - j))) hFzero
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    have hgen : ∀ i : ℕ, K ≤ 2 ^ (n - j + i) →
        ((Polynomial.contract 2)^[i] (R i * Polynomial.X ^ K)).coeff (2 ^ (n - j))
          = (R i).coeff (2 ^ (n - j + i) - K) := by
      intro i hi
      obtain ⟨d, hd⟩ : ∃ d, 2 ^ (n - j + i) = d + K := ⟨2 ^ (n - j + i) - K, by omega⟩
      rw [contract_iterate_coeff, ← pow_add, hd, Polynomial.coeff_mul_X_pow, Nat.add_sub_cancel]
    have hjj : n - j + j = n := by omega
    rw [Finset.sum_eq_single j ?_ ?_] at hcoeff
    · rw [hgen j (by rw [hjj]; omega), hjj, show 2 ^ n - K = (R j).natDegree by omega,
        Polynomial.coeff_natDegree] at hcoeff
      exact (Polynomial.leadingCoeff_ne_zero.mpr hRj) hcoeff
    · intro i hi hij
      have hji : j < i := lt_of_le_of_ne (S.min'_le i hi) (Ne.symm hij)
      have hle : 2 ^ (n + 1) ≤ 2 ^ (n - j + i) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      have hRi : (R i).natDegree ≤ D := Finset.le_sup (f := fun i => (R i).natDegree) hi
      rw [hgen i (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    · intro hjnot
      exact absurd hjS hjnot

/-! ### `PROP_000074` on the right -/

variable (prm) in
theorem isAtom_bergmanM : IsAtom (bergmanM prm) := by
  constructor
  · intro h
    exact Xr_ne_zero (by simpa [h] using Xr_mem_bergmanM (prm := prm))
  · intro N hN
    by_contra hNbot
    obtain ⟨m, hmN, hm0⟩ : ∃ m ∈ N, m ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hNbot (Submodule.eq_bot_iff N |>.mpr hcon)
    obtain ⟨c, hc⟩ := exists_smul_eq_Xr hm0
    have hXN : Xr ∈ N := hc ▸ N.smul_mem c hmN
    have hle : bergmanM prm ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hXN)
    exact absurd (le_antisymm hN.le hle) hN.ne

/-- **`RING_000073` is right primitive** — Bergman's Proposition 1 for `B` itself.  `M` is a
faithful simple right `B`-module. -/
@[dart_ring_property]
theorem P_74_right_R_73 (prm : R_73.Param) : P_74.right (R_73 prm) := by
  refine ⟨↥(bergmanM prm), inferInstance, inferInstance, ?_, ⟨fun {b₁ b₂} h => ?_⟩⟩
  · exact isSimpleModule_iff_isAtom.mpr (isAtom_bergmanM prm)
  · by_contra hne
    have hb : R_73toA b₁.unop - R_73toA b₂.unop ≠ 0 := by
      intro h0
      exact hne (MulOpposite.unop_injective (R_73toA_injective (sub_eq_zero.mp h0)))
    obtain ⟨m, hm, hact⟩ := exists_mem_bergmanM_act_ne_zero prm hb
    refine hact ?_
    have hval : b₁ • m = b₂ • m := congrArg Subtype.val (h ⟨m, hm⟩)
    rw [R_73op_smul_def, R_73op_smul_def] at hval
    rw [act_sub_right, hval, sub_self]

/-! ### `PROP_000074` on the left — Bergman's **Proposition 2**

`B` is *not* left primitive.  By `PrimitiveRing.exists_isMaximal_core_eq_bot` it suffices to show
that every maximal left ideal `I` of `B` has nonzero core, and Bergman does this by a dichotomy on
the left ideal `𝔞 = A·I` of `A` (a left PID).

* **Case 2, `1 ∈ 𝔞`.**  Then `1 = ∑ₖ aₖiₖ`; multiplying by a common denominator `x ∈ ℚ[X]` of the
  coefficients of the `aₖ` puts `x = ∑ₖ (x aₖ)iₖ` in `I`.  Since `B·d = d·B` for every nonzero
  constant `d` (`exists_mul_C_comm`, which needs `ν_n ∘ α = ν_n` as an equality of
  *multiplicities*), `x·B ⊆ B·x ⊆ I`, so `x ≠ 0` lies in the core.  Contrapositively: **`I`
  contains no nonzero polynomial constant** (`polyElt_notMem`), hence `1 ∉ 𝔞`
  (`exists_polyMul_mem`, the "saturation" of `𝔞`: every `a ∈ 𝔞` has `x·a ∈ I` for some
  `x ∈ ℚ[X] ∖ {0}`).

* **Case 1, `𝔞 = A·g` with `deg_Y g = d > 0`.**  Bergman compares *relativized `v`-degrees*; the
  proof below instead **reduces coefficients modulo `Φ_p`** for some `p ∈ S`.  Clearing
  denominators, `γ_g = denomProd(g)·g` has polynomial coefficients, `Y`-degree `d`, and leading
  coefficient `L ≠ 0`; choose `p ∈ S` with `Φ_p ∤ L` (`L` has only finitely many cyclotomic
  factors, and `S` is infinite), so the
  reduction `π(γ_g) ∈ k_p[Y; ᾱ]` still has degree exactly `d`.  Since `Φ_p ∉ I`, maximality gives
  `1 = i + c·Φ_p` with `i ∈ I`; clearing the denominators of `c` by `P` — which is prime to `Φ_p`
  *because `c ∈ B`* — gives `δ ∈ ℚ[X][Y; α]` with `π(δ) = P̄ ≠ 0` of degree `0`, and
  `polyToA δ = P·i`.  Writing `i = a·g` and moving the constant `denomProd g` across `a`
  (`exists_clear`) turns this into `C x' · δ = γ' · γ_g` inside `ℚ[X][Y; α]`.  Splitting off the
  exact power of `Φ_p` from both sides (`exists_primPart`, `primPart_unique`) cancels it, and
  applying `π` gives `deg 0 = deg π(γ'') + d ≥ d ≥ 1` — a contradiction.

The reduction replaces Bergman's "the relativized `v`-degree is additive" by "`π` is a ring
homomorphism into a skew polynomial ring over a domain", and the finiteness-of-bad-places argument
by "only finitely many `Φ_p` divide `L`". -/

/-- **Only finitely many `Φ_n` divide a nonzero polynomial**, so, `S` being infinite, some
`Φ_n` with `n ∈ S` does not divide it.  (Every such `n` is the order of a complex root of `L`.) -/
theorem exists_mem_not_cyclotomic_dvd {L : ℚ[X]} (hL : L ≠ 0) :
    ∃ n ∈ prm.S, ¬ cyclotomic n ℚ ∣ L := by
  classical
  by_contra! h
  refine prm.infinite (Set.Finite.subset
    ((L.map (algebraMap ℚ ℂ)).roots.toFinset.image orderOf).finite_toSet fun n hn => ?_)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n (prm.pos hn).ne'⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ζ, ?_, hζ.eq_orderOf.symm⟩)
  rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hL)]
  obtain ⟨q, hq⟩ := h n hn
  rw [hq, Polynomial.map_mul, map_cyclotomic]
  exact root_mul_right_of_isRoot _ (hζ.isRoot_cyclotomic (prm.pos hn))

variable (prm) in
/-- A polynomial, viewed as a constant of `B`. -/
noncomputable def polyElt (u : ℚ[X]) : R_73 prm :=
  ⟨polyToA (SkewPolynomial.C u), polyToA_mem_R_73Sub _⟩

@[simp] theorem R_73toA_polyElt (u : ℚ[X]) :
    R_73toA (polyElt prm u) = SkewPolynomial.C (qToRat u) := polyToA_C u

/-- An element of `A` known to lie in `B`, viewed as an element of `B`. -/
noncomputable def subElt (a : BergmanA) (h : a ∈ R_73Sub prm) : R_73 prm := ⟨a, h⟩

@[simp] theorem R_73toA_subElt (a : BergmanA) (h : a ∈ R_73Sub prm) :
    R_73toA (subElt a h) = a := rfl

variable (prm) in
/-- An element of `ℚ[X][Y; α]`, viewed as an element of `B`. -/
noncomputable def polyEltY (γ : SkewPolynomial ℚ[X]) : R_73 prm :=
  ⟨polyToA γ, polyToA_mem_R_73Sub γ⟩

@[simp] theorem R_73toA_polyEltY (γ : SkewPolynomial ℚ[X]) :
    R_73toA (polyEltY prm γ) = polyToA γ := rfl

theorem polyElt_ne_zero {u : ℚ[X]} (hu : u ≠ 0) : polyElt prm u ≠ 0 := fun h => by
  have h0 : (SkewPolynomial.C (qToRat u) : BergmanA) = 0 := by
    rw [← R_73toA_polyElt, h, map_zero]
  exact qToRat_ne_zero hu (SkewPolynomial.C_eq_zero.mp h0)

theorem phi_ratFunc_injective :
    Function.Injective (SkewPolynomial.φ : RatFunc ℚ →+* RatFunc ℚ) := by
  rw [phi_eq_alphaRat]; exact alphaRat_injective

/-- `A = ℚ(X)[Y; α]` is a left principal ideal ring (Ore 1933; Bergman, p. 473). -/
theorem bergmanA_isPrincipalIdealRing : IsPrincipalIdealRing BergmanA :=
  SkewPolynomial.isPrincipalIdealRing_of_injective (D := RatFunc ℚ) phi_ratFunc_injective

/-- `𝔞 = A·I`, the left ideal of `A` generated by a left ideal `I` of `B`. -/
noncomputable def bergJ (I : Ideal (R_73 prm)) : Ideal BergmanA :=
  Ideal.span (R_73toA '' (I : Set (R_73 prm)))

theorem R_73toA_mem_bergJ {I : Ideal (R_73 prm)} {i : R_73 prm} (hi : i ∈ I) : R_73toA i ∈ bergJ I :=
  Ideal.subset_span ⟨i, hi, rfl⟩

/-- **`𝔞 = A·I` is the `ℚ[X]`-saturation of `I`.**  Every element of `A·I` becomes an element of
`I` after multiplication on the left by a suitable nonzero polynomial constant.  (This is
Bergman's "multiply by a sufficiently large product of the `x_v`", with the product replaced by a
common denominator; the `smul` step of the induction is `exists_clear`.) -/
theorem exists_polyMul_mem (I : Ideal (R_73 prm)) {a : BergmanA} (ha : a ∈ bergJ I) :
    ∃ (u : ℚ[X]) (i : R_73 prm), u ≠ 0 ∧ i ∈ I ∧
      SkewPolynomial.C (qToRat u) * a = R_73toA i := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨1, i, one_ne_zero, hi, by rw [map_one, SkewPolynomial.C_1, one_mul]⟩
  · exact ⟨1, 0, one_ne_zero, I.zero_mem, by rw [mul_zero, map_zero]⟩
  · rintro a₁ a₂ - - ⟨u₁, i₁, hu₁, hi₁, h₁⟩ ⟨u₂, i₂, hu₂, hi₂, h₂⟩
    refine ⟨u₁ * u₂, polyElt prm u₂ * i₁ + polyElt prm u₁ * i₂, mul_ne_zero hu₁ hu₂,
      I.add_mem (I.mul_mem_left _ hi₁) (I.mul_mem_left _ hi₂), ?_⟩
    calc SkewPolynomial.C (qToRat (u₁ * u₂)) * (a₁ + a₂)
        = SkewPolynomial.C (qToRat u₂) * (SkewPolynomial.C (qToRat u₁) * a₁)
          + SkewPolynomial.C (qToRat u₁) * (SkewPolynomial.C (qToRat u₂) * a₂) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, C_qToRat_mul_C_qToRat, C_qToRat_mul_C_qToRat,
            mul_comm u₂ u₁]
      _ = R_73toA (polyElt prm u₂ * i₁ + polyElt prm u₁ * i₂) := by
          rw [h₁, h₂, map_add, map_mul, map_mul, R_73toA_polyElt, R_73toA_polyElt]
  · rintro c a - ⟨u, i, hu, hi, h⟩
    obtain ⟨u', γ, hu', hγ⟩ := exists_clear u hu c
    refine ⟨u', polyEltY prm γ * i, hu', I.mul_mem_left _ hi, ?_⟩
    rw [smul_eq_mul, ← mul_assoc, hγ, mul_assoc, h, map_mul, R_73toA_polyEltY]

/-- **Bergman's Case 2.**  A maximal left ideal with zero core contains no nonzero polynomial
constant: such a constant `x` would satisfy `x·B = B·x ⊆ I`, putting it in the core. -/
theorem polyElt_notMem {I : Ideal (R_73 prm)}
    (hcore : ∀ r : R_73 prm, r ≠ 0 → ∃ x : R_73 prm, r * x ∉ I)
    {u : ℚ[X]} (hu : u ≠ 0) : polyElt prm u ∉ I := by
  intro hmem
  obtain ⟨x, hx⟩ := hcore (polyElt prm u) (polyElt_ne_zero hu)
  refine hx ?_
  obtain ⟨b', hb', hcomm⟩ := exists_mul_C_comm hu x.property
  have hval : polyElt prm u * x = subElt b' hb' * polyElt prm u := by
    refine R_73toA_injective ?_
    rw [map_mul, map_mul, R_73toA_polyElt, R_73toA_subElt]
    exact hcomm
  rw [hval]
  exact I.mul_mem_left _ hmem

/-- **`RING_000073` is not left primitive** — Bergman's Proposition 2 for `B` itself. -/
@[dart_ring_property]
theorem not_P_74_left_R_73 (prm : R_73.Param) : ¬ P_74.left (R_73 prm) := by
  classical
  have := bergmanA_isPrincipalIdealRing
  intro hprim
  obtain ⟨I, hImax, hcore⟩ := PrimitiveRing.exists_isMaximal_core_eq_bot hprim
  -- (1) `I` contains no nonzero polynomial constant.
  have hnopoly : ∀ u : ℚ[X], u ≠ 0 → polyElt prm u ∉ I := fun u hu => polyElt_notMem hcore hu
  -- (2) hence `1 ∉ A·I`.
  have hone : (1 : BergmanA) ∉ bergJ I := by
    intro h1
    obtain ⟨u, i, hu, hi, heq⟩ := exists_polyMul_mem I h1
    rw [mul_one] at heq
    exact hnopoly u hu (by
      rwa [show polyElt prm u = i from R_73toA_injective (by rw [R_73toA_polyElt, heq])])
  -- (3) `I ≠ ⊥`, because `Y` is not invertible in `B`.
  have hInebot : I ≠ ⊥ := by
    intro hI
    have hcoatom : IsCoatom I := Ideal.isMaximal_def.mp hImax
    set Yelt : R_73 prm := subElt SkewPolynomial.X Y_mem_R_73Sub with hYelt
    have hXne : (SkewPolynomial.X : BergmanA) ≠ 0 := by
      intro h
      have := SkewPolynomial.coeff_X_one (R := RatFunc ℚ)
      rw [h] at this
      exact one_ne_zero this.symm
    have hYne : Yelt ≠ 0 := fun h => hXne (congrArg R_73toA h)
    have htop : Ideal.span {Yelt} = ⊤ := by
      refine hcoatom.2 _ ?_
      rw [hI, bot_lt_iff_ne_bot]
      intro h0
      exact hYne (by simpa using (Submodule.span_eq_bot.mp h0) Yelt rfl)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (htop ▸ (Submodule.mem_top : (1 : R_73 prm) ∈ ⊤))
    rw [smul_eq_mul] at hc
    have hA : R_73toA c * (SkewPolynomial.X : BergmanA) = 1 := by
      have h2 : R_73toA (c * Yelt) = R_73toA (1 : R_73 prm) := by rw [hc]
      rwa [map_mul, map_one, hYelt, R_73toA_subElt] at h2
    have hcne : R_73toA c ≠ 0 := by
      intro h
      rw [h, zero_mul] at hA
      exact one_ne_zero hA.symm
    have := SkewPolynomial.natDegree_mul (R := RatFunc ℚ) phi_ratFunc_injective hcne hXne
    rw [hA, SkewPolynomial.natDegree_one, SkewPolynomial.natDegree_X] at this
    omega
  -- (4) `A·I = A·g` with `g ≠ 0`.
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (bergJ I)).principal
  have hgne : g ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi, hine⟩ : ∃ i ∈ I, i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hInebot (Submodule.eq_bot_iff I |>.mpr hcon)
    have : R_73toA i ∈ bergJ I := R_73toA_mem_bergJ hi
    rw [hg, Submodule.span_zero_singleton, Submodule.mem_bot] at this
    exact hine (R_73toA_injective (by rw [this, map_zero]))
  -- (5) `d = deg_Y g ≥ 1`, else `g` is a unit and `1 ∈ A·I`.
  have hd : 1 ≤ SkewPolynomial.natDegree g := by
    by_contra hlt
    have h0 : SkewPolynomial.natDegree g = 0 := by omega
    obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : RatFunc ℚ, c₀ = SkewPolynomial.coeff g 0 := ⟨_, rfl⟩
    have hgC : g = SkewPolynomial.C c₀ := by
      rw [hc₀def]; exact SkewPolynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : c₀ ≠ 0 := fun h => hgne (by rw [hgC, h, SkewPolynomial.C_0])
    refine hone ?_
    rw [hg]
    refine Submodule.mem_span_singleton.mpr ⟨SkewPolynomial.C c₀⁻¹, ?_⟩
    rw [smul_eq_mul, hgC, ← SkewPolynomial.C_mul, inv_mul_cancel₀ hc0, SkewPolynomial.C_1]
  set d : ℕ := SkewPolynomial.natDegree g with hddef
  -- (6) clear the denominators of `g`.
  obtain ⟨γg, hγg⟩ := exists_polyClear g
  have hγgcoeff : ∀ j, qToRat (SkewPolynomial.coeff γg j)
      = qToRat (denomProd g) * SkewPolynomial.coeff g j := fun j => by
    rw [← coeff_polyToA, hγg, coeff_C_mul]
  have hγgtop : SkewPolynomial.coeff γg d ≠ 0 := by
    intro h
    have := hγgcoeff d
    rw [h, map_zero] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact qToRat_ne_zero (denomProd_ne_zero g) h1
    · exact SkewPolynomial.leadingCoeff_ne_zero hgne h1
  have hγghi : ∀ j, d < j → SkewPolynomial.coeff γg j = 0 := by
    intro j hj
    refine qToRat_injective ?_
    rw [hγgcoeff, SkewPolynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero, map_zero]
  -- (7) choose `p = 2m+1 ∈ S` with `Φ_p ∤ leadingCoeff γg`.
  obtain ⟨p, hpS, hLp⟩ := exists_mem_not_cyclotomic_dvd (prm := prm) hγgtop
  obtain ⟨m, rfl⟩ := prm.odd p hpS
  have hLnd : ¬ oddCyc m ∣ SkewPolynomial.coeff γg d := hLp
  -- (8) `Φ_p ∉ I`, so maximality writes `1 = i + c·Φ_p`.
  have hΦ0 : oddCyc m ≠ 0 := oddCyc_ne_zero m
  have hsup : I ⊔ Ideal.span {polyElt prm (oddCyc m)} = ⊤ := by
    by_contra hne
    exact hnopoly (oddCyc m) hΦ0
      ((hImax.eq_of_le hne le_sup_left) ▸
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  obtain ⟨i, hi, z, hz, hiz⟩ := Submodule.mem_sup.mp
    (hsup ▸ (Submodule.mem_top : (1 : R_73 prm) ∈ ⊤))
  obtain ⟨c, hcz⟩ := Submodule.mem_span_singleton.mp hz
  rw [smul_eq_mul] at hcz
  -- `ι i = 1 - ι c · Φ_p`
  have hiA : R_73toA i = 1 - R_73toA c * SkewPolynomial.C (qToRat (oddCyc m)) := by
    refine eq_sub_of_add_eq ?_
    rw [← R_73toA_polyElt, ← map_mul, hcz, ← map_add, hiz, map_one]
  -- (9) clear the denominators of `c`; the multiplier is prime to `Φ_p` since `c ∈ B`.
  have hPnd : ¬ oddCyc m ∣ denomProd (R_73toA c) := not_dvd_denomProd c.property hpS
  obtain ⟨γc, hγc⟩ := exists_polyClear (R_73toA c)
  obtain ⟨δ, hδdef⟩ : ∃ δ : SkewPolynomial ℚ[X], δ = SkewPolynomial.C (denomProd (R_73toA c))
      - γc * SkewPolynomial.C (oddCyc m) := ⟨_, rfl⟩
  have hδA : polyToA δ
      = SkewPolynomial.C (qToRat (denomProd (R_73toA c))) * R_73toA i := by
    rw [hδdef, map_sub, polyToA_C, map_mul, polyToA_C, hγc, hiA, mul_sub, mul_one, ← mul_assoc]
  have hδred : redY m δ = SkewPolynomial.C (cycRes m (denomProd (R_73toA c))) := by
    rw [hδdef, map_sub, redY_C, map_mul, redY_C, cycRes_oddCyc, SkewPolynomial.C_0, mul_zero,
      sub_zero]
  have hδredne : redY m δ ≠ 0 := by
    rw [hδred]
    simpa using cycRes_ne_zero hPnd
  -- (10) write `ι i = a·g` and move `denomProd g` across `a`.
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg ▸ R_73toA_mem_bergJ hi)
  rw [smul_eq_mul] at ha
  obtain ⟨x', γ', hx', hγ'⟩ := exists_clear (denomProd g) (denomProd_ne_zero g)
    (SkewPolynomial.C (qToRat (denomProd (R_73toA c))) * a)
  have hkey : SkewPolynomial.C x' * δ = γ' * γg := by
    refine polyToA_injective ?_
    rw [map_mul, map_mul, polyToA_C, hδA, ← ha,
      ← mul_assoc (SkewPolynomial.C (qToRat (denomProd (R_73toA c)))) a g,
      ← mul_assoc (SkewPolynomial.C (qToRat x')) _ g, hγ', mul_assoc, ← hγg]
  -- (11) split off the exact power of `Φ_p` from both sides and cancel it.
  obtain ⟨e, x'', hx'e, hx''⟩ := exists_pow_mul_not_dvd (oddCyc_prime m) x' hx'
  have hγgred : redY m γg ≠ 0 := fun h0 => hLnd ((redY_eq_zero_iff m).mp h0 d)
  have hδne : δ ≠ 0 := fun h0 => hδredne (by rw [h0, map_zero])
  have hγ'ne : γ' ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hkey
    rcases mul_eq_zero.mp hkey with h | h
    · exact hx' (SkewPolynomial.C_eq_zero.mp h)
    · exact hδne h
  obtain ⟨t, γ'', hγ't, hγ''⟩ := exists_primPart m hγ'ne
  have hLfac : SkewPolynomial.C x' * δ
      = SkewPolynomial.C (oddCyc m) ^ e * (SkewPolynomial.C x'' * δ) := by
    rw [hx'e, ← mul_assoc, ← SkewPolynomial.C_pow, ← SkewPolynomial.C_mul]
  have hRfac : γ' * γg = SkewPolynomial.C (oddCyc m) ^ t * (γ'' * γg) := by
    rw [hγ't, mul_assoc]
  have hunL : redY m (SkewPolynomial.C x'' * δ) ≠ 0 := by
    rw [map_mul, redY_C]
    exact mul_ne_zero (by simpa using cycRes_ne_zero hx'') hδredne
  have hunR : redY m (γ'' * γg) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hγ'' hγgred
  obtain ⟨-, hcancel⟩ := primPart_unique m (by rw [← hLfac, hkey, hRfac]) hunL hunR
  -- (12) degrees: `0 = deg π(γ'') + d ≥ 1`.
  have hπ := congrArg (redY m) hcancel
  rw [map_mul, map_mul, redY_C, hδred] at hπ
  have hdegR : SkewPolynomial.natDegree (redY m γg) = d := by
    refine le_antisymm (SkewPolynomial.natDegree_le_iff.mpr fun j hj => ?_)
      (SkewPolynomial.le_natDegree_of_ne_zero (by
        rw [coeff_redY]; exact cycRes_ne_zero hLnd))
    rw [coeff_redY, hγghi j hj, map_zero]
  have hφk : Function.Injective (SkewPolynomial.φ : CycloRes m →+* CycloRes m) := by
    rw [phi_cycloRes]; exact expandRes_injective m
  have hzero : SkewPolynomial.natDegree (redY m γ'' * redY m γg) = 0 := by
    rw [← hπ, ← SkewPolynomial.C_mul, SkewPolynomial.natDegree_C]
  rw [SkewPolynomial.natDegree_mul hφk hγ'' hγgred, hdegR] at hzero
  omega

end R_73

end DartLean
