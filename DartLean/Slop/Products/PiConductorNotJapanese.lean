module

public import DartLean.Slop.Products.UltrafilterPiPrime
public import DartLean.Slop.CommutativeAlgebra.CuspSubalgebra
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

namespace DartLean

/-!
# Products of curve germs of growing multiplicity: a domain quotient that is not N-1

Fix a field `K` and an integrally closed `K`-algebra domain `A` with an element `t` and
`K`-linear "coefficient" maps `coeff n : A → K` (`A = K[t]` or `K⟦t⟧`), such that
`coeff n (a·tᵏ) = [n = k]·a` and `tᴺ ∣ f` kills `coeff n f` for `n < N`.  For `i ∈ ℕ` let
`kᵢ = ⌊log₂(i+1)⌋`, `mᵢ = 2^{kᵢ}`, and let `Sᵢ ⊆ A` be a subalgebra of *multiplicity* `mᵢ`
(`tᵐⁱ ∈ Sᵢ` and `s - coeff 0 s ∈ tᵐⁱ A` for `s ∈ Sᵢ`) with *conductor exponent* `cᵢ`
(`t^{cᵢ}·A ⊆ Sᵢ`).  The data are bundled in `Datum`; the instances are the polynomial cusps
`K + tᵐⁱK[t]` (`cᵢ = mᵢ`, `R_208/PiCuspNotJapaneseQ.lean`) and the complete branches
`ℚ⟦t^{mᵢ}, t^{mᵢ+1}⟧` (`cᵢ = mᵢ²`, `R_104/PiBranchNotJapaneseQ.lean`).

For a non-principal ultrafilter `𝒰`, `A = (∏ᵢSᵢ) ⧸ nilGerm 𝒰` is a domain whose integral closure
in `Frac A` is not a finite `A`-module (`not_module_finite_integralClosure`), so it is not
Japanese (`not_isJapanese_Aq`):

* the elements `bₙ = [t^{cₙᵢ}]`, `cₙᵢ = 2^{kᵢ-(n+1)}`, are integral (`bₙ^{2^{n+1}} ∈ ∏ᵢSᵢ`);
* `y = [t^{cᵢ}]` has `y·x` in the conductor germ ideal `𝔮` for every integral `x`
  (clear denominators coordinatewise and use that `A` is integrally closed);
* if the integral closure were `Σ_{l<m} A·xₗ`, then `y·bₙ ≡ Σₗ εₙₗ·(y·xₗ)` modulo the germ of
  `t^{cᵢ+mᵢ}A`, with `εₙₗ` a sequence of constants (coordinatewise constant terms).  In each
  coordinate the `m+1` vectors `(εₙₗ(i))ₗ`, `n ≤ m`, are linearly dependent over `K`, and the
  resulting combination `Σₙ cₙ(i)·t^{cᵢ+cₙᵢ}` would be divisible by `t^{cᵢ+mᵢ}`, forcing every
  `cₙ(i) = 0` (distinct exponents `< cᵢ + mᵢ`).
-/

namespace PiConductor

open Filter UPi

/-! ## The exponents -/

/-- The level `kᵢ = ⌊log₂(i+1)⌋`, chosen so that the `i`-th multiplicity `2^{kᵢ}` is `≤ i + 1`;
`kᵢ → ∞`. -/
def kk (i : ℕ) : ℕ := Nat.log 2 (i + 1)

/-- The multiplicity of the `i`-th factor, `2^{kᵢ}`: chosen so that every exponent computation
below is about powers of two. -/
def mlt (i : ℕ) : ℕ := 2 ^ kk i

theorem mlt_pos (i : ℕ) : 0 < mlt i := pow_pos (by norm_num) _

/-- The exponent `cₙᵢ = 2^{kᵢ-(n+1)}`. -/
def cv (n : ℕ) (i : ℕ) : ℕ := 2 ^ (kk i - (n + 1))

theorem pow_cv_dvd (n : ℕ) (i : ℕ) : mlt i ∣ 2 ^ (n + 1) * cv n i := by
  have hrw : 2 ^ (n + 1) * cv n i = 2 ^ ((n + 1) + (kk i - (n + 1))) := by
    rw [cv, ← pow_add]
  rw [hrw, mlt]
  exact pow_dvd_pow 2 (by omega)

theorem cv_lt_mlt {n : ℕ} {i : ℕ} (hi : 1 ≤ kk i) : cv n i < mlt i := by
  rw [cv, mlt]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The exponents `cₙᵢ` are pairwise distinct once `i` is large. -/
theorem cv_ne {n n' : ℕ} (hne : n ≠ n') {i : ℕ} (hi : n + 1 ≤ kk i)
    (hi' : n' + 1 ≤ kk i) : cv n i ≠ cv n' i := by
  rw [cv, cv]
  intro h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

/-- A fixed non-principal ultrafilter on the index set. -/
noncomputable def Uf : Ultrafilter ℕ := hyperfilter ℕ

/-- Cofinite tails are `𝒰`-large — the only use of non-principality. -/
theorem tail_mem_Uf (n : ℕ) : {i : ℕ | n ≤ kk i} ∈ Uf := by
  refine Filter.mem_hyperfilter_of_finite_compl ?_
  refine (Set.finite_Iio (2 ^ n)).subset fun i hi => ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, kk] at hi
  have := Nat.lt_pow_of_log_lt (b := 2) (by norm_num) hi
  exact Set.mem_Iio.mpr (Nat.lt_of_succ_lt this)

/-- Linear dependence of `m + 1` vectors in `K^m`. -/
theorem exists_dependence (m : ℕ) {K : Type} [Field K]
    (v : Fin (m + 1) → Fin m → K) :
    ∃ c : Fin (m + 1) → K, (∃ n, c n ≠ 0) ∧ ∀ l, ∑ n, c n * v n l = 0 := by
  have hnot : ¬ LinearIndependent K v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, n, hn⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨g, ⟨n, hn⟩, fun l => ?_⟩
  have := congrFun hg l
  simpa [Finset.sum_apply] using this

/-! ## The data -/

/-- An ambient `K`-algebra `A` with a uniformizer-like element `t` and coefficient functionals,
together with a family of subalgebras `S i` of multiplicity `mlt i` and conductor exponent
`cc i`. -/
structure Datum (K A : Type) [Field K] [CommRing A] [Algebra K A] where
  /-- The variable. -/
  t : A
  /-- The coefficient functionals. -/
  coeff : ℕ → A →ₗ[K] K
  coeff_C_mul_t_pow (a : K) (k n : ℕ) :
    coeff n (algebraMap K A a * t ^ k) = if n = k then a else 0
  coeff_eq_zero_of_dvd {N : ℕ} {f : A} : t ^ N ∣ f → ∀ n < N, coeff n f = 0
  /-- The factors. -/
  S : ℕ → Subalgebra K A
  /-- The conductor exponents. -/
  cc : ℕ → ℕ
  t_pow_mlt_mem (i : ℕ) : t ^ mlt i ∈ S i
  t_pow_cc_mul_mem (i : ℕ) (r : A) : t ^ cc i * r ∈ S i
  t_pow_mlt_dvd_sub (i : ℕ) {s : A} : s ∈ S i → t ^ mlt i ∣ s - algebraMap K A (coeff 0 s)

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (D : Datum K A)

namespace Datum

theorem t_pow_ne_zero (k : ℕ) : D.t ^ k ≠ 0 := by
  intro h
  have := D.coeff_C_mul_t_pow 1 k k
  simp [h] at this

/-- The `i`-th factor `Sᵢ` as a type.  Deliberately a `def` rather than an `abbrev`: instance
search on the quotient of `∏ᵢSᵢ` times out if it sees the subalgebra coercion. -/
def Sr (i : ℕ) : Type := ↥(D.S i)

noncomputable instance (i : ℕ) : CommRing (D.Sr i) := inferInstanceAs (CommRing ↥(D.S i))

noncomputable instance (i : ℕ) : Algebra K (D.Sr i) := inferInstanceAs (Algebra K ↥(D.S i))

instance [IsDomain A] (i : ℕ) : IsDomain (D.Sr i) := inferInstanceAs (IsDomain ↥(D.S i))

/-- The inclusion `Sᵢ ↪ A`. -/
noncomputable def srVal (i : ℕ) : D.Sr i →+* A := (D.S i).val.toRingHom

theorem srVal_mem (i : ℕ) (z : D.Sr i) : D.srVal i z ∈ D.S i :=
  Subtype.property (p := (· ∈ D.S i)) z

/-- The standing product `∏_{i ∈ ℕ} Sᵢ`. -/
abbrev Pr : Type := ∀ i : ℕ, D.Sr i

/-- Reading off the `i`-th coordinate of an element of `∏ᵢSᵢ` in `A`. -/
noncomputable def cf (i : ℕ) : D.Pr →+* A := (D.srVal i).comp (Pi.evalRingHom _ i)

theorem cf_apply (i : ℕ) (w : D.Pr) : D.cf i w = D.srVal i (w i) := rfl

theorem cf_eq_zero {i : ℕ} {w : D.Pr} : D.cf i w = 0 ↔ w i = 0 :=
  ⟨fun h => Subtype.val_injective (p := (· ∈ D.S i)) h, fun h => by rw [cf_apply, h, map_zero]⟩

/-! ## Monomial elements of the product -/

/-- The element of `∏ᵢSᵢ` whose `i`-th coordinate is `t^{e i}`. -/
noncomputable def mono (e : ℕ → ℕ) (he : ∀ i, D.t ^ e i ∈ D.S i) : D.Pr :=
  fun i => (⟨D.t ^ e i, he i⟩ : ↥(D.S i))

theorem cf_mono (e : ℕ → ℕ) (he : ∀ i, D.t ^ e i ∈ D.S i) (i : ℕ) :
    D.cf i (D.mono e he) = D.t ^ e i := rfl

theorem t_pow_mem {i e : ℕ} (he : D.cc i ≤ e) : D.t ^ e ∈ D.S i := by
  have := D.t_pow_cc_mul_mem i (D.t ^ (e - D.cc i))
  rwa [← pow_add, Nat.add_sub_cancel' he] at this

/-- The conductor element `y = [t^{cᵢ}]`. -/
noncomputable def cnd : D.Pr := D.mono D.cc fun _ => D.t_pow_mem le_rfl

theorem cf_cnd (i : ℕ) : D.cf i D.cnd = D.t ^ D.cc i := rfl

/-- `y·bₙ = [t^{cᵢ + cₙᵢ}]`. -/
noncomputable def numer (n : ℕ) : D.Pr :=
  D.mono (fun i => D.cc i + cv n i) fun _ => D.t_pow_mem (Nat.le_add_right _ _)

theorem cf_numer (n : ℕ) (i : ℕ) : D.cf i (D.numer n) = D.t ^ (D.cc i + cv n i) := rfl

/-- `bₙ^{2^{n+1}} = [t^{2^{n+1}cₙᵢ}]`, an honest element of `∏ᵢSᵢ` (the exponent is a multiple of
`mᵢ`, and `t^{mᵢ} ∈ Sᵢ`). -/
noncomputable def bpow (n : ℕ) : D.Pr := D.mono (fun i => 2 ^ (n + 1) * cv n i) fun i => by
  obtain ⟨k, hk⟩ := pow_cv_dvd n i
  rw [hk, pow_mul]
  exact pow_mem (D.t_pow_mlt_mem i) k

theorem cf_bpow (n : ℕ) (i : ℕ) : D.cf i (D.bpow n) = D.t ^ (2 ^ (n + 1) * cv n i) := rfl

/-! ## The germ ideals -/

/-- The `i`-th ideal `t^e·A ∩ Sᵢ`. -/
noncomputable def tI (e : ℕ → ℕ) (i : ℕ) : Ideal (D.Sr i) :=
  Ideal.comap (D.srVal i) (Ideal.span {D.t ^ e i})

theorem mem_tI {e : ℕ → ℕ} {i : ℕ} {z : D.Sr i} : z ∈ D.tI e i ↔ D.t ^ e i ∣ D.srVal i z := by
  simp [tI, Ideal.mem_comap, Ideal.mem_span_singleton]

theorem tI_mul_le (e e' : ℕ → ℕ) (i : ℕ) :
    D.tI e i * D.tI e' i ≤ D.tI (fun i => e i + e' i) i := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_tI] at ha hb
  rw [mem_tI, map_mul, pow_add]
  exact mul_dvd_mul ha hb

/-- The nil-germ prime: the kernel of `∏ᵢSᵢ → ∏ᵢSᵢ/𝒰`. -/
noncomputable def Nl : Ideal D.Pr := nilGerm (R := D.Sr) Uf

theorem mem_Nl {z : D.Pr} : z ∈ D.Nl ↔ {i : ℕ | D.cf i z = 0} ∈ Uf := by
  simp only [Nl, mem_nilGerm, cf_eq_zero]

/-- The germ ideal of `(t^{e i}·A ∩ Sᵢ)ᵢ`. -/
noncomputable def germ (e : ℕ → ℕ) : Ideal D.Pr := germIdeal Uf (D.tI e)

theorem mem_germ {e : ℕ → ℕ} {z : D.Pr} : z ∈ D.germ e ↔ {i : ℕ | D.t ^ e i ∣ D.cf i z} ∈ Uf := by
  simp only [germ, mem_germIdeal, mem_tI, cf_apply]

/-- The conductor germ ideal `𝔮`. -/
noncomputable abbrev Cn : Ideal D.Pr := D.germ D.cc

/-- The multiplicity germ ideal. -/
noncomputable abbrev Mn : Ideal D.Pr := D.germ mlt

/-- The product germ ideal (`t^{mᵢ+cᵢ}`). -/
noncomputable abbrev Cn2 : Ideal D.Pr := D.germ fun i => mlt i + D.cc i

theorem Mn_mul_Cn_le : D.Mn * D.Cn ≤ D.Cn2 :=
  le_trans (germIdeal_mul_le _ _ _) (germIdeal_mono _ (D.tI_mul_le mlt D.cc))

theorem Nl_le_Cn2 : D.Nl ≤ D.Cn2 := nilGerm_le _ _

/-! ## Splitting an element of the product into a constant sequence and a multiplicity part -/

/-- The sequence of constants `(cᵢ)ᵢ`. -/
noncomputable def constSeq (c : ℕ → K) : D.Pr := fun i => algebraMap K (D.Sr i) (c i)

theorem cf_constSeq (c : ℕ → K) (i : ℕ) : D.cf i (D.constSeq c) = algebraMap K A (c i) := rfl

theorem constSeq_mul (c d : ℕ → K) : D.constSeq c * D.constSeq d = D.constSeq (c * d) := by
  funext i
  simp [constSeq]

theorem constSeq_sum {N : ℕ} (c : Fin N → ℕ → K) :
    ∑ n, D.constSeq (c n) = D.constSeq (∑ n, c n) := by
  funext i
  simp [constSeq, Finset.sum_apply]

theorem constSeq_zero : D.constSeq 0 = 0 := by
  funext i
  simp [constSeq]

/-- **Every element of `∏ᵢSᵢ` is a constant sequence plus an element of the multiplicity germ.**
Over a finite field the constant sequence could be taken `𝒰`-constant; in general it is kept as a
sequence, and the final step uses linear algebra instead of the pigeonhole. -/
theorem exists_constSeq_sub_mem (w : D.Pr) : ∃ c : ℕ → K, w - D.constSeq c ∈ D.Mn := by
  refine ⟨fun i => D.coeff 0 (D.cf i w), ?_⟩
  rw [mem_germ]
  refine Filter.mem_of_superset Filter.univ_mem fun i _ => ?_
  change D.t ^ mlt i ∣ D.cf i (w - D.constSeq _)
  rw [map_sub, cf_constSeq]
  exact D.t_pow_mlt_dvd_sub i (D.srVal_mem i (w i))

/-! ## The final coefficient comparison -/

/-- **A nontrivial constant-coefficient combination of the `[t^{cᵢ+cₙᵢ}]` escapes `Cn2`.** -/
theorem lincomb_notMem_Cn2 {N : ℕ} (c : Fin N → ℕ → K) (hc : ∀ i, ∃ n, c n i ≠ 0) :
    ∑ n, D.constSeq (c n) * D.numer (n : ℕ) ∉ D.Cn2 := by
  classical
  intro hmem
  rw [mem_germ] at hmem
  obtain ⟨i, hi1, hi2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem (tail_mem_Uf (N + 1)))
  have hiN : N + 1 ≤ kk i := hi2
  obtain ⟨n0, hn0⟩ := hc i
  have hcf : D.cf i (∑ n, D.constSeq (c n) * D.numer (n : ℕ)) =
      ∑ n : Fin N, algebraMap K A (c n i) * D.t ^ (D.cc i + cv n i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, cf_constSeq, cf_numer]
  have hlt : D.cc i + cv n0 i < mlt i + D.cc i := by
    have := cv_lt_mlt (n := n0) (i := i) (by omega)
    omega
  have hcoeff := D.coeff_eq_zero_of_dvd hi1 (D.cc i + cv n0 i) hlt
  rw [hcf, map_sum, Finset.sum_eq_single n0] at hcoeff
  · simp only [D.coeff_C_mul_t_pow, ↓reduceIte] at hcoeff
    exact hn0 hcoeff
  · intro n _ hn
    have hne : (n : ℕ) ≠ (n0 : ℕ) := fun h' => hn (Fin.ext h')
    have h1 := n.isLt
    have h2 := n0.isLt
    have hcv : cv n i ≠ cv n0 i := cv_ne hne (by omega) (by omega)
    have hneq : ¬ (D.cc i + cv n0 i = D.cc i + cv n i) := by omega
    simp only [D.coeff_C_mul_t_pow, hneq, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ n0) h


/-! ## The ultraproduct `A` -/

/-- The ultraproduct `A = (∏ᵢSᵢ)/𝒰`. -/
abbrev Aq : Type := D.Pr ⧸ D.Nl

/-- The quotient map. -/
noncomputable abbrev qk : D.Pr →+* D.Aq := Ideal.Quotient.mk D.Nl

/-- The fraction field of the ultraproduct. -/
abbrev Kq : Type := FractionRing D.Aq

theorem gq_injective : Function.Injective (algebraMap D.Aq D.Kq) :=
  IsFractionRing.injective D.Aq D.Kq

theorem cnd_ne_zero : D.qk D.cnd ≠ 0 := by
  intro h
  have hmem : D.cnd ∈ D.Nl := (Ideal.Quotient.eq_zero_iff_mem).mp h
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem (D.mem_Nl.mp hmem)
  exact D.t_pow_ne_zero _ hi

theorem gq_cnd_ne_zero : (algebraMap D.Aq D.Kq) (D.qk D.cnd) ≠ 0 :=
  fun h => D.cnd_ne_zero (D.gq_injective (by rw [h, map_zero]))

variable [IsDomain A]

instance : D.Nl.IsPrime := nilGerm_isPrime (R := D.Sr) Uf

instance instIsDomainAq : IsDomain D.Aq := Ideal.Quotient.isDomain _

theorem cnd_mem_nzd : D.qk D.cnd ∈ nonZeroDivisors D.Aq :=
  mem_nonZeroDivisors_of_ne_zero D.cnd_ne_zero

/-- The element `bₙ = [t^{cₙᵢ}] ∈ Frac A`. -/
noncomputable def bel (n : ℕ) : D.Kq :=
  IsLocalization.mk' D.Kq (D.qk (D.numer n)) ⟨D.qk D.cnd, D.cnd_mem_nzd⟩

theorem bel_mul_cnd (n : ℕ) :
    D.bel n * algebraMap D.Aq D.Kq (D.qk D.cnd) = algebraMap D.Aq D.Kq (D.qk (D.numer n)) :=
  IsLocalization.mk'_spec D.Kq (D.qk (D.numer n)) ⟨D.qk D.cnd, D.cnd_mem_nzd⟩

/-- **Every `bₙ` is integral over `A`**, of degree `2^{n+1}`. -/
theorem isIntegral_bel (n : ℕ) : IsIntegral D.Aq (D.bel n) := by
  have hkey : (D.numer n) ^ (2 ^ (n + 1)) = D.bpow n * D.cnd ^ (2 ^ (n + 1)) := by
    funext i
    apply Subtype.val_injective (p := (· ∈ D.S i))
    change D.cf i ((D.numer n) ^ (2 ^ (n + 1))) = D.cf i (D.bpow n * D.cnd ^ (2 ^ (n + 1)))
    rw [map_pow, cf_numer, ← pow_mul, map_mul, map_pow, cf_bpow, cf_cnd, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hkeyA : D.qk (D.numer n) ^ (2 ^ (n + 1)) = D.qk (D.bpow n) * D.qk D.cnd ^ (2 ^ (n + 1)) := by
    rw [← map_pow, ← map_pow, ← map_mul, hkey]
  have hb : D.bel n ^ (2 ^ (n + 1)) = (algebraMap D.Aq D.Kq) (D.qk (D.bpow n)) := by
    refine mul_right_cancel₀ (pow_ne_zero (2 ^ (n + 1)) D.gq_cnd_ne_zero) ?_
    rw [← mul_pow, bel_mul_cnd, ← map_pow, hkeyA, map_mul, map_pow]
  refine ⟨Polynomial.X ^ (2 ^ (n + 1)) - Polynomial.C (D.qk (D.bpow n)),
    Polynomial.monic_X_pow_sub_C _ (pow_pos (by norm_num : (0 : ℕ) < 2) (n + 1)).ne', ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hb, sub_self]

/-! ## Integral elements have conductor-bounded numerators -/

variable [IsIntegrallyClosed A]

/-- **The key denominator bound.**  For `x` integral over `A`, `y·x` is represented by an element
of the conductor germ ideal `𝔮`.

Writing `x = a/s` and clearing denominators in the monic equation for `x` gives, coordinatewise
and `𝒰`-almost everywhere, a homogenized monic relation in `A`; since `A` is integrally closed,
`sᵢ ∣ aᵢ` (`dvd_of_monic_relation`).  Then `t^{cᵢ}·(aᵢ/sᵢ)` lies in `Sᵢ` and is divisible by
`t^{cᵢ}`. -/
theorem exists_mem_cond {x : D.Kq} (hx : IsIntegral D.Aq x) :
    ∃ z : D.Pr, z ∈ D.Cn ∧
      (algebraMap D.Aq D.Kq) (D.qk z) = (algebraMap D.Aq D.Kq) (D.qk D.cnd) * x := by
  classical
  obtain ⟨⟨a, s, hs⟩, hxs⟩ := IsLocalization.surj (nonZeroDivisors D.Aq) x
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hgs : (algebraMap D.Aq D.Kq) s ≠ 0 :=
    fun h => hs0 (D.gq_injective (by rw [h, map_zero]))
  have hxa : (algebraMap D.Aq D.Kq) s * x = (algebraMap D.Aq D.Kq) a := by
    rw [mul_comm]; exact hxs
  obtain ⟨d, γ, hd, hrel⟩ := exists_homog_relation hx hs0 hxa
  obtain ⟨ab, hab⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective s
  have hgex : ∀ j : ℕ, ∃ g : D.Pr, D.qk g = γ j := fun j => Ideal.Quotient.mk_surjective (γ j)
  choose gb hgb using hgex
  set E : D.Pr := ab ^ d + ∑ j ∈ Finset.range d, gb j * (ab ^ j * sb ^ (d - j)) with hE
  have hrelP : E ∈ D.Nl := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hE, map_add, map_pow, map_sum, hab, ← hrel]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, hab, hsb, hgb]
  have hV : {i : ℕ | D.cf i E = 0} ∈ Uf := D.mem_Nl.mp hrelP
  have hW : {i : ℕ | D.cf i sb ≠ 0} ∈ Uf := by
    have hns : sb ∉ D.Nl := by
      intro hmem
      exact hs0 (by rw [← hsb, Ideal.Quotient.eq_zero_iff_mem]; exact hmem)
    have h1 : {i : ℕ | D.cf i sb = 0} ∉ Uf := fun h => hns (D.mem_Nl.mpr h)
    have h2 := (Ultrafilter.compl_mem_iff_notMem (f := Uf)).mpr h1
    simpa [Set.compl_ofPred] using h2
  have hdvd : ∀ i ∈ {i : ℕ | D.cf i E = 0} ∩ {i : ℕ | D.cf i sb ≠ 0},
      D.cf i sb ∣ D.cf i ab := by
    rintro i ⟨hi1, hi2⟩
    refine dvd_of_monic_relation hi2 hd (fun j => D.cf i (gb j)) ?_
    have hexp : D.cf i E = (D.cf i ab) ^ d +
        ∑ j ∈ Finset.range d, D.cf i (gb j) * ((D.cf i ab) ^ j * (D.cf i sb) ^ (d - j)) := by
      rw [hE, map_add, map_pow, map_sum]
      congr 1
    rw [← hexp]
    exact hi1
  have hchoice : ∀ i : ℕ, ∃ r : A,
      i ∈ {i : ℕ | D.cf i E = 0} ∩ {i : ℕ | D.cf i sb ≠ 0} → D.cf i ab = D.cf i sb * r := by
    intro i
    by_cases hi : i ∈ {i : ℕ | D.cf i E = 0} ∩ {i : ℕ | D.cf i sb ≠ 0}
    · obtain ⟨r, hr⟩ := hdvd i hi
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose r hrspec using hchoice
  set z : D.Pr := fun i => ⟨D.t ^ D.cc i * r i, D.t_pow_cc_mul_mem i (r i)⟩ with hz
  have hcfz : ∀ i, D.cf i z = D.t ^ D.cc i * r i := fun _ => rfl
  refine ⟨z, ?_, ?_⟩
  · rw [mem_germ]
    exact Filter.mem_of_superset Filter.univ_mem fun i _ => ⟨r i, hcfz i⟩
  · have hAeq : D.qk z * s = D.qk D.cnd * a := by
      rw [← hab, ← hsb, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← Ideal.neg_mem_iff, mem_Nl]
      refine Filter.mem_of_superset (Filter.inter_mem hV hW) ?_
      rintro i ⟨hi1, hi2⟩
      have hri : D.cf i ab = D.cf i sb * r i := hrspec i ⟨hi1, hi2⟩
      change D.cf i (-(z * sb - D.cnd * ab)) = 0
      rw [map_neg, map_sub, map_mul, map_mul, hcfz, cf_cnd, hri]
      ring
    have hg := congrArg (algebraMap D.Aq D.Kq) hAeq
    rw [map_mul, map_mul] at hg
    refine mul_right_cancel₀ hgs ?_
    rw [hg, ← hxa]
    ring

/-! ## The refutation -/

/-- **The ultraproduct `A` is not N-1**: the integral closure of `A` in its own fraction field is
not a finite `A`-module. -/
theorem not_module_finite_integralClosure :
    ¬ Module.Finite D.Aq (integralClosure D.Aq D.Kq) := by
  classical
  intro hfin
  obtain ⟨m, gens, hspan⟩ :=
    Module.Finite.exists_fin (R := D.Aq) (M := integralClosure D.Aq D.Kq)
  have hg : ∀ l : Fin m, ∃ z : D.Pr, z ∈ D.Cn ∧
      (algebraMap D.Aq D.Kq) (D.qk z) = (algebraMap D.Aq D.Kq) (D.qk D.cnd) * ((gens l : D.Kq)) :=
    fun l => D.exists_mem_cond (gens l).property
  choose zg hzgC hzg using hg
  have main : ∀ n : ℕ, ∃ e : Fin m → ℕ → K,
      D.numer n - ∑ l : Fin m, D.constSeq (e l) * zg l ∈ D.Cn2 := by
    intro n
    have hb : (⟨D.bel n, D.isIntegral_bel n⟩ : integralClosure D.Aq D.Kq) ∈
        Submodule.span D.Aq (Set.range gens) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun D.Aq).mp hb
    have hcoefK : ∑ l : Fin m, (algebraMap D.Aq D.Kq) (coef l) * ((gens l : D.Kq)) = D.bel n := by
      have hc : (Subalgebra.val (integralClosure D.Aq D.Kq))
          (∑ l : Fin m, coef l • gens l) = D.bel n := congrArg _ hcoef
      rw [map_sum] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      exact (Algebra.smul_def _ _).symm
    have hlift : ∀ l : Fin m, ∃ w : D.Pr, D.qk w = coef l :=
      fun l => Ideal.Quotient.mk_surjective (coef l)
    choose co hco using hlift
    choose e he using fun l => D.exists_constSeq_sub_mem (co l)
    refine ⟨e, ?_⟩
    have hKey : D.qk (D.numer n) = ∑ l : Fin m, D.qk (co l) * D.qk (zg l) := by
      apply D.gq_injective
      rw [map_sum, ← bel_mul_cnd D n, ← hcoefK, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, hzg l, hco l]
      ring
    have hN : D.numer n - ∑ l : Fin m, co l * zg l ∈ D.Nl := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp only [map_mul]
      rw [hKey, sub_self]
    have hrest : ∑ l : Fin m, (co l - D.constSeq (e l)) * zg l ∈ D.Cn2 :=
      Ideal.sum_mem _ fun l _ => D.Mn_mul_Cn_le (Ideal.mul_mem_mul (he l) (hzgC l))
    have hdecomp : D.numer n - ∑ l : Fin m, D.constSeq (e l) * zg l =
        (D.numer n - ∑ l : Fin m, co l * zg l) +
          ∑ l : Fin m, (co l - D.constSeq (e l)) * zg l := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    exact Ideal.add_mem _ (D.Nl_le_Cn2 hN) hrest
  choose ev hev using main
  -- coordinatewise linear dependence among the `m + 1` coefficient vectors
  choose c hc0 hcl using fun i : ℕ => exists_dependence m fun n l => ev n l i
  set C : Fin (m + 1) → ℕ → K := fun n i => c i n with hC
  have hsum : ∑ n : Fin (m + 1), D.constSeq (C n) *
      (D.numer (n : ℕ) - ∑ l : Fin m, D.constSeq (ev n l) * zg l) ∈ D.Cn2 :=
    Ideal.sum_mem _ fun n _ => Ideal.mul_mem_left _ _ (hev n)
  have hinner : ∀ l : Fin m, ∑ n : Fin (m + 1), D.constSeq (C n) * D.constSeq (ev n l) = 0 := by
    intro l
    simp only [constSeq_mul]
    rw [constSeq_sum]
    have : (∑ n : Fin (m + 1), C n * ev n l) = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, hC]
      exact hcl i l
    rw [this, constSeq_zero]
  have hrw : ∑ n : Fin (m + 1), D.constSeq (C n) *
      (D.numer (n : ℕ) - ∑ l : Fin m, D.constSeq (ev n l) * zg l) =
      ∑ n : Fin (m + 1), D.constSeq (C n) * D.numer (n : ℕ) := by
    have h2 : ∑ n : Fin (m + 1), D.constSeq (C n) *
        ∑ l : Fin m, D.constSeq (ev n l) * zg l = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← zero_mul (zg l), ← hinner l, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [mul_sub, Finset.sum_sub_distrib, h2, sub_zero]
  rw [hrw] at hsum
  exact D.lincomb_notMem_Cn2 C (fun i => hc0 i) hsum

/-! ## `A` is a finite-type domain algebra over `∏ᵢSᵢ` that is not Japanese -/

/-- **`A` is not N-2**, taking `L = Frac A` in the definition of `PROP_000138`. -/
theorem not_isJapanese_Aq : ¬ P138.IsJapanese D.Aq := fun h =>
  D.not_module_finite_integralClosure (h D.Kq inferInstance)

end Datum

end PiConductor

end DartLean
