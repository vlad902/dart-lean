module

public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_141.Def
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace DartLean

/-! # Prime ideals of `C(X, ℝ)`: no cover above a minimal prime

Facts about the prime spectrum of the ring `C(X, ℝ)` of real-valued continuous functions on an
**arbitrary** topological space `X` (no Tychonoff hypothesis), used to refute catenarity, J-1,
J-0 and the Jacobson property for DaRT's `RING_000068` and `RING_000130`.

* **Minimal primes are `z`-ideals** (`mem_of_mem_minimalPrimes_of_zero_imp`): in a reduced ring,
  an element `x` of a minimal prime `P` is killed by some `y ∉ P`
  (`exists_mul_eq_zero_of_mem_minimalPrimes`), so if `f` vanishes wherever some `g ∈ P` does,
  then `f * y = 0` and `f ∈ P`.
* **Nothing covers a minimal prime** (`exists_isPrime_between`): if `P` is minimal, `Q ⊇ P` is
  prime and `f ∈ Q \ P`, there is a prime `Q'` with `P < Q' ≤ Q` and `f ∉ Q'`.  Take
  `g = e(f²)` with `e = expNegInvGlue` (`e t = exp (-1/t)` for `t > 0`): `g` has the same zero set
  as `f`, so `g ∉ P`, and `g = f ^ (n + 1) * w` for every `n`.  Then `P + (g)` misses the
  multiplicative set `(R \ Q) · fᴺ`: from `s fⁿ = p + r g` one gets `fⁿ (s - r f w) ∈ P`, so
  `s ∈ Q`.  (Gillman–Jerison, *Rings of Continuous Functions*, 14.8–14.9, in a form that avoids
  the order-theoretic machinery.)
* Consequently a minimal prime strictly below another prime admits no finite saturated chain up to
  it (`not_isCatenaryOrder_of_lt`), and the regular locus is not open
  (`not_isOpen_regularLocus_of_lt`): every prime `Q` of `C(X, ℝ)` satisfies `Q = Q²`
  (`x = (√x⁺ − √x⁻) · √|x|`), so a regular point is a minimal prime
  (`mem_minimalPrimes_of_mem_regularLocus`), while every minimal prime is regular.
* **Gelfand** (`eq_of_isMaximal_of_le`): a prime of `C(X, ℝ)` lies in a unique maximal ideal
  (Gillman–Jerison 2.11), so a non-maximal prime refutes `IsJacobsonRing`.
* A reduced ring all of whose primes are minimal is von Neumann regular
  (`exists_eq_mul_sq_of_forall_mem_minimalPrimes`).
-/

namespace CXPrime

open Set Filter Topology

section General

variable {R : Type*} [CommRing R]

/-- In a reduced ring, every element of a minimal prime `p` is annihilated by an element outside
`p`. -/
theorem exists_mul_eq_zero_of_mem_minimalPrimes [IsReduced R] {p : Ideal R}
    (hp : p ∈ minimalPrimes R) {x : R} (hx : x ∈ p) : ∃ y ∉ p, x * y = 0 := by
  have : p.IsPrime := hp.1.1
  by_contra hcon
  push Not at hcon
  set S : Submonoid R := p.primeCompl ⊔ Submonoid.powers x
  have hdisj : Disjoint ((⊥ : Ideal R) : Set R) S := by
    rw [Set.disjoint_left]
    intro z hz hzS
    have hz0 : z = 0 := by simpa using hz
    obtain ⟨s, hs, t, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hzS
    have hpow : (x * s) ^ (n + 1) = 0 := by
      calc (x * s) ^ (n + 1) = (x * s ^ n) * (s * x ^ n) := by ring
        _ = 0 := by rw [hz0, mul_zero]
    exact hcon s hs (IsReduced.eq_zero _ ⟨_, hpow⟩)
  obtain ⟨q, hq, -, hqS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdisj
  have hqp : q ≤ p := by
    intro z hz
    by_contra hzp
    exact Set.disjoint_left.mp hqS hz (Submonoid.mem_sup_left (show z ∈ p.primeCompl from hzp))
  have hxq : x ∉ q := fun h =>
    Set.disjoint_left.mp hqS h (Submonoid.mem_sup_right (Submonoid.mem_powers x))
  exact hxq (hp.2 ⟨hq, bot_le⟩ hqp hx)

/-- In a reduced ring the localization at a minimal prime is a field. -/
theorem isField_localization_of_mem_minimalPrimes [IsReduced R] {p : Ideal R} [p.IsPrime]
    (hp : p ∈ minimalPrimes R) : IsField (Localization.AtPrime p) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  obtain ⟨y, hy, hxy⟩ := exists_mul_eq_zero_of_mem_minimalPrimes hp hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl]
  exact ⟨⟨y, hy⟩, by rw [mul_comm]; exact hxy⟩

/-- In a reduced ring every minimal prime is a regular point. -/
theorem mem_regularLocus_of_mem_minimalPrimes [IsReduced R] (p : PrimeSpectrum R)
    (hp : p.asIdeal ∈ minimalPrimes R) : p ∈ regularLocus R := by
  have h := isField_localization_of_mem_minimalPrimes hp
  let := h.toField
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal)
  infer_instance

/-- A prime `Q` with `Q ≤ Q²` whose localization is Noetherian is a minimal prime (Krull's
intersection theorem kills `Q R_Q`). -/
theorem mem_minimalPrimes_of_le_sq {Q : Ideal R} [Q.IsPrime] (hsq : Q ≤ Q ^ 2)
    [IsNoetherianRing (Localization.AtPrime Q)] : Q ∈ minimalPrimes R := by
  set m := IsLocalRing.maximalIdeal (Localization.AtPrime Q)
  have hm : Q.map (algebraMap R (Localization.AtPrime Q)) = m :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hmsq : m ≤ m ^ 2 := by
    rw [← hm, ← Ideal.map_pow]
    exact Ideal.map_mono hsq
  have hpow : ∀ n : ℕ, m ≤ m ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc m ≤ m ^ 2 := hmsq
        _ = m * m := pow_two m
        _ ≤ m ^ (n + 1) * m := Ideal.mul_mono_left ih
        _ = m ^ (n + 1 + 1) := (pow_succ m (n + 1)).symm
  have hbot : m = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top']
    refine le_iInf fun n => ?_
    rcases n with _ | n
    · simp
    · exact hpow n
  refine ⟨⟨inferInstance, bot_le⟩, fun P hP hPQ x hx => ?_⟩
  have hP : P.IsPrime := hP.1
  have hx0 : algebraMap R (Localization.AtPrime Q) x = 0 := by
    have : algebraMap R (Localization.AtPrime Q) x ∈ m := hm ▸ Ideal.mem_map_of_mem _ hx
    rwa [hbot, Ideal.mem_bot] at this
  obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ x).mp hx0
  have hsP : s ∉ P := fun h => hs (hPQ h)
  exact (hP.mem_or_mem (hsx.symm ▸ P.zero_mem)).resolve_left hsP

/-- **A reduced ring all of whose primes are minimal is von Neumann regular.** -/
theorem exists_eq_mul_sq_of_forall_mem_minimalPrimes [IsReduced R]
    (h : ∀ p : Ideal R, p.IsPrime → p ∈ minimalPrimes R) (f : R) : ∃ r, f = r * f ^ 2 := by
  set J : Ideal R := Ideal.span {f} ⊔ (Submodule.span R {f}).annihilator
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
    have hfM : f ∈ M := hJM (Ideal.mem_sup_left (Ideal.subset_span rfl))
    obtain ⟨y, hyM, hfy⟩ := exists_mul_eq_zero_of_mem_minimalPrimes (h M hM.isPrime) hfM
    refine hyM (hJM (Ideal.mem_sup_right ?_))
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
    exact hfy
  have h1 : (1 : R) ∈ J := hJ ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, haz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hz
  refine ⟨c, ?_⟩
  calc f = f * (c * f + z) := by rw [haz, mul_one]
    _ = c * f ^ 2 + z * f := by ring
    _ = c * f ^ 2 := by rw [hz, add_zero]

end General

section CX

variable {X : Type*} [TopologicalSpace X]

instance : IsReduced C(X, ℝ) := by
  refine ⟨fun f ⟨n, hn⟩ => ?_⟩
  ext x
  have hx := congrArg (fun g : C(X, ℝ) => g x) hn
  simp only [ContinuousMap.pow_apply, ContinuousMap.zero_apply] at hx
  exact IsReduced.eq_zero _ ⟨n, hx⟩

/-- `expNegInvGlue` is divisible by every power: `e t = t ^ m * u t` with `u` continuous. -/
theorem exists_expNegInvGlue_eq_pow_mul (m : ℕ) :
    ∃ u : C(ℝ, ℝ), ∀ t, expNegInvGlue t = t ^ m * u t := by
  refine ⟨⟨fun t => (Polynomial.X ^ m : Polynomial ℝ).eval t⁻¹ * expNegInvGlue t,
    expNegInvGlue.continuous_polynomial_eval_inv_mul _⟩, fun t => ?_⟩
  simp only [ContinuousMap.coe_mk, Polynomial.eval_pow, Polynomial.eval_X]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [expNegInvGlue.zero]
  · rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht, one_pow, one_mul]

/-- **Minimal primes of `C(X, ℝ)` are `z`-ideals.** -/
theorem mem_of_mem_minimalPrimes_of_zero_imp {P : Ideal C(X, ℝ)} (hP : P ∈ minimalPrimes C(X, ℝ))
    {g f : C(X, ℝ)} (hg : g ∈ P) (hgf : ∀ x, g x = 0 → f x = 0) : f ∈ P := by
  obtain ⟨y, hyP, hgy⟩ := exists_mul_eq_zero_of_mem_minimalPrimes hP hg
  have hfy : f * y = 0 := by
    ext x
    have hx := congrArg (fun h : C(X, ℝ) => h x) hgy
    simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero] at hx ⊢
    exact hx.imp (hgf x) id
  exact (hP.1.1.mem_or_mem (hfy.symm ▸ P.zero_mem)).resolve_right hyP

/-- **Nothing covers a minimal prime of `C(X, ℝ)`.**  If `P` is minimal, `Q ⊇ P` is prime and
`f ∈ Q \ P`, there is a prime `Q'` with `P < Q' ≤ Q` and `f ∉ Q'`. -/
theorem exists_isPrime_between {P Q : Ideal C(X, ℝ)} (hP : P ∈ minimalPrimes C(X, ℝ))
    [hQ : Q.IsPrime] (hPQ : P ≤ Q) {f : C(X, ℝ)} (hfQ : f ∈ Q) (hfP : f ∉ P) :
    ∃ Q' : Ideal C(X, ℝ), Q'.IsPrime ∧ P < Q' ∧ Q' ≤ Q ∧ f ∉ Q' := by
  have hPp : P.IsPrime := hP.1.1
  set e : C(ℝ, ℝ) := ⟨expNegInvGlue, expNegInvGlue.contDiff (n := 0).continuous⟩
  set g : C(X, ℝ) := e.comp (f * f)
  have hg : ∀ x, g x = expNegInvGlue (f x * f x) := fun x => rfl
  -- `g` and `f` have the same zero set
  have hgz : ∀ x, g x = 0 → f x = 0 := by
    intro x hx
    rw [hg, expNegInvGlue.zero_iff_nonpos] at hx
    nlinarith [mul_self_nonneg (f x), mul_self_eq_zero.mp (le_antisymm hx (mul_self_nonneg _))]
  have hgP : g ∉ P := fun h => hfP (mem_of_mem_minimalPrimes_of_zero_imp hP h hgz)
  -- `g = f ^ (n + 1) * w`
  have hdiv : ∀ n : ℕ, ∃ w : C(X, ℝ), g = f ^ (n + 1) * w := by
    intro n
    obtain ⟨u, hu⟩ := exists_expNegInvGlue_eq_pow_mul (n + 1)
    refine ⟨f ^ (n + 1) * u.comp (f * f), ?_⟩
    ext x
    simp only [hg, hu, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply]
    ring
  set S : Submonoid C(X, ℝ) := Q.primeCompl ⊔ Submonoid.powers f
  set I : Ideal C(X, ℝ) := P ⊔ Ideal.span {g}
  have hdisj : Disjoint (I : Set C(X, ℝ)) S := by
    rw [Set.disjoint_left]
    intro z hzI hzS
    obtain ⟨s, hs, t, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hzS
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp hzI
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨w, hw⟩ := hdiv n
    have hkey : f ^ n * (s - r * f * w) ∈ P := by
      have : f ^ n * (s - r * f * w) = p := by
        rw [hw] at hpq
        linear_combination (-1 : C(X, ℝ)) * hpq
      exact this ▸ hp
    have hfn : f ^ n ∉ P := fun h => hfP (hPp.mem_of_pow_mem n h)
    have h1 : s - r * f * w ∈ Q := hPQ ((hPp.mem_or_mem hkey).resolve_left hfn)
    have h2 : r * f * w ∈ Q := Q.mul_mem_right _ (Q.mul_mem_left _ hfQ)
    exact hs (by simpa using Q.add_mem h1 h2)
  obtain ⟨Q', hQ', hIQ', hQ'S⟩ := Ideal.exists_le_prime_disjoint I S hdisj
  refine ⟨Q', hQ', lt_of_le_not_ge (le_trans le_sup_left hIQ') fun h => hgP (h ?_), ?_, ?_⟩
  · exact hIQ' (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
  · intro z hz
    by_contra hzQ
    exact Set.disjoint_left.mp hQ'S hz (Submonoid.mem_sup_left (show z ∈ Q.primeCompl from hzQ))
  · intro h
    exact Set.disjoint_left.mp hQ'S h (Submonoid.mem_sup_right (Submonoid.mem_powers f))

/-- Every prime `Q` of `C(X, ℝ)` satisfies `Q ≤ Q²`: `x = (√x - √(-x)) · √|x|`, and both
factors have a power (`x²`) in `Q`. -/
theorem le_sq_of_isPrime (Q : Ideal C(X, ℝ)) [hQ : Q.IsPrime] : Q ≤ Q ^ 2 := by
  intro f hf
  set a : C(X, ℝ) := ⟨fun x => Real.sqrt (f x) - Real.sqrt (-f x), by fun_prop⟩
  set b : C(X, ℝ) := ⟨fun x => Real.sqrt |f x|, by fun_prop⟩
  have hab : f = a * b := by
    ext x
    simp only [a, b, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (show -f x ≤ 0 by linarith), sub_zero,
        Real.mul_self_sqrt h]
    · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, zero_sub, neg_mul,
        Real.mul_self_sqrt (by linarith), neg_neg]
  have hsq : ∀ c : C(X, ℝ), (∀ x, c x ^ 2 = |f x|) → c ∈ Q := by
    intro c hc
    refine hQ.mem_of_pow_mem 4 ?_
    have : c ^ 4 = f * f := by
      ext x
      simp only [ContinuousMap.pow_apply, ContinuousMap.mul_apply]
      rw [show c x ^ 4 = (c x ^ 2) ^ 2 by ring, hc x, sq_abs, sq]
    rw [this]
    exact Q.mul_mem_left _ hf
  have ha : a ∈ Q := hsq a fun x => by
    simp only [a, ContinuousMap.coe_mk]
    rcases le_total 0 (f x) with h | h
    · rw [abs_of_nonneg h, Real.sqrt_eq_zero_of_nonpos (show -f x ≤ 0 by linarith), sub_zero,
        Real.sq_sqrt h]
    · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos h, zero_sub, neg_sq,
        Real.sq_sqrt (by linarith)]
  have hb : b ∈ Q := hsq b fun x => by
    simp only [b, ContinuousMap.coe_mk]
    exact Real.sq_sqrt (abs_nonneg _)
  rw [hab, pow_two]
  exact Ideal.mul_mem_mul ha hb

/-- **A regular point of `Spec C(X, ℝ)` is a minimal prime.** -/
theorem mem_minimalPrimes_of_mem_regularLocus (Q : PrimeSpectrum C(X, ℝ))
    (hQ : Q ∈ regularLocus C(X, ℝ)) : Q.asIdeal ∈ minimalPrimes C(X, ℝ) := by
  have hreg : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := hQ
  exact mem_minimalPrimes_of_le_sq (le_sq_of_isPrime Q.asIdeal)

/-- **No finite saturated chain starts at a minimal prime of `C(X, ℝ)` lying strictly below
another prime**, so `Spec C(X, ℝ)` is not catenary as soon as some prime is not minimal. -/
theorem not_isCatenaryOrder_of_lt {P Q : Ideal C(X, ℝ)} (hP : P ∈ minimalPrimes C(X, ℝ))
    [hQ : Q.IsPrime] (hPQ : P < Q) : ¬ IsCatenaryOrder (PrimeSpectrum C(X, ℝ)) := by
  rintro ⟨hex, -⟩
  have hPp : P.IsPrime := hP.1.1
  let p : PrimeSpectrum C(X, ℝ) := ⟨P, hPp⟩
  let q : PrimeSpectrum C(X, ℝ) := ⟨Q, hQ⟩
  obtain ⟨s, hs0, hslast, hcov⟩ := hex p q hPQ.le
  have hlen : s.length ≠ 0 := by
    intro h0
    have : s.head = s.last := by
      simp only [RelSeries.head, RelSeries.last]
      congr 1
      ext
      simp [h0]
    rw [hs0, hslast] at this
    exact hPQ.ne (congrArg PrimeSpectrum.asIdeal this)
  set i : Fin s.length := ⟨0, Nat.pos_of_ne_zero hlen⟩
  have hc := hcov i
  have hi0 : s i.castSucc = p := by
    rw [← hs0]
    rfl
  rw [hi0] at hc
  set t := s i.succ
  obtain ⟨f, hft, hfP⟩ := Set.exists_of_ssubset ((PrimeSpectrum.asIdeal_lt_asIdeal p t).mpr hc.lt)
  obtain ⟨Q', hQ', hPQ', hQ't, hfQ'⟩ := exists_isPrime_between hP (Q := t.asIdeal) hc.lt.le hft hfP
  have hlt : Q' < t.asIdeal := lt_of_le_of_ne hQ't fun h => hfQ' (h ▸ hft)
  exact hc.2 (c := ⟨Q', hQ'⟩) ((PrimeSpectrum.asIdeal_lt_asIdeal p _).mp hPQ')
    ((PrimeSpectrum.asIdeal_lt_asIdeal _ t).mp hlt)

/-- **The regular locus of `Spec C(X, ℝ)` is not open** as soon as some minimal prime lies
strictly below another prime. -/
theorem not_isOpen_regularLocus_of_lt {P Q : Ideal C(X, ℝ)} (hP : P ∈ minimalPrimes C(X, ℝ))
    [hQ : Q.IsPrime] (hPQ : P < Q) : ¬ IsOpen (regularLocus C(X, ℝ)) := by
  intro hopen
  have hPp : P.IsPrime := hP.1.1
  let p : PrimeSpectrum C(X, ℝ) := ⟨P, hPp⟩
  have hpreg : p ∈ regularLocus C(X, ℝ) := mem_regularLocus_of_mem_minimalPrimes p hP
  obtain ⟨_, ⟨f, rfl⟩, hpf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpreg hopen
  have hfP : f ∉ P := (PrimeSpectrum.mem_basicOpen _ _).mp hpf
  -- a prime strictly above `P` and avoiding `f` would be a non-minimal regular point
  have key : ∀ Q' : Ideal C(X, ℝ), ∀ hQ' : Q'.IsPrime, P < Q' → f ∉ Q' → False := by
    intro Q' hQ' hlt hf
    have hmin := mem_minimalPrimes_of_mem_regularLocus ⟨Q', hQ'⟩
      (hsub ((PrimeSpectrum.mem_basicOpen _ _).mpr hf))
    exact hlt.not_ge (hmin.2 ⟨hPp, bot_le⟩ hlt.le)
  by_cases hfQ : f ∈ Q
  · obtain ⟨Q', hQ', hlt, -, hf⟩ := exists_isPrime_between hP hPQ.le hfQ hfP
    exact key Q' hQ' hlt hf
  · exact key Q hQ hPQ hfQ

/-- **Gelfand property** (Gillman–Jerison 2.11): a prime ideal of `C(X, ℝ)` lies in at most one
maximal ideal. -/
theorem eq_of_isMaximal_of_le {P M₁ M₂ : Ideal C(X, ℝ)} [hP : P.IsPrime] [h₁ : M₁.IsMaximal]
    [h₂ : M₂.IsMaximal] (hP₁ : P ≤ M₁) (hP₂ : P ≤ M₂) : M₁ = M₂ := by
  by_contra hne
  have htop : M₁ ⊔ M₂ = ⊤ := by
    by_contra h
    exact hne ((h₁.eq_of_le h le_sup_left).trans (h₂.eq_of_le h le_sup_right).symm)
  obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : C(X, ℝ))))
  have hfg' : ∀ x, f x + g x = 1 := fun x => by
    simpa using congrArg (fun h : C(X, ℝ) => h x) hfg
  set a : C(X, ℝ) := ⟨fun x => max 0 (1 / 3 - f x), by fun_prop⟩
  set b : C(X, ℝ) := ⟨fun x => max 0 (1 / 3 - g x), by fun_prop⟩
  have hunit : ∀ (M : Ideal C(X, ℝ)) [M.IsMaximal] (h c : C(X, ℝ)), h ∈ M →
      c = ⟨fun x => max 0 (1 / 3 - h x), by fun_prop⟩ → c ∉ M := by
    intro M hM h c hh hc hcM
    have hu : IsUnit (c + h) := by
      rw [ContinuousMap.isUnit_iff_forall_ne_zero]
      intro x
      have : c x = max 0 (1 / 3 - h x) := by rw [hc]; rfl
      simp only [ContinuousMap.add_apply, this]
      have := le_max_right 0 (1 / 3 - h x)
      have := le_max_left 0 (1 / 3 - h x)
      intro h0
      rcases le_total (h x) (1 / 6) with h' | h' <;> linarith
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (M.add_mem hcM hh) hu)
  have ha : a ∉ M₁ := hunit M₁ f a hf rfl
  have hb : b ∉ M₂ := hunit M₂ g b hg rfl
  have hab : a * b = 0 := by
    ext x
    simp only [a, b, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    have := hfg' x
    rcases le_total (f x) (1 / 3) with h | h
    · rw [show max 0 (1 / 3 - g x) = 0 from max_eq_left (by linarith), mul_zero]
    · rw [show max 0 (1 / 3 - f x) = 0 from max_eq_left (by linarith), zero_mul]
  rcases hP.mem_or_mem (hab.symm ▸ P.zero_mem) with h | h
  · exact ha (hP₁ h)
  · exact hb (hP₂ h)

/-- **`C(X, ℝ)` with a non-maximal prime is not a Jacobson ring**: the prime lies in a unique
maximal ideal, which would have to equal its Jacobson radical. -/
theorem not_isJacobsonRing_of_not_isMaximal {P : Ideal C(X, ℝ)} [hP : P.IsPrime]
    (hPmax : ¬ P.IsMaximal) : ¬ IsJacobsonRing C(X, ℝ) := by
  intro hJ
  have hjac : P.jacobson = P := (isJacobsonRing_iff.mp hJ) P hP.isRadical
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have hle : M ≤ P.jacobson := le_sInf fun J ⟨hPJ, hJmax⟩ =>
    (eq_of_isMaximal_of_le (M₁ := M) (M₂ := J) hPM hPJ).le
  rw [hjac] at hle
  exact hPmax ((le_antisymm hPM hle) ▸ hM)

end CX

end CXPrime

end DartLean
