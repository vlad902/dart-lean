module

public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Valuation.TorchUGP
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

@[expose] public section

universe u

namespace DartLean

namespace Torch

/-! # Regular points of a torch ring (T_100688/T_100689)

Let `R` be a torch (`PROP_000167`) with unique minimal prime `P`.

* `exists_notMem_mul_eq_zero` — **`P` is torsion**: every `x ∈ P` is killed by some `s ∉ P`.  The
  cyclic uniserial module `Rx ⊆ P` has a unique maximal submodule, so `ann x` lies in at most one
  maximal ideal; `R` is not local, so some maximal `N` misses `ann x`.  (Brandal, LNM 723,
  Lemma 5.3(8) proves this along with more; the argument here is direct.)
* `isField_localization` / `mem_regularLocus` — hence `R_P` is a field and `P` is a regular point.
* `not_isRegularLocalRing` — **no maximal ideal is a regular point.**  If `R_N` were regular it
  would be a Noetherian valuation domain, not a field (else `R` is local), i.e. a DVR with additive
  valuation `w`.  Pick `x ∈ P` and a maximal `M ⊇ ann x`, so `P R_M ≠ 0`, `M ≠ N`, and
  `V = R_M ⧸ P R_M` is a maximal valuation ring (torch clause 5).  Choose `a ∈ M ∖ N` and `b ∉ M`
  with `w b = 1`.  By Hensel's lemma in `V` (`exists_root_of_isMaximalCongruence`),
  `y² - y = a / b` has a solution `y = d / e` modulo `P R_M`, i.e. `b d² - b d e - a e² ∈ P`, which
  vanishes in `R_N`: `b d (d - e) = a e²` there.  Comparing `w` (`w a = 0`, `w b = 1`) gives
  `1 + w d + w (d - e) = 2 w e`, impossible by the ultrametric inequality and parity.
  This is one explicit quadratic, so no valuation theory beyond Mathlib's `addVal` is needed.
* `finite_maximal_of_regular_open` — hence a torch whose regular locus contains a nonempty open
  set has finitely many maximal ideals: a basic open `D(f)` inside it contains no maximal ideal, so
  `f ∉ P` lies in every maximal ideal, and `R / P` is h-local.
-/

variable {R : Type u} [CommRing R]

/-- **A uniserial minimal prime of a non-local ring is torsion**: every `x ∈ P` is
killed by some `s ∉ P`. -/
theorem exists_notMem_mul_eq_zero (hloc : ¬ IsLocalRing R) {P : Ideal R} (hP : P.IsPrime)
    (hPmin : ∀ Q : Ideal R, Q.IsPrime → P ≤ Q)
    (hPuni : ∀ I J : Ideal R, I ≤ P → J ≤ P → I ≤ J ∨ J ≤ I) {x : R} (hx : x ∈ P) :
    ∃ s ∉ P, s * x = 0 := by
  have : Nontrivial R := by
    rcases subsingleton_or_nontrivial R with h | h
    · exact absurd (Subsingleton.elim P ⊤) hP.ne_top
    · exact h
  obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal R
  obtain ⟨M₂, hM₂, hne⟩ : ∃ M₂ : Ideal R, M₂.IsMaximal ∧ M₂ ≠ M₁ := by
    by_contra h
    push Not at h
    exact hloc (IsLocalRing.of_unique_max_ideal ⟨M₁, hM₁, fun M hM => h M hM⟩)
  -- if `ann x ⊆ N₂` and `N₁ x ⊆ N₂ x` then `N₁ ⊆ N₂`
  have key : ∀ N₁ N₂ : Ideal R, (∀ s, s * x = 0 → s ∈ N₂) →
      N₁ * Ideal.span {x} ≤ N₂ * Ideal.span {x} → N₁ ≤ N₂ := by
    intro N₁ N₂ hann hle n hn
    obtain ⟨m, hm, hmx⟩ := Ideal.mem_mul_span_singleton.mp
      (hle (Ideal.mul_mem_mul hn (Ideal.mem_span_singleton_self x)))
    have : n - m ∈ N₂ := hann _ (by rw [sub_mul, hmx, sub_self])
    simpa using N₂.add_mem this hm
  have hxP : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hx
  by_cases h₁ : ∀ s, s * x = 0 → s ∈ M₁
  · by_cases h₂ : ∀ s, s * x = 0 → s ∈ M₂
    · exfalso
      rcases hPuni (M₁ * Ideal.span {x}) (M₂ * Ideal.span {x})
        (Ideal.mul_le_right.trans hxP) (Ideal.mul_le_right.trans hxP) with h | h
      · exact hne (hM₁.eq_of_le hM₂.ne_top (key _ _ h₂ h)).symm
      · exact hne (hM₂.eq_of_le hM₁.ne_top (key _ _ h₁ h))
    · push Not at h₂
      obtain ⟨s, hs, hsM⟩ := h₂
      exact ⟨s, fun hsP => hsM (hPmin M₂ hM₂.isPrime hsP), hs⟩
  · push Not at h₁
    obtain ⟨s, hs, hsM⟩ := h₁
    exact ⟨s, fun hsP => hsM (hPmin M₁ hM₁.isPrime hsP), hs⟩

/-- If every element of the prime `P` is killed by an element outside `P`, then `R_P` is a field. -/
theorem isField_localization_of_torsion {P : Ideal R} [P.IsPrime]
    (htor : ∀ x ∈ P, ∃ s ∉ P, s * x = 0) : IsField (Localization.AtPrime P) := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
    Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  obtain ⟨s, hs, hsx⟩ := htor x hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl]
  exact ⟨⟨s, hs⟩, hsx⟩

/-- **The minimal prime of a torch ring is a regular point** (`R_P` is a field). -/
theorem exists_mem_regularLocus (h : IsTorch R) :
    ∃ P : Ideal R, P.IsPrime ∧ (∀ Q : Ideal R, Q.IsPrime → P ≤ Q) ∧
      ∀ hP : P.IsPrime, (⟨P, hP⟩ : PrimeSpectrum R) ∈ regularLocus R := by
  obtain ⟨hloc, ⟨P, hPp, hPmin, -, hPuni, -⟩, -, -⟩ := h
  refine ⟨P, hPp, hPmin, fun hP => ?_⟩
  have hf : IsField (Localization.AtPrime P) := isField_localization_of_torsion
    fun x hx => exists_notMem_mul_eq_zero hloc hPp hPmin hPuni hx
  let _ : Field (Localization.AtPrime P) := hf.toField
  change IsRegularLocalRing (Localization.AtPrime P)
  infer_instance

/-- **The regular locus of a torch ring is nonempty.** -/
theorem regularLocus_nonempty (h : IsTorch R) : (regularLocus R).Nonempty := by
  obtain ⟨P, hP, -, hreg⟩ := exists_mem_regularLocus h
  exact ⟨_, hreg hP⟩

/-- Parity obstruction for a DVR: if `B * D * (D - E) = A' * E ^ 2` with `addVal B = 1`,
`addVal A' = 0` and `D`, `E`, `D - E` all nonzero, this is impossible.  (The ultrametric
inequality forces `addVal D = addVal E = addVal (D - E)`, contradicting parity.) -/
theorem false_of_addVal_eq {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (B D E A' : V) (hB : IsDiscreteValuationRing.addVal V B = 1)
    (hA : IsDiscreteValuationRing.addVal V A' = 0)
    (hD : D ≠ 0) (hE : E ≠ 0) (hDE : D - E ≠ 0)
    (heq : B * D * (D - E) = A' * E ^ 2) : False := by
  let v := IsDiscreteValuationRing.addVal V
  have hB' : v B = 1 := hB
  have hA' : v A' = 0 := hA
  have hfin : ∀ z : V, z ≠ 0 → ∃ n : ℕ, v z = n := fun z hz =>
    ENat.ne_top_iff_exists.mp (fun h => hz (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)) |>.imp
      fun _ h => h.symm
  obtain ⟨i, hi⟩ := hfin D hD
  obtain ⟨j, hj⟩ := hfin E hE
  obtain ⟨k, hk⟩ := hfin (D - E) hDE
  have hval := congrArg v heq
  simp only [v, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow] at hval
  change v B + v D + v (D - E) = v A' + 2 • v E at hval
  rw [hB', hA', hi, hj, hk] at hval
  have u1 : min (v D) (v E) ≤ v (D - E) := AddValuation.map_sub v D E
  have u2 : min (v (D - E)) (v E) ≤ v D := by
    simpa using AddValuation.map_add v (D - E) E
  have u3 : min (v D) (v (D - E)) ≤ v E := by
    simpa using AddValuation.map_sub v D (D - E)
  rw [hi, hj, hk] at u1 u2 u3
  rw [zero_add, nsmul_eq_mul] at hval
  have e1 : 1 + i + k = 2 * j := by exact_mod_cast hval
  rw [min_le_iff] at u1 u2 u3
  have e2 : i ≤ k ∨ j ≤ k := by exact_mod_cast u1
  have e3 : k ≤ i ∨ j ≤ i := by exact_mod_cast u2
  have e4 : i ≤ j ∨ k ≤ j := by exact_mod_cast u3
  omega

/-- **No maximal ideal of a torch ring is a regular point.** -/
theorem not_isRegularLocalRing (h : IsTorch R) (N : Ideal R) [hN : N.IsMaximal] :
    ¬ IsRegularLocalRing (Localization.AtPrime N) := by
  obtain ⟨hloc, ⟨P, hPp, hPmin, hP0, hPuni, -⟩, -, hAMV⟩ := h
  intro hreg
  have : IsDomain (Localization.AtPrime N) := isDomain_of_isRegularLocalRing _
  have hPN : P ≤ N := hPmin N hN.isPrime
  -- the kernel of `R → R_N` is `P`
  have hker : ∀ y : R, algebraMap R (Localization.AtPrime N) y = 0 ↔ y ∈ P := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff N.primeCompl _ y).mp hy
      exact (hPp.mem_or_mem (hsy ▸ P.zero_mem)).resolve_left fun hsP => hs (hPN hsP)
    · intro hy
      exact ((isNilpotent_of_mem hPmin hy).map (algebraMap R _)).eq_zero
  -- `R_N` is not a field, else `N = P` and `R` is local
  have hnf : ¬ IsField (Localization.AtPrime N) := by
    intro hf
    have hNP : N ≤ P := by
      intro y hy
      rw [← hker]
      have : algebraMap R (Localization.AtPrime N) y ∈ IsLocalRing.maximalIdeal _ := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hy
      rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hf, Ideal.mem_bot] at this
    exact hloc (IsLocalRing.of_unique_max_ideal ⟨N, hN, fun M hM =>
      (hN.eq_of_le hM.ne_top (hNP.trans (hPmin M hM.isPrime))).symm⟩)
  -- so `R_N` is a DVR
  have hval : ValuationRing (Localization.AtPrime N) :=
    ValuationRing.iff_ideal_total.mpr ⟨(hAMV N hN).1⟩
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime N) :=
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime N) hnf).out 1 2).mpr hval
  -- a nonzero `x ∈ P` and a maximal `M ⊇ ann x`
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  let A : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R R x)
  have hA : ∀ s, s ∈ A ↔ s * x = 0 := fun s => by simp [A, smul_eq_mul]
  have hAtop : A ≠ ⊤ := fun h => hx0 (by simpa using (hA 1).mp (h ▸ Submodule.mem_top))
  obtain ⟨M, hM, hAM⟩ := Ideal.exists_le_maximal A hAtop
  have hPM : P ≤ M := hPmin M hM.isPrime
  have hxM : algebraMap R (Localization.AtPrime M) x ≠ 0 := by
    intro hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl _ x).mp hx
    exact hs (hAM ((hA s).mpr hsx))
  have hMN : M ≠ N := by
    rintro rfl
    exact hxM ((hker x).mpr hxP)
  -- `V = R_M ⧸ P R_M` is a local maximal valuation ring
  set PM : Ideal (Localization.AtPrime M) := P.map (algebraMap R (Localization.AtPrime M))
    with hPM_def
  have hPM0 : PM ≠ ⊥ := fun h => hxM (by
    have : algebraMap R (Localization.AtPrime M) x ∈ PM := Ideal.mem_map_of_mem _ hxP
    rwa [h, Ideal.mem_bot] at this)
  have hPMle : PM ≤ IsLocalRing.maximalIdeal (Localization.AtPrime M) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hPM
  have hPMtop : PM ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top hPMle
  have : Nontrivial (Localization.AtPrime M ⧸ PM) := Ideal.Quotient.nontrivial_iff.mpr hPMtop
  have : IsLocalRing (Localization.AtPrime M ⧸ PM) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk PM) Ideal.Quotient.mk_surjective
  have hV : IsMaximalCongruence (Localization.AtPrime M ⧸ PM) := ((hAMV M hM).2 PM hPM0).2
  -- the additive valuation of `R_N`, pulled back to `R`
  let w : R → ℕ∞ := fun r =>
    IsDiscreteValuationRing.addVal (Localization.AtPrime N) (algebraMap R _ r)
  have hw_unit : ∀ r, r ∉ N → w r = 0 := fun r hr =>
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
      (IsLocalization.map_units (Localization.AtPrime N) (⟨r, hr⟩ : N.primeCompl))
  have hw_pos : ∀ r, r ∈ N → 1 ≤ w r := by
    intro r hr
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have hu := IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0
    have : algebraMap R (Localization.AtPrime N) r ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hr
    exact (IsLocalRing.mem_maximalIdeal _).mp this hu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime N)
  obtain ⟨⟨π, s⟩, hπs⟩ := IsLocalization.surj N.primeCompl ϖ
  simp only at hπs
  have hws : IsDiscreteValuationRing.addVal _ (algebraMap R (Localization.AtPrime N) s) = 0 :=
    hw_unit s s.property
  have hwπ : w π = 1 := by
    change IsDiscreteValuationRing.addVal _ (algebraMap R _ π) = 1
    rw [← hπs, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      hws, add_zero]
  -- `t ∈ N ∖ M` and `a ∈ M ∖ N`
  obtain ⟨t, htN, htM⟩ := Set.not_subset.mp fun hle : N ≤ M => hMN (hN.eq_of_le hM.ne_top hle).symm
  obtain ⟨a, haM, haN⟩ := Set.not_subset.mp fun hle : M ≤ N => hMN (hM.eq_of_le hN.ne_top hle)
  -- `b ∉ M` with `w b = 1`
  obtain ⟨b, hbM, hwb⟩ : ∃ b, b ∉ M ∧ w b = 1 := by
    by_cases hπM : π ∈ M
    · refine ⟨π + t ^ 2, fun h => htM (hM.isPrime.mem_of_pow_mem 2 (by
        simpa using M.sub_mem h hπM)), ?_⟩
      have ht2 : w π < w (t ^ 2) := by
        rw [hwπ]
        change 1 < IsDiscreteValuationRing.addVal _ (algebraMap R _ (t ^ 2))
        rw [map_pow, IsDiscreteValuationRing.addVal_pow]
        have := hw_pos t htN
        change 1 ≤ IsDiscreteValuationRing.addVal _ (algebraMap R _ t) at this
        calc (1 : ℕ∞) < 2 • 1 := by norm_num
          _ ≤ _ := nsmul_le_nsmul_right this 2
      change IsDiscreteValuationRing.addVal _ (algebraMap R _ (π + t ^ 2)) = 1
      rw [map_add]
      rw [AddValuation.map_add_eq_of_lt_left _ ht2]
      exact hwπ
    · exact ⟨π, hπM, hwπ⟩
  -- Hensel: solve `y² - y = a / b` in `V`
  set c : Localization.AtPrime M := IsLocalization.mk' _ a (⟨b, hbM⟩ : M.primeCompl) with hc_def
  have hcmax : c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime M) :=
    (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime M) M a _).mpr haM
  have hcV : Ideal.Quotient.mk PM c ∈ IsLocalRing.maximalIdeal (Localization.AtPrime M ⧸ PM) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : Localization.AtPrime M ⧸ PM)
    have h1 : Ideal.Quotient.mk PM (c * d - 1) = 0 := by
      rw [map_sub, map_mul, hd, ← hu, Units.mul_inv, map_one, sub_self]
    have h2 := hPMle (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    have h3 : c * d ∈ IsLocalRing.maximalIdeal (Localization.AtPrime M) :=
      Ideal.mul_mem_right _ _ hcmax
    exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime M)).ne_top
      ((Ideal.eq_top_iff_one _).mpr (by simpa using sub_mem h3 h2))
  obtain ⟨z, hz, -⟩ := exists_root_of_isMaximalCongruence hV
    (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (Ideal.Quotient.mk PM c)) 0
    (by simpa using hcV) (by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ, Nat.cast_one,
        map_add, map_one, pow_one, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, mul_zero, zero_sub]
      exact (isUnit_one (M := Localization.AtPrime M ⧸ PM)).neg)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨d, ⟨e, he⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl y
  set Y : Localization.AtPrime M := IsLocalization.mk' _ d (⟨e, he⟩ : M.primeCompl) with hY_def
  have hmem : Y ^ 2 - Y - c ∈ PM := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using hz
  have hYs : Y * algebraMap R _ e = algebraMap R _ d := IsLocalization.mk'_spec _ d ⟨e, he⟩
  have hcs : c * algebraMap R _ b = algebraMap R _ a := IsLocalization.mk'_spec _ a ⟨b, hbM⟩
  set T : R := b * d ^ 2 - b * d * e - a * e ^ 2 with hT_def
  have hTmap : algebraMap R (Localization.AtPrime M) T =
      (Y ^ 2 - Y - c) * algebraMap R _ (b * e ^ 2) := by
    simp only [hT_def, map_sub, map_mul, map_pow]
    linear_combination (-(algebraMap R _ b) * (Y * algebraMap R _ e + algebraMap R _ d) +
      algebraMap R _ b * algebraMap R _ e) * hYs + (algebraMap R _ e) ^ 2 * hcs
  have hTP : T ∈ P := by
    have hdisj : Disjoint (M.primeCompl : Set R) P :=
      Set.disjoint_left.mpr fun r hr hrP => hr (hPM hrP)
    rw [← IsLocalization.under_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hPp
      hdisj, Ideal.under, Ideal.mem_comap, hTmap]
    exact Ideal.mul_mem_right _ _ hmem
  -- in `R_N`: `b d (d - e) = a e²`
  have hT0 := (hker T).mpr hTP
  set B := algebraMap R (Localization.AtPrime N) b
  set D := algebraMap R (Localization.AtPrime N) d
  set E := algebraMap R (Localization.AtPrime N) e
  set A' := algebraMap R (Localization.AtPrime N) a
  have heq : B * D * (D - E) = A' * E ^ 2 := by
    simp only [hT_def, map_sub, map_mul, map_pow] at hT0
    linear_combination hT0
  have hE0 : E ≠ 0 := fun h => he (hPM ((hker e).mp h))
  have hA0 : A' ≠ 0 := fun h => haN (hPN ((hker a).mp h))
  have hrhs : A' * E ^ 2 ≠ 0 := mul_ne_zero hA0 (pow_ne_zero 2 hE0)
  have hD0 : D ≠ 0 := fun h => hrhs (by rw [← heq, h]; ring)
  have hDE0 : D - E ≠ 0 := fun h => hrhs (by rw [← heq, h]; ring)
  -- compare additive valuations
  exact false_of_addVal_eq B D E A' hwb (hw_unit a haN) hD0 hE0 hDE0 heq

/-- **A torch ring whose regular locus contains a nonempty open set has finitely many maximal
ideals.** -/
theorem finite_maximal_of_regular_open (h : IsTorch R)
    (hJ0 : ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R) :
    {I : Ideal R | I.IsMaximal}.Finite := by
  obtain ⟨U, hU, ⟨p, hp⟩, hUreg⟩ := hJ0
  obtain ⟨_, ⟨f, rfl⟩, hpf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hU
  have hfN : ∀ N : Ideal R, N.IsMaximal → f ∈ N := by
    intro N hN
    by_contra hf
    have : (⟨N, hN.isPrime⟩ : PrimeSpectrum R) ∈ regularLocus R :=
      hUreg (hfU ((PrimeSpectrum.mem_basicOpen f _).mpr hf))
    exact not_isRegularLocalRing h N this
  obtain ⟨-, ⟨P, hPp, hPmin, -, -, hPh⟩, -, -⟩ := h
  have hfP : f ∉ P := fun hf => (PrimeSpectrum.mem_basicOpen f p).mp hpf
    (hPmin p.asIdeal p.isPrime hf)
  have hf0 : Ideal.span {Ideal.Quotient.mk P f} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have hfin := hPh.2.finite_maximal _ hf0
  refine (hfin.image (Ideal.comap (Ideal.Quotient.mk P))).subset fun N hN => ?_
  have hN : N.IsMaximal := hN
  have hPN : P ≤ N := hPmin N hN.isPrime
  have hcm : Ideal.comap (Ideal.Quotient.mk P) (N.map (Ideal.Quotient.mk P)) = N := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hPN]
  have hmax : (N.map (Ideal.Quotient.mk P)).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective hN).resolve_left
      fun htop => hN.ne_top ?_
    rw [← hcm, htop, Ideal.comap_top]
  refine ⟨N.map (Ideal.Quotient.mk P), ⟨hmax, ?_⟩, hcm⟩
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem _ (hfN N hN)


end Torch

end DartLean
