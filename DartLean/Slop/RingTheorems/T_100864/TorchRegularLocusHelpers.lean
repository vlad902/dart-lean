module

public import DartLean.Slop.CommutativeAlgebra.TorchRegularPoints
public import DartLean.Slop.RingProperties.P_67.Meta


@[expose] public section

universe u

namespace DartLean

namespace Torch

/-! # The regular locus of a torch ring is `{P}` (T_100864)

Let `R` be a torch (`PROP_000167`) with unique minimal prime `P`.  `TorchRegularPoints` shows
that `P` is a regular point and that no *maximal* ideal is one.  Here every prime `Q ≠ P` is shown
non-regular (`eq_of_isRegularLocalRing`), so `regularLocus R = {P}` (`regularLocus_eq_singleton`).

Suppose `R_Q` is regular, so a domain; then `P R_Q = 0` and every `z ∈ P` is killed by some
`s ∉ Q`.  Pick `0 ≠ x ∈ P` and a maximal `M ⊇ ann x`, so `x ≠ 0` in the chain ring `R_M`, and
`q ∈ Q ∖ P`.
* *`Q ⊆ M`.*  In `R_M`, `q ∉ x R_M` (else `q ∈ P R_M ∩ R = P`), so `x = q c` with `c = z / u`;
  then `q z ∈ P`, so `z ∈ P` and `s z = 0` for some `s ∉ Q`.  Again `s ∉ q R_M`
  (else `s ∈ Q R_M ∩ R = Q`), so `q = s d` in `R_M` and `x u = q z = d s z = 0` there:
  contradiction.
* *`Q ⊄ M`.*  `R_Q` is a local Bezout (`IsBezout.of_localization`) domain, so a valuation ring;
  it is not a field (else `Q ⊆ P`), so it is a DVR.  The quadratic Hensel argument of
  `not_isRegularLocalRing` runs verbatim with `Q` in place of the maximal ideal `N` there: it only
  uses `t ∈ Q ∖ M` and `a ∈ M ∖ Q` (`M ⊄ Q`, else `Q = M`).
-/

variable {R : Type u} [CommRing R]

/-- Contraction of an extended prime: for primes `I ≤ M`, `r / 1 ∈ I R_M` forces `r ∈ I`. -/
theorem mem_of_algebraMap_mem_map {M I : Ideal R} [M.IsPrime] (hI : I.IsPrime) (hIM : I ≤ M)
    {r : R} (hr : algebraMap R (Localization.AtPrime M) r ∈
      I.map (algebraMap R (Localization.AtPrime M))) : r ∈ I := by
  have hdisj : Disjoint (M.primeCompl : Set R) I :=
    Set.disjoint_left.mpr fun r hr hrI => hr (hIM hrI)
  rw [← IsLocalization.under_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) hI
    hdisj, Ideal.under, Ideal.mem_comap]
  exact hr

/-- **Only the minimal prime of a torch ring is a regular point.** -/
theorem eq_of_isRegularLocalRing (h : IsTorch R) {P₀ : Ideal R} (hP₀ : P₀.IsPrime)
    (hP₀min : ∀ Q : Ideal R, Q.IsPrime → P₀ ≤ Q) (Q : Ideal R) [hQ : Q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime Q)) : Q = P₀ := by
  obtain ⟨hloc, ⟨P, hPp, hPmin, hP0, hPuni, -⟩, hbez, hAMV⟩ := h
  have hPP₀ : P = P₀ := le_antisymm (hPmin P₀ hP₀) (hP₀min P hPp)
  subst hPP₀
  by_contra hQP
  have : IsDomain (Localization.AtPrime Q) := isDomain_of_isRegularLocalRing _
  have hPQ : P ≤ Q := hPmin Q hQ
  obtain ⟨q, hqQ, hqP⟩ : ∃ q ∈ Q, q ∉ P :=
    Set.not_subset.mp fun hle : Q ≤ P => hQP (le_antisymm hle hPQ)
  -- the kernel of `R → R_Q` is `P`
  have hker : ∀ y : R, algebraMap R (Localization.AtPrime Q) y = 0 ↔ y ∈ P := by
    intro y
    constructor
    · intro hy
      obtain ⟨⟨s, hs⟩, hsy⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ y).mp hy
      exact (hPp.mem_or_mem (hsy ▸ P.zero_mem)).resolve_left fun hsP => hs (hPQ hsP)
    · intro hy
      exact ((isNilpotent_of_mem hPmin hy).map (algebraMap R _)).eq_zero
  have hkill : ∀ z ∈ P, ∃ s ∉ Q, s * z = 0 := by
    intro z hz
    obtain ⟨⟨s, hs⟩, hsz⟩ :=
      (IsLocalization.map_eq_zero_iff Q.primeCompl _ z).mp ((hker z).mpr hz)
    exact ⟨s, hs, hsz⟩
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
  have hchain := (hAMV M hM).1
  by_cases hQM : Q ≤ M
  · -- elementary chain-ring argument
    set ι := algebraMap R (Localization.AtPrime M)
    rcases hchain (Ideal.span {ι x}) (Ideal.span {ι q}) with hle | hle
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
        (hle (Ideal.mem_span_singleton_self (ι x)))
      obtain ⟨⟨z, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl c
      have hcs : IsLocalization.mk' (Localization.AtPrime M) z (⟨u, hu⟩ : M.primeCompl) * ι u =
          ι z := IsLocalization.mk'_spec _ z ⟨u, hu⟩
      have hqz : ι (q * z) = ι (x * u) := by
        rw [map_mul, map_mul, ← hc, ← hcs]; ring
      have hqzP : q * z ∈ P := by
        refine mem_of_algebraMap_mem_map hPp hPM ?_
        rw [hqz, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hxP)
      have hzP : z ∈ P := (hPp.mem_or_mem hqzP).resolve_left hqP
      obtain ⟨s, hsQ, hsz⟩ := hkill z hzP
      rcases hchain (Ideal.span {ι s}) (Ideal.span {ι q}) with hle' | hle'
      · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
          (hle' (Ideal.mem_span_singleton_self (ι s)))
        refine hsQ (mem_of_algebraMap_mem_map hQ hQM ?_)
        rw [← hd]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hqQ)
      · obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
          (hle' (Ideal.mem_span_singleton_self (ι q)))
        have hxu : ι (x * u) = 0 := by
          rw [← hqz, map_mul, ← hd, mul_assoc, ← map_mul, hsz, map_zero, mul_zero]
        have hu' : IsUnit (ι u) :=
          IsLocalization.map_units (Localization.AtPrime M) (⟨u, hu⟩ : M.primeCompl)
        rw [map_mul] at hxu
        exact hxM ((hu'.mul_left_eq_zero).mp hxu)
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
        (hle (Ideal.mem_span_singleton_self (ι q)))
      refine hqP (mem_of_algebraMap_mem_map hPp hPM ?_)
      rw [← hc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hxP)
  -- Hensel argument with `Q` in place of a maximal ideal
  have hMQ : ¬ M ≤ Q := fun hle => hQM (hM.eq_of_le hQ.ne_top hle ▸ le_rfl)
  -- `R_Q` is not a field, else `Q ≤ P`
  have hnf : ¬ IsField (Localization.AtPrime Q) := by
    intro hf
    apply hQP
    refine le_antisymm (fun y hy => ?_) hPQ
    rw [← hker]
    have : algebraMap R (Localization.AtPrime Q) y ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hy
    rwa [(IsLocalRing.isField_iff_maximalIdeal_eq).mp hf, Ideal.mem_bot] at this
  -- so `R_Q` is a DVR
  have : IsBezout (Localization.AtPrime Q) := IsBezout.of_localization Q.primeCompl
  have hval : ValuationRing (Localization.AtPrime Q) := inferInstance
  have hdvr : IsDiscreteValuationRing (Localization.AtPrime Q) :=
    ((IsDiscreteValuationRing.TFAE (Localization.AtPrime Q) hnf).out 1 2).mpr hval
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
  -- the additive valuation of `R_Q`, pulled back to `R`
  let w : R → ℕ∞ := fun r =>
    IsDiscreteValuationRing.addVal (Localization.AtPrime Q) (algebraMap R _ r)
  have hw_unit : ∀ r, r ∉ Q → w r = 0 := fun r hr =>
    IsDiscreteValuationRing.addVal_eq_zero_iff.mpr
      (IsLocalization.map_units (Localization.AtPrime Q) (⟨r, hr⟩ : Q.primeCompl))
  have hw_pos : ∀ r, r ∈ Q → 1 ≤ w r := by
    intro r hr
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have hu := IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0
    have : algebraMap R (Localization.AtPrime Q) r ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hr
    exact (IsLocalRing.mem_maximalIdeal _).mp this hu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime Q)
  obtain ⟨⟨π, s⟩, hπs⟩ := IsLocalization.surj Q.primeCompl ϖ
  simp only at hπs
  have hws : IsDiscreteValuationRing.addVal _ (algebraMap R (Localization.AtPrime Q) s) = 0 :=
    hw_unit s s.property
  have hwπ : w π = 1 := by
    change IsDiscreteValuationRing.addVal _ (algebraMap R _ π) = 1
    rw [← hπs, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      hws, add_zero]
  -- `t ∈ Q ∖ M` and `a ∈ M ∖ Q`
  obtain ⟨t, htQ, htM⟩ := Set.not_subset.mp hQM
  obtain ⟨a, haM, haQ⟩ := Set.not_subset.mp hMQ
  -- `b ∉ M` with `w b = 1`
  obtain ⟨b, hbM, hwb⟩ : ∃ b, b ∉ M ∧ w b = 1 := by
    by_cases hπM : π ∈ M
    · refine ⟨π + t ^ 2, fun h => htM (hM.isPrime.mem_of_pow_mem 2 (by
        simpa using M.sub_mem h hπM)), ?_⟩
      have ht2 : w π < w (t ^ 2) := by
        rw [hwπ]
        change 1 < IsDiscreteValuationRing.addVal _ (algebraMap R _ (t ^ 2))
        rw [map_pow, IsDiscreteValuationRing.addVal_pow]
        have := hw_pos t htQ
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
    refine mem_of_algebraMap_mem_map hPp hPM ?_
    rw [hTmap]
    exact Ideal.mul_mem_right _ _ hmem
  -- in `R_Q`: `b d (d - e) = a e²`
  have hT0 := (hker T).mpr hTP
  set B := algebraMap R (Localization.AtPrime Q) b
  set D := algebraMap R (Localization.AtPrime Q) d
  set E := algebraMap R (Localization.AtPrime Q) e
  set A' := algebraMap R (Localization.AtPrime Q) a
  have heq : B * D * (D - E) = A' * E ^ 2 := by
    simp only [hT_def, map_sub, map_mul, map_pow] at hT0
    linear_combination hT0
  have hE0 : E ≠ 0 := fun h => he (hPM ((hker e).mp h))
  have hA0 : A' ≠ 0 := fun h => haQ (hPQ ((hker a).mp h))
  have hrhs : A' * E ^ 2 ≠ 0 := mul_ne_zero hA0 (pow_ne_zero 2 hE0)
  have hD0 : D ≠ 0 := fun h => hrhs (by rw [← heq, h]; ring)
  have hDE0 : D - E ≠ 0 := fun h => hrhs (by rw [← heq, h]; ring)
  -- compare additive valuations
  let v := IsDiscreteValuationRing.addVal (Localization.AtPrime Q)
  have hvB : v B = 1 := hwb
  have hvA : v A' = 0 := hw_unit a haQ
  have hfin : ∀ z : Localization.AtPrime Q, z ≠ 0 → ∃ n : ℕ, v z = n := fun z hz =>
    ENat.ne_top_iff_exists.mp (fun h => hz (IsDiscreteValuationRing.addVal_eq_top_iff.mp h)) |>.imp
      fun _ h => h.symm
  obtain ⟨i, hi⟩ := hfin D hD0
  obtain ⟨j, hj⟩ := hfin E hE0
  obtain ⟨k, hk⟩ := hfin (D - E) hDE0
  have hval := congrArg v heq
  simp only [v, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow] at hval
  change v B + v D + v (D - E) = v A' + 2 • v E at hval
  rw [hvB, hvA, hi, hj, hk] at hval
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

/-- **The regular locus of a torch ring is the single point `P`** (its minimal prime). -/
theorem regularLocus_eq_singleton (h : IsTorch R) :
    ∃ p : PrimeSpectrum R, regularLocus R = {p} := by
  obtain ⟨P, hP, hPmin, hreg⟩ := exists_mem_regularLocus h
  refine ⟨⟨P, hP⟩, Set.eq_singleton_iff_unique_mem.mpr ⟨hreg hP, fun q hq => ?_⟩⟩
  have := q.isPrime
  exact PrimeSpectrum.ext (eq_of_isRegularLocalRing h hP hPmin q.asIdeal hq)

/-- **A torch ring that is J-0 is J-1**: a nonempty open subset of the singleton regular locus is
the regular locus itself. -/
theorem isOpen_regularLocus_of_J0 (h : IsTorch R)
    (hJ0 : ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ regularLocus R) :
    IsOpen (regularLocus R) := by
  obtain ⟨U, hU, hUne, hUreg⟩ := hJ0
  obtain ⟨p, hp⟩ := regularLocus_eq_singleton h
  rw [hp] at hUreg ⊢
  rwa [← (Set.subset_singleton_iff_eq.mp hUreg).resolve_left hUne.ne_empty]

end Torch

end DartLean
