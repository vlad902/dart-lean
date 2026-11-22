module

public import DartLean.Slop.RingProperties.P_167.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Valuation.FGCStructure

@[expose] public section

universe u

namespace DartLean

/-!
# Every torch ring is uncountable

**`not_isTorch_of_countable` — no countable commutative ring is a torch (DART `PROP_000167`).**

This is the general form of the "no cheap witness" obstruction recorded in `P_167/Meta.lean`.
`P_167/Meta.lean` only rules out the *split* candidates `R = D ⋉ M`, and only by a
hands-on argument (Bézout ⟹ `M` divisible ⟹ the relevant localization of `D` must be a maximal
valuation domain, which `ℤ_(p)` is not).  The theorem below subsumes all of that and needs
none of it: **countability alone** is incompatible with DART's five torch conditions, whatever
shape the ring has.

The proof uses only three of the five conditions — (1) `R` is not local, (2) the minimal prime
`P` is nonzero, (5) every `R_𝔪` is an almost maximal valuation ring — plus the Shores–Wiegand
cardinality bound already formalized in `DartLean/Slop/Completion/CountableMaximal.lean`:

* `P` is contained in every prime and `R ⧸ P` is a domain, so `P` is the nilradical: every
  `x ∈ P` is nilpotent.  Pick `x ≠ 0` (condition 2).
* The annihilator of `x` is proper, so it sits inside some maximal ideal `𝔪`, and then
  `x/1 ≠ 0` in `A := R_𝔪`.
* `A` is countable (it is an image of `R × 𝔪ᶜ`) and, by condition (5), an almost maximal
  valuation ring.  So `A ⧸ (x/1)` is a countable *maximal* valuation ring, hence **Artinian**
  (`isArtinianRing_of_congruenceSolvable`: a countable congruence-solvable ring is Artinian —
  Shores–Wiegand, *Rings whose finitely generated modules are direct sums of cyclics*,
  J. Algebra **32** (1974) 152–172, Theorem 6.9, step 2).
* `x/1` is nilpotent, so it lies in every prime of `A`; primes of `A` therefore correspond to
  primes of `A ⧸ (x/1)`, which are all maximal.  In particular `P·A` — a prime of `A`, since
  `P ⊆ 𝔪` — is maximal, so `P·A = 𝔪·A` and hence `P = 𝔪` (localization is injective on primes
  disjoint from the multiplicative set).
* But `P` lies inside *every* prime of `R`, so `P = 𝔪` maximal forces `𝔪` to be the unique
  maximal ideal: `R` is local, contradicting condition (1).

**Consequence for the metaproperty walls.**  Every `MP_*` cell of `PROP_000167` that needs a
witness ring (`MP_1`, `MP_2`, `MP_7`, `MP_9`, `MP_12`, `MP_14` — see `P_167/Meta.lean`) needs an
*uncountable* one.  In particular no ring built out of `ℤ`, `ℚ`, a countable field, a countable
valuation domain, `Localization`s and `TrivSqZeroExt`s of those can ever serve, which is exactly
why DART's own torches (`RING_000144`/`RING_000145`/`RING_000146`, Osofsky's and Facchini's) start
from `Frac(ℂ[[x^ℚ]])`.
-/

namespace Torch

variable {A : Type u} [CommRing A]

/-- A localization of a countable commutative ring is countable. -/
theorem countable_localization {R : Type u} [CommRing R] [Countable R] (S : Submonoid R) :
    Countable (Localization S) :=
  (IsLocalization.mk'_surjective (M := S) (S := Localization S)).countable

end Torch

/-- **No countable commutative ring is a torch** (DART `PROP_000167`).

Only conditions (1), (2) and (5) of `Torch.IsTorch` are used; Bézout (4) and the `h`-local
clause (3) are not needed.  See the module docstring for the argument. -/
theorem not_isTorch_of_countable (R : Type u) [CommRing R] [Countable R] :
    ¬ Torch.IsTorch R := by
  classical
  rintro ⟨hnloc, ⟨P, hPp, hPmin, hP0, -, -⟩, -, h5⟩
  -- (2) a nonzero element of the minimal prime, necessarily nilpotent
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hxnil : IsNilpotent x := by
    rw [← mem_nilradical, nilradical_eq_sInf]
    exact Ideal.mem_sInf.mpr fun {J} hJ ↦ hPmin J hJ hxP
  have hnt : Nontrivial R := ⟨⟨x, 0, hx0⟩⟩
  -- a maximal ideal `m` at which `x` survives
  have hann : (Ideal.span {x} : Ideal R).annihilator ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ (Ideal.span {x} : Ideal R).annihilator := h ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton] at h1
    exact hx0 (by simpa using h1)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hann
  have : m.IsMaximal := hm
  have : m.IsPrime := hm.isPrime
  set A : Type u := Localization.AtPrime m with hA
  have : Countable A := Torch.countable_localization _
  set y : A := algebraMap R A x with hy
  have hy0 : y ≠ 0 := by
    intro h
    rw [hy, IsLocalization.map_eq_zero_iff m.primeCompl] at h
    obtain ⟨s, hs⟩ := h
    refine s.property (hle ?_)
    rw [Submodule.mem_annihilator_span_singleton]
    simpa using hs
  -- (5) `A` is an almost maximal valuation ring, so `A ⧸ (y)` is congruence-solvable
  obtain ⟨-, hquot⟩ := h5 m hm
  set I : Ideal A := Ideal.span {y} with hI
  have hI0 : I ≠ ⊥ := by
    rw [hI, Ne, Ideal.span_singleton_eq_bot]
    exact hy0
  have : Countable (A ⧸ I) := Quotient.countable
  have : IsArtinianRing (A ⧸ I) :=
    isArtinianRing_of_congruenceSolvable
      (DartLean.Torch.IsMaximalCongruence.congruenceSolvable (hquot I hI0).2)
  -- `P·A` is a prime of `A` containing the nilpotent `y`, hence maximal
  have hPm : P ≤ m := hPmin m inferInstance
  have hdisj : Disjoint (m.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun a ha haP ↦ ha (hPm haP)
  set Pa : Ideal A := P.map (algebraMap R A) with hPa
  have hPaP : Pa.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl A P hPp hdisj
  have hIle : I ≤ Pa := by
    rw [hI, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hxP
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ Pa := by
    rw [Ideal.mk_ker]; exact hIle
  have hqp : (Pa.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hqm : (Pa.map (Ideal.Quotient.mk I)).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal _).mp hqp
  have hPamax : Pa.IsMaximal := by
    have h := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (K := Pa.map (Ideal.Quotient.mk I))
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIle] at h
  -- so `P·A = 𝔪·A`, whence `P = 𝔪`
  have hmne : m.map (algebraMap R A) ≠ ⊤ := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal]
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have heq : Pa = m.map (algebraMap R A) := hPamax.eq_of_le hmne (Ideal.map_mono hPm)
  have hPeqm : P = m := by
    have h1 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A hPp hdisj
    have h2 := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl A
      (hm.isPrime) (disjoint_compl_left)
    rw [← hPa, heq, h2] at h1
    exact h1.symm
  -- (1) but then `R` is local
  refine hnloc (IsLocalRing.of_unique_max_ideal ⟨m, hm, fun J hJ ↦ ?_⟩)
  exact (hm.eq_of_le hJ.ne_top (hPeqm ▸ hPmin J hJ.isPrime)).symm

/-- The `RingProperty` phrasing: `P_167` fails on every countable ring. -/
theorem not_P_167_left_of_countable (R : Type u) [Ring R] [Countable R] : ¬ P_167.left R := by
  rintro ⟨hcomm, htorch⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact not_isTorch_of_countable R htorch

/-- **A DaRT-shaped rule that DaRT does not have**: *"ring is countable `===>` ring is NOT a
torch"*, i.e. `P_149 → ¬ P_167.left` (and, both properties being symmetric, its mirror).

DaRT already derives `NOT torch` from `local` (`LOG_000518`), from `reduced` (`LOG_000534`),
from `NOT FGC` (`LOG_000504`) and from `dim 0` (`LOG_000535`); countability is an independent
new source, and it is the one that explains why both of DaRT's torch witnesses
(`RING_000145`, `RING_000146`) have to be built over `Frac(ℂ[[x^ℚ]])`. -/
theorem not_P_167_left_of_P_149 {R : Type u} [Ring R] (h : P_149 R) : ¬ P_167.left R :=
  letI : Countable R := h
  not_P_167_left_of_countable R

end DartLean
