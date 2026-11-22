module

public import DartLean.RingProperties.P_68.Def
public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.RingTheory.Bezout
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

@[expose] public section

universe u

namespace DartLean

/-! # `T_100444` — a GCD domain of Krull dimension `≤ 1` is Bézout

**Citation** (`T_100444/CITE.yaml`): D. D. Anderson, *GCD domains, Gauss' lemma, and contents of
polynomials*, in S. T. Chapman and S. Glaz (eds.), *Non-Noetherian Commutative Ring Theory*,
Math. Appl. 520, Kluwer (2000) 1–31, Theorem 4.8 (a GCD domain with treed spectrum, in particular
one of Krull dimension one, is Bézout).

**Generalization.**  The entry has Krull dimension `= 1`; the theorem `T_100444_le` takes
Krull dimension `≤ 1`.  Only the `= 1` row is recorded: the `0` row adds nothing to DaRT, since a
commutative domain of dimension `0` is a field.  The proof is elementary and uses no Prüfer theory.

Proof (`isBezout_of_gcd_of_krullDimLE_one`): for `a, b` write `a = d a'`, `b = d b'` with
`d = gcd a b` and `gcd a' b'` a unit.  If `(a', b') ≠ R` it lies in a maximal ideal `M`; when
`a' ≠ 0`, every prime between `(a')` and `M` is nonzero hence maximal (dimension `≤ 1`), so
`M` is a minimal prime over `(a')`.  Then `b' ∈ M` gives `y ∉ √(a')` with `(b' y)ⁿ ∈ (a')`
(`Ideal.iUnion_minimalPrimes`); `a'` is coprime to `b'ⁿ`, so `a' ∣ yⁿ`, contradicting
`y ∉ √(a')`.  (If `a' = 0` then `b' ∼ gcd 0 b'` is a unit.)  So `(a', b') = R`, whence
`(a, b) = (d)`. -/

section Comm

variable {R : Type u} [CommRing R] [IsDomain R] [GCDMonoid R]

/-- **A GCD domain of Krull dimension `≤ 1` is Bézout.** -/
theorem isBezout_of_gcd_of_krullDimLE_one [Ring.KrullDimLE 1 R] : IsBezout R := by
  classical
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro a b
  obtain ⟨a', b', ha, hb, hu⟩ := extract_gcd a b
  set d := gcd a b with hd
  -- the reduced pair generates the unit ideal
  have htop : Ideal.span {a', b'} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have ha'M : a' ∈ M := hle (Ideal.subset_span (by simp))
    have hb'M : b' ∈ M := hle (Ideal.subset_span (by simp))
    by_cases ha0 : a' = 0
    · subst ha0
      have : IsUnit b' := (gcd_zero_left' b').isUnit_iff.mp hu
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hb'M this)
    have hmin : M ∈ (Ideal.span {a'}).minimalPrimes := by
      refine ⟨⟨hM.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr ha'M⟩, ?_⟩
      rintro P ⟨hP, hPa⟩ hPM
      have hP0 : P ≠ ⊥ := fun h => ha0 (by
        have : a' ∈ P := (Ideal.span_singleton_le_iff_mem _).mp hPa
        rwa [h, Ideal.mem_bot] at this)
      exact ((hP.isMaximal_of_ne_bot hP0).eq_of_le hM.ne_top hPM).ge
    have hmem : b' ∈ ⋃ p ∈ (Ideal.span {a'}).minimalPrimes, (p : Set R) :=
      Set.mem_biUnion hmin hb'M
    rw [Ideal.iUnion_minimalPrimes] at hmem
    obtain ⟨y, hy, n, hn⟩ := hmem
    have hrel : IsRelPrime a' (b' ^ n) :=
      IsRelPrime.pow_right fun c hca hcb => isUnit_of_dvd_unit (dvd_gcd hca hcb) hu
    rw [Ideal.mem_span_singleton, mul_pow] at hn
    exact hy ⟨n, Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left hn)⟩
  -- hence `(a, b) = (d)`
  refine ⟨d, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ⟨a', ha⟩
    · exact Ideal.mem_span_singleton.mpr ⟨b', hb⟩
  · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
    have h1 : (1 : R) ∈ Ideal.span {a', b'} := htop ▸ Submodule.mem_top
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h1
    refine Ideal.mem_span_pair.mpr ⟨u, v, ?_⟩
    calc u * a + v * b = d * (u * a' + v * b') := by rw [ha, hb]; ring
      _ = d := by rw [huv, mul_one]

end Comm

variable {R : Type u} [Ring R]

/-- **T_100444, uniform form** (`DIM_000001 ≤ 1`): a GCD domain of classical Krull dimension `≤ 1` is
a Bézout domain on both sides. -/
theorem T_100444_le (h123 : P_123 R) (hdim : ringClassicalKrullDim R ≤ 1) :
    P_68.left R ∧ P_68.right R := by
  obtain ⟨hcomm, hdom, ⟨_⟩⟩ := h123
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ hcomm
  have : Ring.KrullDimLE 1 R := by
    rw [Ring.krullDimLE_iff, ← ringClassicalKrullDim_eq_ringKrullDim]
    exact_mod_cast hdim
  have hleft : P_68.left R := ⟨hdom, isBezout_of_gcd_of_krullDimLE_one⟩
  exact ⟨hleft, RingProperty.right_of_isMulCommutative hcomm hleft⟩

/-- **T_100444** (`T_100444/LOG.yaml`, DaRT side codes `0 ∧ dim 1 ⟹ 1`): *GCD domain ∧ Krull
dimension (classical) `1` ⟹ Bézout domain on both sides*. -/
@[dart_ring_theorem]
theorem T_100444 : P_123 R ∧ ringClassicalKrullDim R = 1 → P_68.left R ∧ P_68.right R :=
  fun ⟨h, hd⟩ => T_100444_le h hd.le

end DartLean
