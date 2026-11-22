module

public import DartLean.Slop.Rings.R_77.Def
public import DartLean.Slop.CommutativeAlgebra.QuadraticOrder
public import DartLean.RingProperties.P_114.Def
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_168.Def
public import DartLean.Slop.Valuation.AlmostMaximal
public import Mathlib.RingTheory.DedekindDomain.PID

@[expose] public section

/-! # `R_77`: ring-property facts

Proofs of `P_m` facts about `R_77` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `RING_000077` (`ℤ[√-5]`) does not have stable range 1 (`PROP_000027`): with `a = 2`,
`b = -7`, `x = 4` we have `x a + b = 1`, but `2 - 7y` is never a unit, since its norm
`(2 - 7p)² + 245 q²` is `≡ 4 (mod 7)`, never `1`. -/
@[dart_ring_property]
theorem not_P_27_R_77 : ¬ P_27 R_77 := by
  have key : ∀ y : R_77, ¬ IsUnit ((2 : R_77) + y * (-7 : R_77)) := by
    intro y hy
    have hn := (Zsqrtd.norm_eq_one_iff' (d := -5) (by norm_num) _).mpr hy
    obtain ⟨p, q⟩ := y
    simp only [Zsqrtd.norm_def] at hn
    have h1 : (2 + (⟨p, q⟩ : Zsqrtd (-5)) * (-7 : Zsqrtd (-5))).re = 2 - 7 * p := by
      simp [Zsqrtd.re_ofNat]; ring
    have h2 : (2 + (⟨p, q⟩ : Zsqrtd (-5)) * (-7 : Zsqrtd (-5))).im = -7 * q := by
      simp [Zsqrtd.im_ofNat]; ring
    rw [h1, h2] at hn
    have h3 : (2 - 7 * p) ^ 2 + 245 * q ^ 2 = 1 := by linarith
    have h4 : (2 - 7 * p) ^ 2 + 245 * q ^ 2 = 4 + 7 * (7 * p ^ 2 - 4 * p + 35 * q ^ 2) := by ring
    omega
  intro h
  have hx : (4 : R_77) * 2 + (-7 : R_77) = 1 := by norm_num
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_77) 2 (-7) 4 hx key
    (p₂₇_iff_isStableRange1.mp h)

end

section

/-- The arithmetic maximality condition for `ℤ[√-5]` (`t = 0`, `n = 5`, discriminant `-20`).

`den v ^ 2 ∣ -20` leaves `den v ∈ {1, 2}`; the case `den v = 2` is killed by reducing
`4·norm = trace² + 5·num(v)²` modulo `4`: with `num v` odd this forces a square `≡ 3 (mod 4)`. -/
theorem R_77_den_eq_one (u v : ℚ)
    (hs : ∃ z : ℤ, (z : ℚ) = 2 * u + v * ((0 : ℤ) : ℚ))
    (hN : ∃ z : ℤ, (z : ℚ) = u ^ 2 + u * v * ((0 : ℤ) : ℚ) + v ^ 2 * ((5 : ℤ) : ℚ)) :
    v.den = 1 := by
  have hdvd := quadratic_den_sq_dvd (t := 0) (n := 5) hs hN
  have h20 : ((v.den : ℤ)) ^ 2 ∣ 20 := by
    have h : ((0 : ℤ) ^ 2 - 4 * 5) = -20 := by norm_num
    rw [h, dvd_neg] at hdvd
    exact hdvd
  have hpos : 0 < v.den := v.pos
  have hle : ((v.den : ℤ)) ^ 2 ≤ 20 := Int.le_of_dvd (by norm_num) h20
  have hd4 : v.den ≤ 4 := by
    by_contra hcon
    push Not at hcon
    have : (5 : ℤ) ≤ (v.den : ℤ) := by exact_mod_cast hcon
    nlinarith
  by_contra hne
  have h3 : v.den ≠ 3 := by rintro h3; rw [h3] at h20; norm_num at h20
  have h4 : v.den ≠ 4 := by rintro h4; rw [h4] at h20; norm_num at h20
  have hd2 : v.den = 2 := by omega
  obtain ⟨z1, h1⟩ := hs
  obtain ⟨z2, h2'⟩ := hN
  have hz1 : (z1 : ℚ) = 2 * u := by rw [h1]; push_cast; ring
  have hz2 : (z2 : ℚ) = u ^ 2 + 5 * v ^ 2 := by rw [h2']; push_cast; ring
  have hvc : ((v.num : ℤ) : ℚ) = 2 * v := by
    have h := Rat.mul_den_eq_num v
    rw [hd2] at h
    push_cast at h ⊢
    linarith
  have key : 4 * z2 = z1 ^ 2 + 5 * v.num ^ 2 := by
    have hq : ((4 * z2 : ℤ) : ℚ) = ((z1 ^ 2 + 5 * v.num ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hz2, hz1, hvc]
      ring
    exact_mod_cast hq
  have hcodd : ¬ ((2 : ℤ) ∣ v.num) := by
    intro hdd
    have hn : (2 : ℕ) ∣ v.num.natAbs := by
      have h := Int.natAbs_dvd_natAbs.mpr hdd
      simpa using h
    have hred := v.reduced
    rw [hd2] at hred
    have hg := Nat.dvd_gcd hn (dvd_refl 2)
    rw [hred] at hg
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.num = 2 * k + 1 := ⟨v.num / 2, by omega⟩
  have hmod : ∀ x y z : ZMod 4, 4 * z ≠ x ^ 2 + 5 * (2 * y + 1) ^ 2 := by decide
  refine hmod (z1 : ZMod 4) (k : ZMod 4) (z2 : ZMod 4) ?_
  have hz : ((4 * z2 : ℤ) : ZMod 4) = ((z1 ^ 2 + 5 * (2 * k + 1) ^ 2 : ℤ) : ZMod 4) := by
    rw [key, hk]
  push_cast at hz
  exact hz

/-- **`ℤ[√-5]` is the maximal order of `ℚ(√-5)`.**  Instantiation of
`isIntegrallyClosed_of_quadratic` at `t = 0`, `n = 5`, with `σ = star` the usual conjugation. -/
theorem R_77_isIntegrallyClosed : IsIntegrallyClosed (Zsqrtd (-5)) := by
  refine isIntegrallyClosed_of_quadratic (t := 0) (n := 5) Zsqrtd.sqrtd
    (starRingEnd (Zsqrtd (-5))) ?_ ?_ ?_ ?_ ?_
  · ext <;> simp
  · ext <;> simp [starRingEnd_apply, Zsqrtd.re_star, Zsqrtd.im_star]
  · exact fun a => ⟨a.re, a.im, by ext <;> simp⟩
  · intro p q h
    rw [Zsqrtd.ext_iff] at h
    simpa using h
  · exact quadratic_arith_of_den_eq_one R_77_den_eq_one

/-- **`PROP_000111` ("Dedekind domain") for `RING_000077`.**  `ℤ√(-5)` is a domain, Noetherian
and of dimension `≤ 1` (all from `R_77/Def.lean`), and integrally closed by
`R_77_isIntegrallyClosed`. -/
@[dart_ring_property]
theorem P_111_R_77 : P_111 R_77 := by
  dsimp [P_111, R_77]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  have hic := R_77_isIntegrallyClosed
  exact (isDedekindDomain_iff (Zsqrtd (-5)) (FractionRing (Zsqrtd (-5)))).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} hx ↦ (isIntegrallyClosed_iff (FractionRing (Zsqrtd (-5)))).mp hic hx⟩

end

section

/-! ### `PROP_000070` (hereditary) for `RING_000077`, `ℤ[√-5]`

`ℤ[√-5]` is a Dedekind domain (`P_111_R_77`) and over a Dedekind domain every ideal is
projective (`T_267Aux.projective_of_isDedekindDomain`).  `R_77` is commutative, so the right-hand
cell follows.

The maximality of the order `ℤ[√-5]` is `R_77_isIntegrallyClosed`: `-5 ≡ 3 mod 4`, so
`ℤ[√-5] = 𝓞_{ℚ(√-5)}`. -/

@[dart_ring_property]
theorem P_70_left_R_77 : P_70.left R_77 :=
  have : IsDedekindDomain R_77 := P_111_R_77.2
  fun I ↦ T_267Aux.projective_of_isDedekindDomain I

@[dart_ring_property]
theorem P_70_right_R_77 : P_70.right R_77 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_70_left_R_77

end

section

/-- The classical failure of unique factorization in `ℤ[√-5]`: `6 = 2·3 = (1+√-5)(1-√-5)` are two
genuinely different factorizations into irreducibles, witnessed here by showing `2` is irreducible
but not prime (it divides `(1+√-5)(1-√-5)` without dividing either factor), which contradicts
`UniqueFactorizationMonoid.irreducible_iff_prime`. -/
theorem R_77_no_norm_two {re im : ℤ} (h : re * re + 5 * (im * im) = 2) : False := by
  have him : im = 0 := by nlinarith [mul_self_nonneg re, mul_self_nonneg im]
  subst him
  have h1 : -2 ≤ re := by nlinarith [mul_self_nonneg (re + 2)]
  have h2 : re ≤ 2 := by nlinarith [mul_self_nonneg (re - 2)]
  interval_cases re <;> omega

theorem R_77_norm_ne_two (x : Zsqrtd (-5)) : x.norm ≠ 2 := by
  rw [Zsqrtd.norm_def]; intro h
  exact R_77_no_norm_two (re := x.re) (im := x.im) (by linarith)

theorem R_77_norm_two_eq : Zsqrtd.norm (2 : Zsqrtd (-5)) = 4 := by
  rw [show (2 : Zsqrtd (-5)) = ((2 : ℤ) : Zsqrtd (-5)) by norm_cast, Zsqrtd.norm_intCast]
  norm_num

theorem R_77_norm_nonneg (x : Zsqrtd (-5)) : 0 ≤ x.norm := by
  rw [Zsqrtd.norm_def]; nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]

theorem R_77_isUnit_of_norm_one {x : Zsqrtd (-5)} (h : x.norm = 1) : IsUnit x := by
  rw [Zsqrtd.isUnit_iff_norm_isUnit, h]; exact isUnit_one

theorem R_77_irreducible_two : Irreducible (2 : Zsqrtd (-5)) := by
  constructor
  · intro hu
    rw [Zsqrtd.isUnit_iff_norm_isUnit, R_77_norm_two_eq] at hu
    exact absurd (Int.isUnit_iff.mp hu) (by norm_num)
  · intro a b hab
    have hn : Zsqrtd.norm a * Zsqrtd.norm b = 4 := by
      rw [← Zsqrtd.norm_mul, ← hab, R_77_norm_two_eq]
    have hna := R_77_norm_ne_two a
    have hnb := R_77_norm_ne_two b
    have hna0 := R_77_norm_nonneg a
    have hnb0 := R_77_norm_nonneg b
    have hnbne : Zsqrtd.norm b ≠ 0 := fun h0 => by rw [h0, mul_zero] at hn; omega
    have hnb1 : 1 ≤ Zsqrtd.norm b := by omega
    have hna4 : Zsqrtd.norm a ≤ 4 := by nlinarith
    interval_cases h : (Zsqrtd.norm a) <;>
      first
        | (left; exact R_77_isUnit_of_norm_one (by omega))
        | (right; exact R_77_isUnit_of_norm_one (by omega))

theorem R_77_not_two_dvd_a : ¬ (2 : Zsqrtd (-5)) ∣ (⟨1, 1⟩ : Zsqrtd (-5)) := by
  rintro ⟨c, hc⟩
  have heq : Zsqrtd.norm (⟨1, 1⟩ : Zsqrtd (-5)) = Zsqrtd.norm (2 : Zsqrtd (-5)) * Zsqrtd.norm c := by
    rw [← Zsqrtd.norm_mul, ← hc]
  rw [R_77_norm_two_eq, Zsqrtd.norm_def] at heq
  norm_num at heq
  omega

theorem R_77_not_two_dvd_b : ¬ (2 : Zsqrtd (-5)) ∣ (⟨1, -1⟩ : Zsqrtd (-5)) := by
  rintro ⟨c, hc⟩
  have heq : Zsqrtd.norm (⟨1, -1⟩ : Zsqrtd (-5)) = Zsqrtd.norm (2 : Zsqrtd (-5)) * Zsqrtd.norm c := by
    rw [← Zsqrtd.norm_mul, ← hc]
  rw [R_77_norm_two_eq, Zsqrtd.norm_def] at heq
  norm_num at heq
  omega

theorem R_77_not_prime_two : ¬ Prime (2 : Zsqrtd (-5)) := by
  intro hp
  have hdvd : (2 : Zsqrtd (-5)) ∣ ((⟨1, 1⟩ : Zsqrtd (-5)) * ⟨1, -1⟩) := ⟨3, by decide⟩
  rcases hp.2.2 _ _ hdvd with h | h
  · exact R_77_not_two_dvd_a h
  · exact R_77_not_two_dvd_b h

theorem R_77_not_ufm : ¬ UniqueFactorizationMonoid (Zsqrtd (-5)) := fun _ =>
  R_77_not_prime_two (UniqueFactorizationMonoid.irreducible_iff_prime.mp R_77_irreducible_two)

@[dart_ring_property]
theorem not_P_114_R_77 : ¬ P_114 R_77 := by
  dsimp [P_114, R_77]
  rintro ⟨hcomm, -, hufm⟩
  exact R_77_not_ufm hufm

end

section

/-- `ℤ[√−5]` is excellent: DART's reason is "finite extension of an excellent ring (the
integers)". -/
@[dart_ring_property]
theorem P_136_R_77 : P_136 R_77 :=
  P_136_of_finiteType_int (Zsqrtd (-5)) inferInstance

/-- `ℤ[√-5] = R_77` is not Bézout: a Noetherian Bézout domain is a PID, hence a UFD, contradicting
`not_P_114_R_77`. -/
@[dart_ring_property]
theorem not_P_67_left_R_77 : ¬ P_67.left R_77 := fun h => by
  have : IsDedekindDomain R_77 := P_111_R_77.2
  have : IsBezout R_77 := h
  exact not_P_114_R_77 ⟨⟨⟨mul_comm⟩⟩, inferInstance, inferInstance⟩

/-- `ℤ[√-5] = R_77` is not FGC: an FGC ring is Bézout (`isBezout_of_isFGCRing`), and a Noetherian
Bézout domain is a PID, hence a UFD, contradicting `not_P_114_R_77`. -/
@[dart_ring_property]
theorem not_P_168_R_77 : ¬ P_168 R_77 := fun (⟨_, h⟩ : P_168.left R_77) => by
  have : IsDedekindDomain R_77 := P_111_R_77.2
  have : IsBezout R_77 := isBezout_of_isFGCRing h
  exact not_P_114_R_77 ⟨⟨⟨mul_comm⟩⟩, inferInstance, inferInstance⟩

end

end DartLean
