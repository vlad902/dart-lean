module

public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_67.Def
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # Left Bézout rings: one-sided semicentral idempotents are central

No published source is known.
Let `e` be an idempotent of a left Bézout ring `R`.  If the corner `eRe` is Dedekind finite and
`(1 - e) R e = 0` (so `e` is *left semicentral*), then `e R (1 - e) = 0` as well, i.e. `e` is
central.

**Proof.**  Put `m = e x (1 - e)` and use left Bézoutness on `Re + Rm = Rd`.  From
`d = s e + t m` and `(1 - e) R e = 0` we get `(1 - e) d = 0`, hence `e d = d`; the same
computation gives `(1 - e) d e = 0`, so `β = d e ∈ eRe`.  Since `e = p d` and `m = q d`, both
`μ = e p e` and `λ = e q e` lie in `eRe`, with `μ β = e` and `λ d = m`.  Dedekind finiteness of
`eRe` turns `μ β = e` into `β μ = e`, and then
`λ = λ e = λ (β μ) = (λ β) μ = ((λ d) e) μ = (m e) μ = 0`, so `m = λ d = 0`.

The complementary form (`e R (1 - e) = 0 ⟹ (1 - e) R e = 0`) is the same statement at `1 - e`.
Applied to both `e` and `1 - e` this says that in a Dedekind-finite left Bézout ring every
one-sided semicentral idempotent is central. -/

namespace BezoutSemicentral

universe u

variable {R : Type u} [Ring R]

/-- A left semicentral idempotent of a left Bézout ring whose corner is
Dedekind finite is right semicentral. -/
theorem eq_zero_of_left_semicentral [IsBezout R] {e : R} (he : IsIdempotentElem e)
    (hdf : IsDedekindFiniteMonoid he.Corner)
    (hcross : ∀ x : R, (1 - e) * x * e = 0) (x : R) :
    e * x * (1 - e) = 0 := by
  classical
  set m : R := e * x * (1 - e) with hm
  have hee : e * e = e := he.eq
  have hem : e * m = m := by rw [hm, ← mul_assoc, ← mul_assoc, hee]
  have hme : m * e = 0 := by
    rw [hm, mul_assoc, sub_mul, one_mul, hee, sub_self, mul_zero]
  -- left Bézout: `Re + Rm = Rd`
  let J : Ideal R := Ideal.span ({e, m} : Set R)
  obtain ⟨d, hd⟩ := (IsBezout.span_pair_isPrincipal e m).principal
  have heJ : e ∈ J := Submodule.subset_span (by simp)
  have hmJ : m ∈ J := Submodule.subset_span (by simp)
  have hJd : J = Submodule.span R {d} := by simpa [J] using hd
  have hdJ : d ∈ J := hJd ▸ Submodule.mem_span_singleton_self d
  rw [hJd, Submodule.mem_span_singleton] at heJ hmJ
  obtain ⟨p, hp⟩ := heJ
  obtain ⟨q, hq⟩ := hmJ
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hdJ
  simp only [smul_eq_mul] at hp hq hst
  -- `d` lies in the left ideal `eR`
  have h1d : (1 - e) * d = 0 := by
    rw [← hst, mul_add]
    have h1 : (1 - e) * (s * e) = 0 := by rw [← mul_assoc]; exact hcross s
    have h2 : (1 - e) * (t * m) = 0 := by
      rw [hm]
      calc (1 - e) * (t * (e * x * (1 - e)))
          = ((1 - e) * t * e) * x * (1 - e) := by noncomm_ring
        _ = 0 := by rw [hcross t, zero_mul, zero_mul]
    rw [h1, h2, add_zero]
  have hed : e * d = d := by
    have h : (e + (1 - e)) * d = d := by
      rw [show e + (1 - e) = 1 by abel, one_mul]
    rwa [add_mul, h1d, add_zero] at h
  -- `β = d e` and `μ = e p e` lie in the corner `eRe`
  set β : R := d * e with hβ
  set μ : R := e * p * e with hμ
  have hβ1 : e * β = β := by rw [hβ, ← mul_assoc, hed]
  have hβ2 : β * e = β := by rw [hβ, mul_assoc, hee]
  have hμ1 : e * μ = μ := by rw [hμ, ← mul_assoc, ← mul_assoc, hee]
  have hμ2 : μ * e = μ := by rw [hμ, mul_assoc, hee]
  have hβmem : β ∈ Subsemigroup.corner e := (Subsemigroup.mem_corner_iff he).mpr ⟨hβ1, hβ2⟩
  have hμmem : μ ∈ Subsemigroup.corner e := (Subsemigroup.mem_corner_iff he).mpr ⟨hμ1, hμ2⟩
  have hμβ : μ * β = e := by
    calc μ * β = e * p * (e * d) * e := by rw [hμ, hβ]; noncomm_ring
      _ = e * p * d * e := by rw [hed]
      _ = e * (p * d) * e := by noncomm_ring
      _ = e * (e * e) := by rw [hp, ← mul_assoc]
      _ = e := by rw [hee, hee]
  -- `λ = e q e` and `m = λ d`
  have hlamd : (e * q * e) * d = m := by
    calc (e * q * e) * d = e * q * (e * d) := by noncomm_ring
      _ = e * q * d := by rw [hed]
      _ = e * (q * d) := by noncomm_ring
      _ = e * m := by rw [hq]
      _ = m := hem
  have hlamb : (e * q * e) * β = 0 := by
    calc (e * q * e) * β = ((e * q * e) * d) * e := by rw [hβ]; noncomm_ring
      _ = m * e := by rw [hlamd]
      _ = 0 := hme
  have hlame : (e * q * e) * e = e * q * e := by rw [mul_assoc, hee]
  -- Dedekind finiteness of the corner
  have hβμ : β * μ = e := by
    let A : he.Corner := ⟨μ, hμmem⟩
    let B : he.Corner := ⟨β, hβmem⟩
    have hAB : A * B = 1 := by
      apply Subtype.ext
      change μ * β = e
      exact hμβ
    exact congrArg Subtype.val (hdf.mul_eq_one_symm hAB)
  have hlam0 : e * q * e = 0 := by
    calc e * q * e = (e * q * e) * e := hlame.symm
      _ = (e * q * e) * (β * μ) := by rw [hβμ]
      _ = ((e * q * e) * β) * μ := by noncomm_ring
      _ = 0 := by rw [hlamb, zero_mul]
  have hm0 : m = 0 := by
    calc m = (e * q * e) * d := hlamd.symm
      _ = 0 := by rw [hlam0, zero_mul]
  simpa [hm] using hm0

/-- Complementary form: a right semicentral idempotent of a left Bézout ring
whose complementary corner is Dedekind finite is left semicentral. -/
theorem eq_zero_of_right_semicentral [IsBezout R] {e : R} (he : IsIdempotentElem e)
    (hdf : IsDedekindFiniteMonoid (he.one_sub).Corner)
    (hcross : ∀ x : R, e * x * (1 - e) = 0) (x : R) :
    (1 - e) * x * e = 0 := by
  have hcross' : ∀ y : R, (1 - (1 - e)) * y * (1 - e) = 0 := by
    intro y
    rw [sub_sub_cancel]
    exact hcross y
  have h := eq_zero_of_left_semicentral he.one_sub hdf hcross' x
  simpa only [sub_sub_cancel] using h

end BezoutSemicentral

end DartLean
