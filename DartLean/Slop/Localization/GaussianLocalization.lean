module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace DartLean

open Complex

/-! # Localizations of `ℤ[i]` at the two primes above `5`, realized inside `ℂ`

Infrastructure shared by `RING_000153` and `RING_000154` (Puninski, *Projective modules over the
endomorphism ring of a biuniform module*, §7): the Gaussian rationals `ℚ(i)` and the valuation
rings `V₁ = ℤ[i]_{(2-i)}`, `V₂ = ℤ[i]_{(2+i)}`, `V = V₁ ∩ V₂`.

Everything is realized as a `Subring ℂ` rather than through Mathlib's abstract `Localization`,
because the constructions that use it need `V ⊆ V₁ ⊆ ℚ(i) ⊆ ℂ` **and** complex conjugation in one
ambient ring: conjugation swaps `V₁` and `V₂` (it swaps `2 - i` and `2 + i`) and therefore
preserves `V`.  Inside `ℂ` conjugation is just `starRingEnd ℂ`, with nothing to construct. -/

/-- `2 - i ∈ ℤ[i]`. -/
def piGauss : GaussianInt := ⟨2, -1⟩

/-- `2 + i ∈ ℤ[i]`, the conjugate of `2 - i`. -/
def piGaussBar : GaussianInt := ⟨2, 1⟩

@[simp] theorem star_piGauss : star piGauss = piGaussBar := by decide
@[simp] theorem star_piGaussBar : star piGaussBar = piGauss := by decide

theorem norm_piGauss : piGauss.norm = 5 := by decide
theorem norm_piGaussBar : piGaussBar.norm = 5 := by decide

/-- In `ℤ[i]`, `star` reflects divisibility. -/
theorem star_dvd_star_iff {a b : GaussianInt} : star a ∣ star b ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨star c, ?_⟩
    have := congrArg (star : GaussianInt → GaussianInt) hc
    simpa [star_mul, mul_comm] using this
  · rintro ⟨c, hc⟩
    exact ⟨star c, by rw [hc]; simp [star_mul, mul_comm]⟩

/-- An element of `ℤ[i]` whose norm is a rational prime is irreducible. -/
theorem irreducible_of_norm_prime {z : GaussianInt} (h : Prime z.norm) : Irreducible z := by
  have hd : (-1 : ℤ) ≤ 0 := by norm_num
  refine ⟨fun hu => h.not_isUnit ?_, ?_⟩
  · rw [← Zsqrtd.norm_eq_one_iff' hd] at hu
    rw [hu]
    exact isUnit_one
  · intro a b hab
    have hn : z.norm = a.norm * b.norm := by rw [hab, Zsqrtd.norm_mul]
    have key : ∀ w : GaussianInt, IsUnit w.norm → IsUnit w := by
      intro w hw
      rw [← Zsqrtd.norm_eq_one_iff' hd]
      rcases Int.isUnit_iff.mp hw with h1 | h1
      · exact h1
      · have := Zsqrtd.norm_nonneg hd w
        omega
    rcases h.irreducible.isUnit_or_isUnit hn with hA | hB
    · exact Or.inl (key a hA)
    · exact Or.inr (key b hB)

theorem prime_five_int : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem prime_piGauss : Prime piGauss :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_piGauss]; exact prime_five_int))

theorem prime_piGaussBar : Prime piGaussBar :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_piGaussBar]; exact prime_five_int))

/-- The localization of `ℤ[i]` at a prime `p`, as a subring of `ℂ`:
`ℤ[i]_(p) = {a/b : a, b ∈ ℤ[i], p ∤ b}`. -/
def gaussLoc (p : GaussianInt) (hp : Prime p) : Subring ℂ where
  carrier := {z : ℂ | ∃ a b : GaussianInt, ¬ p ∣ b ∧ z * (b : ℂ) = (a : ℂ)}
  zero_mem' := ⟨0, 1, fun h => hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩
  one_mem' := ⟨1, 1, fun h => hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, fun h => (hp.2.2 _ _ h).elim hb hd, ?_⟩
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      GaussianInt.toComplex_mul]
    linear_combination (d : ℂ) * hx + (b : ℂ) * hy
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, fun h => (hp.2.2 _ _ h).elim hb hd, ?_⟩
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    linear_combination ((y : ℂ) * (d : ℂ)) * hx + (a : ℂ) * hy
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [GaussianInt.toComplex_neg]
    linear_combination -hx

theorem mem_gaussLoc {p : GaussianInt} {hp : Prime p} {z : ℂ} :
    z ∈ gaussLoc p hp ↔ ∃ a b : GaussianInt, ¬ p ∣ b ∧ z * (b : ℂ) = (a : ℂ) := Iff.rfl

/-- `ℤ[i] ⊆ ℤ[i]_(p)`. -/
theorem gaussInt_mem_gaussLoc {p : GaussianInt} (hp : Prime p) (a : GaussianInt) :
    (a : ℂ) ∈ gaussLoc p hp :=
  ⟨a, 1, fun h => hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩

/-- Conjugation carries `ℤ[i]_(p)` into `ℤ[i]_(star p)`. -/
theorem conj_mem_gaussLoc {p : GaussianInt} (hp : Prime p) (hps : Prime (star p)) {z : ℂ}
    (hz : z ∈ gaussLoc p hp) : (starRingEnd ℂ) z ∈ gaussLoc (star p) hps := by
  obtain ⟨a, b, hb, hx⟩ := hz
  refine ⟨star a, star b, fun h => hb (star_dvd_star_iff.mp h), ?_⟩
  rw [GaussianInt.toComplex_star, GaussianInt.toComplex_star, ← map_mul, hx]

/-- A witness for **non**-membership in `ℤ[i]_(p)`: if `z·b = a` with `p ∣ b` and `p ∤ a`, then
`z ∉ ℤ[i]_(p)`. -/
theorem notMem_gaussLoc {p : GaussianInt} (hp : Prime p) {a b : GaussianInt} (hpb : p ∣ b)
    (hpa : ¬ p ∣ a) {z : ℂ} (hz : z * (b : ℂ) = (a : ℂ)) : z ∉ gaussLoc p hp := by
  rintro ⟨c, d, hd, hcd⟩
  have key : (a * d : GaussianInt) = (c * b : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul, ← hz, ← hcd]
    ring
  have hdvd : p ∣ a * d := key ▸ hpb.mul_left c
  rcases hp.2.2 _ _ hdvd with h | h
  · exact hpa h
  · exact hd h

/-- `2 - i` does not divide `-2i` in `ℤ[i]` (norms `5` and `4`). -/
theorem not_piGauss_dvd_neg_two_i : ¬ piGauss ∣ (⟨0, -2⟩ : GaussianInt) := by
  rintro ⟨k, hk⟩
  have h := congrArg Zsqrtd.norm hk
  rw [Zsqrtd.norm_mul, norm_piGauss] at h
  norm_num [Zsqrtd.norm] at h
  omega

/-- The Gaussian rationals `ℚ(i)`, as a subring of `ℂ`. -/
def GaussRat : Subring ℂ where
  carrier := {z : ℂ | ∃ a b : GaussianInt, b ≠ 0 ∧ z * (b : ℂ) = (a : ℂ)}
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, mul_ne_zero hb hd, ?_⟩
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      GaussianInt.toComplex_mul]
    linear_combination (d : ℂ) * hx + (b : ℂ) * hy
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, mul_ne_zero hb hd, ?_⟩
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul]
    linear_combination ((y : ℂ) * (d : ℂ)) * hx + (a : ℂ) * hy
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [GaussianInt.toComplex_neg]
    linear_combination -hx

theorem gaussLoc_le_GaussRat {p : GaussianInt} (hp : Prime p) : gaussLoc p hp ≤ GaussRat := by
  rintro z ⟨a, b, hb, hx⟩
  exact ⟨a, b, fun h => hb (h ▸ dvd_zero p), hx⟩

theorem conj_mem_GaussRat {z : ℂ} (hz : z ∈ GaussRat) : (starRingEnd ℂ) z ∈ GaussRat := by
  obtain ⟨a, b, hb, hx⟩ := hz
  refine ⟨star a, star b, ?_, ?_⟩
  · intro h
    exact hb (by simpa using congrArg (star : GaussianInt → GaussianInt) h)
  · rw [GaussianInt.toComplex_star, GaussianInt.toComplex_star, ← map_mul, hx]

/-- `V₁ = ℤ[i]_{(2-i)}`. -/
def V₁ : Subring ℂ := gaussLoc piGauss prime_piGauss

/-- `V₂ = ℤ[i]_{(2+i)}`. -/
def V₂ : Subring ℂ := gaussLoc piGaussBar prime_piGaussBar

/-- `V = V₁ ∩ V₂`, Puninski's semilocal Bezout domain with two maximal ideals. -/
def Vcap : Subring ℂ := V₁ ⊓ V₂

theorem conj_mem_V₁ {z : ℂ} (hz : z ∈ V₂) : (starRingEnd ℂ) z ∈ V₁ := by
  have := conj_mem_gaussLoc prime_piGaussBar (by rw [star_piGaussBar]; exact prime_piGauss) hz
  simpa [V₁, star_piGaussBar] using this

theorem conj_mem_V₂ {z : ℂ} (hz : z ∈ V₁) : (starRingEnd ℂ) z ∈ V₂ := by
  have := conj_mem_gaussLoc prime_piGauss (by rw [star_piGauss]; exact prime_piGaussBar) hz
  simpa [V₂, star_piGauss] using this

theorem conj_mem_Vcap {z : ℂ} (hz : z ∈ Vcap) : (starRingEnd ℂ) z ∈ Vcap :=
  ⟨conj_mem_V₁ hz.2, conj_mem_V₂ hz.1⟩

theorem Vcap_le_V₁ : Vcap ≤ V₁ := fun _ h => h.1

theorem Vcap_le_V₂ : Vcap ≤ V₂ := fun _ h => h.2

theorem V₁_le_GaussRat : V₁ ≤ GaussRat := gaussLoc_le_GaussRat _

theorem Vcap_le_GaussRat : Vcap ≤ GaussRat := fun _ h => V₁_le_GaussRat h.1

/-! ### `ℚ(i)` is a field and `ℤ[i]_(p)` is a valuation ring of it

The only genuinely arithmetic input is that `ℤ[i]` is a UFD with `p` prime, packaged here as a
descent on the norm: if `p` divides both numerator and denominator, cancel it and recurse.  This
is what makes `RING_000153` uniserial (`Rings/R_153/P_154.lean`). -/

/-- The inverse of a nonzero element of `ℚ(i)` is again in `ℚ(i)`. -/
theorem inv_mem_GaussRat {z : ℂ} (hz : z ∈ GaussRat) (hz0 : z ≠ 0) : z⁻¹ ∈ GaussRat := by
  obtain ⟨a, b, hb, hzb⟩ := hz
  have hbC : (b : ℂ) ≠ 0 := fun h => hb (GaussianInt.toComplex_eq_zero.mp h)
  have haC : (a : ℂ) ≠ 0 := by rw [← hzb]; exact mul_ne_zero hz0 hbC
  refine ⟨b, a, fun h => haC (by rw [h]; simp), ?_⟩
  rw [← hzb, inv_mul_cancel_left₀ hz0]

/-- Descent on the norm of the denominator: if `p` divides both `a` and `b` in `ℤ[i]`, cancel it. -/
private theorem gaussLoc_total_aux {p : GaussianInt} (hp : Prime p) :
    ∀ (n : ℕ) (b a : GaussianInt), b ≠ 0 → b.norm.natAbs ≤ n → ∀ {z : ℂ}, z ≠ 0 →
      z * (b : ℂ) = (a : ℂ) → z ∈ gaussLoc p hp ∨ z⁻¹ ∈ gaussLoc p hp := by
  intro n
  induction n with
  | zero =>
    intro b a hb hbn _ _ _
    exact absurd (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hbn))) hb
  | succ n ih =>
    intro b a hb hbn z hz0 hzb
    by_cases hpb : p ∣ b
    · by_cases hpa : p ∣ a
      · obtain ⟨b₁, rfl⟩ := hpb
        obtain ⟨a₁, rfl⟩ := hpa
        have hp0 : (p : ℂ) ≠ 0 := fun h => hp.ne_zero (GaussianInt.toComplex_eq_zero.mp h)
        have hb₁ : b₁ ≠ 0 := fun h => hb (by rw [h, mul_zero])
        have hzb' : z * (b₁ : ℂ) = (a₁ : ℂ) := by
          refine mul_left_cancel₀ hp0 ?_
          rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_mul] at hzb
          linear_combination hzb
        refine ih b₁ a₁ hb₁ ?_ hz0 hzb'
        have hpn : 2 ≤ p.norm.natAbs := by
          have h0 : p.norm ≠ 0 := fun h => hp.ne_zero (GaussianInt.norm_eq_zero.mp h)
          have h1 : p.norm ≠ 1 := fun h =>
            hp.not_isUnit ((Zsqrtd.norm_eq_one_iff' (by norm_num) p).mp h)
          have hnn : 0 ≤ p.norm := Zsqrtd.norm_nonneg (by norm_num) p
          omega
        have hb1n : 1 ≤ b₁.norm.natAbs := by
          have h0 : b₁.norm ≠ 0 := fun h => hb₁ (GaussianInt.norm_eq_zero.mp h)
          omega
        have h2 : 2 * b₁.norm.natAbs ≤ (p * b₁).norm.natAbs := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul]
          exact Nat.mul_le_mul_right _ hpn
        omega
      · exact Or.inr ⟨b, a, hpa, by rw [← hzb, inv_mul_cancel_left₀ hz0]⟩
    · exact Or.inl ⟨a, b, hpb, hzb⟩

/-- **`ℤ[i]_(p)` is a valuation ring of `ℚ(i)`**: for every nonzero `z ∈ ℚ(i)`, either `z` or
`z⁻¹` lies in `ℤ[i]_(p)`. -/
theorem gaussLoc_total {p : GaussianInt} (hp : Prime p) {z : ℂ} (hz : z ∈ GaussRat) (hz0 : z ≠ 0) :
    z ∈ gaussLoc p hp ∨ z⁻¹ ∈ gaussLoc p hp := by
  obtain ⟨a, b, hb, hzb⟩ := hz
  exact gaussLoc_total_aux hp b.norm.natAbs b a hb le_rfl hz0 hzb

/-- `V₁` is a valuation ring of `ℚ(i)`. -/
theorem V₁_total {z : ℂ} (hz : z ∈ GaussRat) (hz0 : z ≠ 0) : z ∈ V₁ ∨ z⁻¹ ∈ V₁ :=
  gaussLoc_total prime_piGauss hz hz0

/-! ### Iterated conjugation -/

theorem conj_iterate_mem_GaussRat {z : ℂ} (hz : z ∈ GaussRat) (m : ℕ) :
    (starRingEnd ℂ)^[m] z ∈ GaussRat := by
  induction m with
  | zero => simpa using hz
  | succ m ih => rw [Function.iterate_succ_apply']; exact conj_mem_GaussRat ih

@[simp] theorem conj_iterate_eq_zero {z : ℂ} {m : ℕ} :
    (starRingEnd ℂ)^[m] z = 0 ↔ z = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', map_eq_zero, ih]

@[simp] theorem conj_iterate_zero (m : ℕ) : (starRingEnd ℂ)^[m] 0 = 0 :=
  conj_iterate_eq_zero.mpr rfl

theorem conj_iterate_inv (z : ℂ) (m : ℕ) :
    (starRingEnd ℂ)^[m] z⁻¹ = ((starRingEnd ℂ)^[m] z)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply' _ m z⁻¹, Function.iterate_succ_apply' _ m z, ih, map_inv₀]

/-! ### The inverse map on `ℚ(i)` -/

open scoped Classical in
/-- Inversion on `ℚ(i)`, with the usual junk value `0` at `0`.  (`GaussRat` is only a `Subring ℂ`
here, so this is supplied by hand rather than through a `Field` instance, which would risk a
diamond with the `CommRing` instance `RING_000153` is already built on.) -/
noncomputable def gaussRatInv (z : GaussRat) : GaussRat :=
  if h : (z : ℂ) = 0 then 0 else ⟨(z : ℂ)⁻¹, inv_mem_GaussRat z.property h⟩

theorem coe_gaussRatInv {z : GaussRat} (hz : (z : ℂ) ≠ 0) :
    ((gaussRatInv z : GaussRat) : ℂ) = (z : ℂ)⁻¹ := by
  rw [gaussRatInv, dite_eq_right hz]

theorem gaussRatInv_mul {z : GaussRat} (hz : (z : ℂ) ≠ 0) : gaussRatInv z * z = 1 :=
  Subtype.ext (by push_cast [coe_gaussRatInv hz]; rw [inv_mul_cancel₀ hz])

theorem mul_gaussRatInv {z : GaussRat} (hz : (z : ℂ) ≠ 0) : z * gaussRatInv z = 1 :=
  Subtype.ext (by push_cast [coe_gaussRatInv hz]; rw [mul_inv_cancel₀ hz])

end DartLean
