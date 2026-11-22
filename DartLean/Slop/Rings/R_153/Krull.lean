module

public import DartLean.Slop.Rings.R_153.P_154
public import DartLean.Slop.Rings.R_153.Properties
public import DartLean.Slop.Rings.R_153.Subsets
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

/-! # The prime ideals of `RING_000153`

`R = {f ∈ ℚ(i)[[x; σ]] : f₀ ∈ V₁}` has exactly three prime two-sided ideals,
`0 ⊊ P₁ = {f₀ = 0} ⊊ P₂ = {f₀ ∈ (2 - i)V₁}`, so its classical Krull dimension is `2`.

* A prime `P` containing some `f` with `f₀ = u ≠ 0` is `P₂`: every `h` with `u ∣ h₀` lies in
  `f R ⊆ P` (right division), `u ∣ (2-i)^N` for some `N` (`V₁` is a DVR), and if every `h` with
  `(2-i)^{2j} ∣ h₀` is in `P` then so is every `h` with `(2-i)^j ∣ h₀`, since `h r h` is of the
  first kind for all `r` (primeness).
* A nonzero prime `P ⊆ P₁` is `P₁`: if `f ∈ P` has order `n`, every series of order `> n` lies in
  `R f ⊆ P` (left division), and the same halving argument with orders brings this down to order
  `≥ 1`, i.e. `P₁ ⊆ P`.
-/

namespace DartLean

namespace R_153.Krull

open SkewPowerSeries R_153

/-- `R` as a type. -/
abbrev Rs : Type := ↥R_153Sub

/-- Coefficients below `k` vanish. -/
def Low (k : ℕ) (f : R_153Series) : Prop := ∀ q < k, f.coeff q = 0

theorem low_mul {f g : R_153Series} {a b : ℕ} (hf : Low a f) (hg : Low b g) :
    Low (a + b) (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun pq hpq => ?_
  rw [Finset.mem_antidiagonal] at hpq
  rcases lt_or_ge pq.1 a with h | h
  · rw [hf _ h, _root_.iterate_map_zero, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem low_zero (f : R_153Series) : Low 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

theorem low_mono {f : R_153Series} {a b : ℕ} (h : Low a f) (hba : b ≤ a) : Low b f :=
  fun q hq => h q (by omega)

/-- The constant coefficient, a ring homomorphism `R → ℚ(i)`. -/
def c0 : Rs →+* GaussRat where
  toFun f := (f : R_153Series).coeff 0
  map_one' := by simp
  map_mul' f g := by simp [coeff_zero_mul]
  map_zero' := rfl
  map_add' f g := rfl

theorem c0_apply (f : Rs) : c0 f = (f : R_153Series).coeff 0 := rfl

theorem c0_mem (f : Rs) : ((c0 f : GaussRat) : ℂ) ∈ V₁ := f.property

local notation "π" => ((piGauss : GaussianInt) : ℂ)

/-- `V₁` is a DVR: every nonzero `u ∈ V₁` divides a power of `π = 2 - i`. -/
theorem exists_pow_mul_inv_mem {u : ℂ} (hu : u ∈ V₁) (hu0 : u ≠ 0) :
    ∃ N : ℕ, π ^ N * u⁻¹ ∈ V₁ := by
  obtain ⟨a, b, hb, hab⟩ := hu
  have hb0 : (b : ℂ) ≠ 0 := by
    intro h
    have : b = 0 := GaussianInt.toComplex_injective (by simpa using h)
    exact hb (this ▸ dvd_zero _)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [GaussianInt.toComplex_zero, mul_eq_zero] at hab
    exact hab.elim hu0 hb0
  obtain ⟨n, a', ha', rfl⟩ := WfDvdMonoid.max_power_factor ha0 prime_piGauss.irreducible
  refine ⟨n, b, a', ha', ?_⟩
  rw [map_mul, map_pow] at hab
  have ha'0 : (a' : ℂ) ≠ 0 := by
    intro h
    have : a' = 0 := GaussianInt.toComplex_injective (by simpa using h)
    exact ha' (this ▸ dvd_zero _)
  calc π ^ n * u⁻¹ * (a' : ℂ) = u⁻¹ * (π ^ n * a') := by ring
    _ = u⁻¹ * (u * b) := by rw [hab]
    _ = b := by field_simp

/-! ### The ideals -/

/-- `P₁ = {f : f₀ = 0}`. -/
def P1 : TwoSidedIdeal Rs := TwoSidedIdeal.ker c0

theorem mem_P1 {f : Rs} : f ∈ P1 ↔ c0 f = 0 := TwoSidedIdeal.mem_ker c0

theorem P1_isPrime : IsPrimeIdeal P1 := isPrimeIdeal_ker c0

/-- `f₀ ∈ (2 - i) V₁`, i.e. `f` is a non-unit. -/
def NU (f : Rs) : Prop := ∃ v ∈ V₁, ((c0 f : GaussRat) : ℂ) = π * v

theorem nu_iff (f : Rs) : NU f ↔ ¬ IsUnit f := (R_153_not_isUnit_iff f).symm

/-- `P₂ = {f : f₀ ∈ (2 - i)V₁}`, the ideal of non-units. -/
def P2 : TwoSidedIdeal Rs :=
  TwoSidedIdeal.mk' {f | NU f} ⟨0, V₁.zero_mem, by simp⟩
    (fun {x y} ⟨v, hv, hx⟩ ⟨w, hw, hy⟩ => ⟨v + w, V₁.add_mem hv hw, by
      rw [map_add, Subring.coe_add, hx, hy, mul_add]⟩)
    (fun {x} ⟨v, hv, hx⟩ => ⟨-v, V₁.neg_mem hv, by rw [map_neg, Subring.coe_neg, hx, mul_neg]⟩)
    (fun {x y} ⟨v, hv, hy⟩ => ⟨(c0 x : ℂ) * v, V₁.mul_mem (c0_mem x) hv, by
      rw [map_mul, Subring.coe_mul, hy]; ring⟩)
    (fun {x y} ⟨v, hv, hx⟩ => ⟨v * (c0 y : ℂ), V₁.mul_mem hv (c0_mem y), by
      rw [map_mul, Subring.coe_mul, hx]; ring⟩)

theorem mem_P2 {f : Rs} : f ∈ P2 ↔ NU f := TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem P2_isPrime : IsPrimeIdeal P2 := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have : (1 : Rs) ∈ P2 := h ▸ TwoSidedIdeal.mem_top (x := (1 : Rs))
    exact (nu_iff 1).mp (mem_P2.mp this) isUnit_one
  · have h1 := hab 1
    rw [mul_one, mem_P2, nu_iff] at h1
    by_contra hcon
    push Not at hcon
    rw [mem_P2, nu_iff, not_not, mem_P2, nu_iff, not_not] at hcon
    exact h1 (hcon.1.mul hcon.2)

theorem bot_isPrime : IsPrimeIdeal (⊥ : TwoSidedIdeal Rs) := by
  refine ⟨fun h => ?_, fun a b hab => ?_⟩
  · have : (1 : Rs) ∈ (⊥ : TwoSidedIdeal Rs) := h ▸ TwoSidedIdeal.mem_top (x := (1 : Rs))
    exact one_ne_zero ((TwoSidedIdeal.mem_bot _).mp this)
  · have h1 := (TwoSidedIdeal.mem_bot _).mp (hab 1)
    rw [mul_one] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl ((TwoSidedIdeal.mem_bot _).mpr h)
    · exact Or.inr ((TwoSidedIdeal.mem_bot _).mpr h)

/-! ### Classification -/

/-- The halving induction: a property `Q j` that holds for large `j` and descends from `2j` to `j`
holds at `1`. -/
theorem halving {Q : ℕ → Prop} (N : ℕ) (hbase : ∀ j, N ≤ j → Q j) (hhalf : ∀ j, Q (2 * j) → Q j) :
    Q 1 := by
  have key : ∀ n j, N ≤ 2 ^ n * j → Q j := by
    intro n
    induction n with
    | zero => intro j hj; exact hbase j (by simpa using hj)
    | succ n ih =>
      intro j hj
      exact hhalf j (ih (2 * j) (by rw [pow_succ] at hj; linarith))
  exact key N 1 (by simpa using (Nat.lt_two_pow_self).le)

theorem eq_P2 {P : TwoSidedIdeal Rs} (hP : IsPrimeIdeal P) {f : Rs} (hf : f ∈ P)
    (hf0 : c0 f ≠ 0) : P = P2 := by
  have hu0 : ((c0 f : GaussRat) : ℂ) ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨N, hN⟩ := exists_pow_mul_inv_mem (c0_mem f) hu0
  let Q : ℕ → Prop := fun j => ∀ h : Rs, (∃ v ∈ V₁, ((c0 h : GaussRat) : ℂ) = π ^ j * v) → h ∈ P
  have hQ1 : Q 1 := by
    refine halving N (fun j hj h ⟨v, hv, hh⟩ => ?_) (fun j hQ h ⟨v, hv, hh⟩ => ?_)
    · obtain ⟨c, hc⟩ := exists_mul_right (a := h) (b := f) (m := 0) hf0
        (fun q hq => absurd hq (Nat.not_lt_zero _)) (fun q hq => absurd hq (Nat.not_lt_zero _))
        (by
          change ((c0 f : GaussRat) : ℂ)⁻¹ * ((c0 h : GaussRat) : ℂ) ∈ V₁
          rw [hh, show π ^ j = π ^ N * π ^ (j - N) by rw [← pow_add]; congr 1; omega]
          have hpi : π ∈ V₁ := piQ_mem_V₁
          have := V₁.mul_mem (V₁.mul_mem hN (V₁.pow_mem hpi (j - N))) hv
          convert this using 1
          ring)
      rw [← hc]
      exact P.mul_mem_right _ _ hf
    · refine (hP.2 h h fun r => hQ _ ⟨v * (c0 r : ℂ) * v,
        V₁.mul_mem (V₁.mul_mem hv (c0_mem r)) hv, ?_⟩).elim id id
      rw [map_mul, map_mul, Subring.coe_mul, Subring.coe_mul, hh]
      ring
  apply le_antisymm
  · intro g hg
    rw [mem_P2, nu_iff]
    intro hu
    apply hP.1
    obtain ⟨g', hg'⟩ := hu.exists_left_inv
    exact TwoSidedIdeal.eq_top _ (hg' ▸ P.mul_mem_left _ _ hg)
  · intro g hg
    obtain ⟨v, hv, hg⟩ := mem_P2.mp hg
    exact hQ1 g ⟨v, hv, by rw [hg, pow_one]⟩

theorem eq_P1 {P : TwoSidedIdeal Rs} (hP : IsPrimeIdeal P) (hle : P ≤ P1) (hne : P ≠ ⊥) :
    P = P1 := by
  obtain ⟨f, hfP, hf0⟩ : ∃ f ∈ P, f ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  have hF : (f : R_153Series) ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨n, hn, hnlt⟩ := exists_ord hF
  let Q : ℕ → Prop := fun j => ∀ h : Rs, Low j (h : R_153Series) → h ∈ P
  have hQ1 : Q 1 := by
    refine halving (n + 1) (fun j hj h hh => ?_) (fun j hQ h hh => ?_)
    · obtain ⟨c, hc⟩ := exists_mul_left (a := h) (b := f) (m := n) hn hnlt
        (fun q hq => hh q (by omega))
        (by rw [hh n (by omega)]; simp [iterate_map_zero])
      rw [← hc]
      exact P.mul_mem_left _ _ hfP
    · refine (hP.2 h h fun r => hQ _ ?_).elim id id
      have := low_mul (low_mul hh (low_zero (r : R_153Series))) hh
      rw [add_zero, ← two_mul] at this
      simpa only [Subring.coe_mul] using this
  apply le_antisymm hle
  intro g hg
  exact hQ1 g fun q hq => by
    obtain rfl : q = 0 := by omega
    exact mem_P1.mp hg

theorem P1_le_P2 : P1 ≤ P2 := fun f hf =>
  mem_P2.mpr ⟨0, V₁.zero_mem, by rw [mem_P1.mp hf, mul_zero]; rfl⟩

/-- `C π ∈ R`. -/
def piR : Rs := ⟨C piQ, by simpa using piQ_mem_V₁⟩

theorem c0_piR : c0 piR = piQ := by simp [c0_apply, piR]

theorem bot_lt_P1 : (⊥ : TwoSidedIdeal Rs) < P1 := by
  refine lt_of_le_of_ne bot_le fun h => R_153X_ne_zero ?_
  have : R_153X ∈ P1 := mem_P1.mpr (by simp [c0_apply])
  rw [← h] at this
  exact (TwoSidedIdeal.mem_bot _).mp this

theorem P1_lt_P2 : P1 < P2 := by
  refine lt_of_le_of_ne P1_le_P2 fun h => piQ_ne_zero ?_
  have : piR ∈ P2 := mem_P2.mpr ⟨1, V₁.one_mem, by rw [c0_piR, mul_one]; rfl⟩
  rw [← h, mem_P1, c0_piR] at this
  rw [this]; rfl

end R_153.Krull

end DartLean
