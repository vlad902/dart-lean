module

public import DartLean.Slop.RingProperties.P_122.Def
public import DartLean.Slop.Rings.R_123.Def

@[expose] public section

open PowerSeries

namespace DartLean

namespace R_123

/-! # `RING_000123 = ℚ̄ + X ℂ⟦X⟧` is a Mori domain

DART's `CITE_000400` is G. W. Chang, *Some characterizations of Krull domains*, Korean J. Math.
(1999), Example 7: this `D + M` ring is a Mori domain that is not a Krull domain.  Here is the
argument, in the `IsDivisorialIdeal` spelling of `P_122` (no `FractionalIdeal`, no `v`-closure
operator, and — as it turns out — no `ℚ̄`-vector-space language either).

Write `V = ℂ⟦X⟧`, `M = XV`, `R = ℚ̄ + M`, and for a nonzero ideal `I` let `n = ordI I` be the
least order of a nonzero element of `I`.

* `bigIdeal_succ_le`: `X^{n+1} V ⊆ I`.  Indeed pick `a ∈ I` with `ord a = n`, so `a = Xⁿ u` with
  `u` a unit of `V`; then `X^{n+1} g = a · (X u⁻¹ g)` and `X u⁻¹ g ∈ M ⊆ R`.
* `le_bigIdeal_ordI`: `I ⊆ XⁿV`, by definition of `n`.

So `I` is squeezed between `X^{n+1}V` and `XⁿV`, i.e. it is determined by the `ℚ̄`-subspace
`W = {coeff n f | f ∈ I}` of `ℂ ≅ XⁿV / X^{n+1}V`.  The classification of *divisorial* ideals is
then:

* `bigIdeal_le_of_two_independent`: if `W` contains two `ℚ̄`-independent elements `w₁ ≠ 0` and
  `w₂` (i.e. `w₂/w₁ ∉ ℚ̄`), then `(R : I) ⊆ X^{1-n}V`, so `I^v = XⁿV`; hence a divisorial such `I`
  *is* `XⁿV`.  The computation: an element `y = a/b` of `(R : I)` satisfies `ord y ≥ -n` already
  because `X^{n+1}V ⊆ I`; if `ord y = -n` exactly, then `y·f₁` and `y·f₂` both lie in `R`, so
  their constant terms `a₀w₁/b₀` and `a₀w₂/b₀` are both in `ℚ̄`, whence `w₂/w₁ ∈ ℚ̄` — a
  contradiction.

Consequently the nonzero divisorial ideals are exactly the principal ones `c Xⁿ R` (`dim W = 1`)
and the ideals `XⁿV` (`W = ℂ`).  The ACC follows from the strictly antitone measure
`measure I = 2 · ordI I + (if I = XⁿV then 0 else 1)`: passing to a strictly larger ideal either
drops `n`, or keeps `n` and then forces the larger ideal to be `XⁿV` and the smaller one not to be
(`measure_lt`).  Note that the "two independent elements" input is produced for free from a strict
inclusion `I ⊊ J` of ideals of the same order `n`: an `f₂ ∈ J \ I` cannot have
`coeff n f₂ = q · coeff n f₁` with `q ∈ ℚ̄`, since otherwise `f₂ - q f₁ ∈ X^{n+1}V ⊆ I` would put
`f₂` back in `I`.

Nothing here needs `ℚ̄` to be a field in Lean's sense, only that it is a subring closed under
inverses (`QBar_inv_mem`). -/

/-- `bigIdeal n` is `XⁿV ∩ R`, which for `n ≥ 1` is all of `XⁿV`: the elements of `R` divisible
by `Xⁿ` in `ℂ⟦X⟧`. -/
def bigIdeal (n : ℕ) : Ideal R_123 where
  carrier := {f : R_123 | (X : PowerSeries ℂ) ^ n ∣ (f : PowerSeries ℂ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at ha hb ⊢
    exact dvd_add ha hb
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at hf ⊢
    exact Dvd.dvd.mul_left hf _

theorem mem_bigIdeal {n : ℕ} {f : R_123} :
    f ∈ bigIdeal n ↔ (X : PowerSeries ℂ) ^ n ∣ (f : PowerSeries ℂ) := Iff.rfl

/-- A constant from `ℚ̄`, as an element of `R = ℚ̄ + X ℂ⟦X⟧`. -/
noncomputable def constQ {q : ℂ} (hq : q ∈ QBar) : R_123 :=
  ⟨PowerSeries.C q, by simpa [mem_R_123] using mem_QBar.mp hq⟩

theorem coe_constQ {q : ℂ} (hq : q ∈ QBar) :
    ((constQ hq : R_123) : PowerSeries ℂ) = PowerSeries.C q := rfl

/-- Every nonzero power series factors as `X ^ k * u` with `u` of nonzero constant term. -/
theorem exists_order_factor {f : PowerSeries ℂ} (hf : f ≠ 0) :
    ∃ (k : ℕ) (u : PowerSeries ℂ), f = X ^ k * u ∧ constantCoeff u ≠ 0 :=
  ⟨f.order.toNat, divXPowOrder f, X_pow_order_mul_divXPowOrder.symm,
    fun h => hf (constantCoeff_divXPowOrder_eq_zero_iff.mp h)⟩

/-! ### The order of an ideal -/

/-- The set of indices at which some element of `I` has a nonzero coefficient. -/
def ordSet (I : Ideal R_123) : Set ℕ := {k | ∃ f ∈ I, coeff k (f : PowerSeries ℂ) ≠ 0}

/-- `ordI I` is the least order of a nonzero element of `I`. -/
noncomputable def ordI (I : Ideal R_123) : ℕ := sInf (ordSet I)

theorem ordSet_nonempty {I : Ideal R_123} (hI : I ≠ ⊥) : (ordSet I).Nonempty := by
  obtain ⟨f, hfI, hf0⟩ := (Submodule.ne_bot_iff _).mp hI
  have hfv : (f : PowerSeries ℂ) ≠ 0 := fun h => hf0 (Subtype.ext h)
  obtain ⟨k, hk⟩ := PowerSeries.exists_coeff_ne_zero_iff_ne_zero.mpr hfv
  exact ⟨k, f, hfI, hk⟩

theorem exists_mem_coeff_ordI_ne_zero {I : Ideal R_123} (hI : I ≠ ⊥) :
    ∃ f ∈ I, coeff (ordI I) (f : PowerSeries ℂ) ≠ 0 :=
  Nat.sInf_mem (ordSet_nonempty hI)

/-- Every element of `I` is divisible by `X ^ ordI I`. -/
theorem le_bigIdeal_ordI (I : Ideal R_123) : I ≤ bigIdeal (ordI I) := by
  intro f hf
  rw [mem_bigIdeal, PowerSeries.X_pow_dvd_iff]
  intro m hm
  by_contra hne
  exact Nat.notMem_of_lt_sInf hm ⟨f, hf, hne⟩

theorem ordI_mono {I J : Ideal R_123} (h : I ≤ J) (hI : I ≠ ⊥) : ordI J ≤ ordI I := by
  obtain ⟨f, hfI, hne⟩ := exists_mem_coeff_ordI_ne_zero hI
  exact Nat.sInf_le ⟨f, h hfI, hne⟩

/-- **`X^{n+1} V ⊆ I`** for `n = ordI I`: an element `a ∈ I` of exact order `n` is `Xⁿ u` with
`u` a unit of `ℂ⟦X⟧`, and `X^{n+1} g = a · (X u⁻¹ g)` with `X u⁻¹ g ∈ M ⊆ R`. -/
theorem bigIdeal_succ_le {I : Ideal R_123} (hI : I ≠ ⊥) : bigIdeal (ordI I + 1) ≤ I := by
  obtain ⟨a, haI, ha⟩ := exists_mem_coeff_ordI_ne_zero hI
  set n := ordI I with hn
  obtain ⟨u, hu⟩ : (X : PowerSeries ℂ) ^ n ∣ (a : PowerSeries ℂ) := le_bigIdeal_ordI I haI
  have hcu : constantCoeff u ≠ 0 := by
    have : coeff n (a : PowerSeries ℂ) = constantCoeff u := by
      rw [hu]
      simpa using PowerSeries.coeff_X_pow_mul u n 0
    rwa [this] at ha
  have huinv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hcu
  intro y hy
  obtain ⟨g, hg⟩ : (X : PowerSeries ℂ) ^ (n + 1) ∣ (y : PowerSeries ℂ) := hy
  have hw : (X : PowerSeries ℂ) * (u⁻¹ * g) ∈ R_123 :=
    mem_R_123_of_constantCoeff_eq_zero (by simp)
  have key : y = a * ⟨_, hw⟩ := by
    refine Subtype.ext ?_
    change (y : PowerSeries ℂ) = (a : PowerSeries ℂ) * ((X : PowerSeries ℂ) * (u⁻¹ * g))
    rw [hg, hu]
    calc (X : PowerSeries ℂ) ^ (n + 1) * g
        = X ^ n * X * g * (u * u⁻¹) := by rw [huinv, mul_one, pow_succ]
      _ = X ^ n * u * (X * (u⁻¹ * g)) := by ring
  rw [key]
  exact Ideal.mul_mem_right _ _ haI

/-! ### The `v`-closure computation -/

/-- **Two `ℚ̄`-independent leading coefficients force the `v`-closure to be all of `XⁿV`.**

If `J` contains `f₁, f₂`, both divisible by `Xⁿ`, with `w₁ = coeff n f₁ ≠ 0` and
`w₂ = coeff n f₂` such that `w₂ / w₁ ∉ ℚ̄`, then every `x ∈ XⁿV` passes the divisoriality test
for `J`; so if `J` is divisorial, `XⁿV ⊆ J`.

The heart of the matter is the order estimate `ord b < n + ord a` for any pair `(a, b)` with
`b ∣ a·i` for all `i ∈ J`: the two witnesses `f₁, f₂` rule out the extremal case `ord b = n +
ord a`, because there both quotients `a f₁ / b` and `a f₂ / b` would be *units of `V` lying in
`R`*, forcing `a₀w₁/b₀` and `a₀w₂/b₀` into `ℚ̄` and hence `w₂/w₁ ∈ ℚ̄`. -/
theorem bigIdeal_le_of_two_independent {J : Ideal R_123} {n : ℕ}
    (hJdiv : IsDivisorialIdeal J) {f₁ f₂ : R_123} (hf₁ : f₁ ∈ J) (hf₂ : f₂ ∈ J)
    (h₁ : (X : PowerSeries ℂ) ^ n ∣ (f₁ : PowerSeries ℂ))
    (h₂ : (X : PowerSeries ℂ) ^ n ∣ (f₂ : PowerSeries ℂ))
    (hw₁ : coeff n (f₁ : PowerSeries ℂ) ≠ 0)
    (hind : coeff n (f₂ : PowerSeries ℂ) * (coeff n (f₁ : PowerSeries ℂ))⁻¹ ∉ QBar) :
    bigIdeal n ≤ J := by
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₂, hF₂⟩ := h₂
  have hcF₁ : constantCoeff F₁ = coeff n (f₁ : PowerSeries ℂ) := by
    rw [hF₁]; simpa using (PowerSeries.coeff_X_pow_mul F₁ n 0).symm
  have hcF₂ : constantCoeff F₂ = coeff n (f₂ : PowerSeries ℂ) := by
    rw [hF₂]; simpa using (PowerSeries.coeff_X_pow_mul F₂ n 0).symm
  intro x hx
  obtain ⟨x', hx'⟩ : (X : PowerSeries ℂ) ^ n ∣ (x : PowerSeries ℂ) := hx
  refine hJdiv x fun a b hb hdvd => ?_
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  have hav : (a : PowerSeries ℂ) ≠ 0 := fun h => ha (Subtype.ext h)
  have hbv : (b : PowerSeries ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
  obtain ⟨α, A, haA, hcA⟩ := exists_order_factor hav
  obtain ⟨β, B, hbB, hcB⟩ := exists_order_factor hbv
  have hBinv : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hcB
  -- the two divisibilities coming from `f₁` and `f₂`
  obtain ⟨h₁', hh₁'⟩ := hdvd f₁ hf₁
  obtain ⟨h₂', hh₂'⟩ := hdvd f₂ hf₂
  have hh₁ : (X : PowerSeries ℂ) ^ (n + α) * (A * F₁)
      = (X : PowerSeries ℂ) ^ β * (B * (h₁' : PowerSeries ℂ)) := by
    have := congrArg (fun t : R_123 => (t : PowerSeries ℂ)) hh₁'
    simp only [Subring.coe_mul] at this
    rw [haA, hF₁, hbB] at this
    calc (X : PowerSeries ℂ) ^ (n + α) * (A * F₁)
        = X ^ α * A * (X ^ n * F₁) := by ring
      _ = X ^ β * B * (h₁' : PowerSeries ℂ) := this
      _ = X ^ β * (B * (h₁' : PowerSeries ℂ)) := by ring
  have hh₂ : (X : PowerSeries ℂ) ^ (n + α) * (A * F₂)
      = (X : PowerSeries ℂ) ^ β * (B * (h₂' : PowerSeries ℂ)) := by
    have := congrArg (fun t : R_123 => (t : PowerSeries ℂ)) hh₂'
    simp only [Subring.coe_mul] at this
    rw [haA, hF₂, hbB] at this
    calc (X : PowerSeries ℂ) ^ (n + α) * (A * F₂)
        = X ^ α * A * (X ^ n * F₂) := by ring
      _ = X ^ β * B * (h₂' : PowerSeries ℂ) := this
      _ = X ^ β * (B * (h₂' : PowerSeries ℂ)) := by ring
  -- `β ≤ n + α`, since `X ^ β ∣ a * f₁` and `a * f₁` has a nonzero coefficient in degree `n + α`
  have hβle : β ≤ n + α := by
    by_contra hcon
    rw [Nat.not_le] at hcon
    have hcoeff : coeff (n + α) ((X : PowerSeries ℂ) ^ (n + α) * (A * F₁)) ≠ 0 := by
      have : coeff (n + α) ((X : PowerSeries ℂ) ^ (n + α) * (A * F₁))
          = constantCoeff (A * F₁) := by
        simpa using PowerSeries.coeff_X_pow_mul (A * F₁) (n + α) 0
      rw [this, map_mul, hcF₁]
      exact mul_ne_zero hcA hw₁
    refine hcoeff ?_
    rw [hh₁]
    have : (X : PowerSeries ℂ) ^ β ∣ X ^ β * (B * (h₁' : PowerSeries ℂ)) := Dvd.intro _ rfl
    exact (PowerSeries.X_pow_dvd_iff.mp this) (n + α) hcon
  -- and in fact `β < n + α`, else `w₂ / w₁` would be algebraic
  have hβlt : β < n + α := by
    rcases lt_or_eq_of_le hβle with h | h
    · exact h
    exfalso
    rw [← h] at hh₁ hh₂
    have hXne : ((X : PowerSeries ℂ) ^ β) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have e₁ : A * F₁ = B * (h₁' : PowerSeries ℂ) := mul_left_cancel₀ hXne hh₁
    have e₂ : A * F₂ = B * (h₂' : PowerSeries ℂ) := mul_left_cancel₀ hXne hh₂
    set q₁ := constantCoeff (h₁' : PowerSeries ℂ) with hq₁d
    set q₂ := constantCoeff (h₂' : PowerSeries ℂ) with hq₂d
    have c₁ : constantCoeff A * coeff n (f₁ : PowerSeries ℂ) = constantCoeff B * q₁ := by
      have := congrArg (constantCoeff (R := ℂ)) e₁
      simpa [map_mul, hcF₁] using this
    have c₂ : constantCoeff A * coeff n (f₂ : PowerSeries ℂ) = constantCoeff B * q₂ := by
      have := congrArg (constantCoeff (R := ℂ)) e₂
      simpa [map_mul, hcF₂] using this
    have hq₁mem : q₁ ∈ QBar := h₁'.property
    have hq₂mem : q₂ ∈ QBar := h₂'.property
    have hq₁ne : q₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at c₁
      exact (mul_ne_zero hcA hw₁) c₁
    refine hind ?_
    have hprod : (constantCoeff A * constantCoeff B) * (coeff n (f₂ : PowerSeries ℂ) * q₁)
        = (constantCoeff A * constantCoeff B) * (q₂ * coeff n (f₁ : PowerSeries ℂ)) := by
      calc (constantCoeff A * constantCoeff B) * (coeff n (f₂ : PowerSeries ℂ) * q₁)
          = (constantCoeff A * coeff n (f₂ : PowerSeries ℂ)) * (constantCoeff B * q₁) := by ring
        _ = (constantCoeff B * q₂) * (constantCoeff A * coeff n (f₁ : PowerSeries ℂ)) := by
            rw [c₂, ← c₁]
        _ = (constantCoeff A * constantCoeff B) * (q₂ * coeff n (f₁ : PowerSeries ℂ)) := by ring
    have hmain : coeff n (f₂ : PowerSeries ℂ) * q₁ = q₂ * coeff n (f₁ : PowerSeries ℂ) :=
      mul_left_cancel₀ (mul_ne_zero hcA hcB) hprod
    have hkey : coeff n (f₂ : PowerSeries ℂ) * (coeff n (f₁ : PowerSeries ℂ))⁻¹ = q₂ * q₁⁻¹ := by
      field_simp
      linear_combination hmain
    rw [hkey]
    exact QBar.mul_mem hq₂mem (QBar_inv_mem hq₁mem)
  -- build the quotient
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n + α = β + (d + 1) := ⟨n + α - β - 1, by omega⟩
  have hmem : (X : PowerSeries ℂ) * ((X : PowerSeries ℂ) ^ d * (x' * (A * B⁻¹))) ∈ R_123 :=
    mem_R_123_of_constantCoeff_eq_zero (by simp)
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have hRHS : (X : PowerSeries ℂ) ^ β * B * (X * (X ^ d * (x' * (A * B⁻¹))))
      = X ^ (β + (d + 1)) * (x' * A) := by
    have hre : (X : PowerSeries ℂ) ^ β * B * (X * (X ^ d * (x' * (A * B⁻¹))))
        = X ^ β * X ^ d * X * (x' * A) * (B * B⁻¹) := by ring
    rw [hre, hBinv, mul_one, pow_add, pow_succ]
    ring
  change (x : PowerSeries ℂ) * (a : PowerSeries ℂ)
    = (b : PowerSeries ℂ) * ((X : PowerSeries ℂ) * (X ^ d * (x' * (A * B⁻¹))))
  rw [hx', haA, hbB, mul_assoc, hRHS, ← hd, pow_add]
  ring

/-! ### The chain condition -/

/-- The strictly antitone measure on nonzero divisorial ideals. -/
noncomputable def measure (I : Ideal R_123) : ℕ :=
  2 * ordI I + (if I = bigIdeal (ordI I) then 0 else 1)

theorem measure_lt {I J : Ideal R_123} (hI : I ≠ ⊥) (hJdiv : IsDivisorialIdeal J)
    (hlt : I < J) : measure J < measure I := by
  classical
  have hle : I ≤ J := le_of_lt hlt
  have hord : ordI J ≤ ordI I := ordI_mono hle hI
  rcases lt_or_eq_of_le hord with hlt' | heq
  · have h1 : measure J ≤ 2 * ordI J + 1 := by
      unfold measure; split <;> omega
    have h2 : 2 * ordI I ≤ measure I := by
      unfold measure; split <;> omega
    omega
  -- same order: the larger ideal must be all of `XⁿV`, the smaller one cannot be
  obtain ⟨f₁, hf₁I, hw₁⟩ := exists_mem_coeff_ordI_ne_zero hI
  obtain ⟨f₂, hf₂J, hf₂I⟩ : ∃ f ∈ J, f ∉ I := by
    by_contra hcon
    refine absurd (le_antisymm hle fun f hf => ?_) (ne_of_lt hlt)
    by_contra hfI
    exact hcon ⟨f, hf, hfI⟩
  have h₁ : (X : PowerSeries ℂ) ^ ordI I ∣ (f₁ : PowerSeries ℂ) := le_bigIdeal_ordI I hf₁I
  have h₂ : (X : PowerSeries ℂ) ^ ordI I ∣ (f₂ : PowerSeries ℂ) := by
    rw [← heq]; exact le_bigIdeal_ordI J hf₂J
  have hind : coeff (ordI I) (f₂ : PowerSeries ℂ) * (coeff (ordI I) (f₁ : PowerSeries ℂ))⁻¹
      ∉ QBar := by
    intro hq
    set q := coeff (ordI I) (f₂ : PowerSeries ℂ) * (coeff (ordI I) (f₁ : PowerSeries ℂ))⁻¹ with hqd
    have hq2 : coeff (ordI I) (f₂ : PowerSeries ℂ) = q * coeff (ordI I) (f₁ : PowerSeries ℂ) := by
      rw [hqd]; field_simp
    have hgJ : f₂ - constQ hq * f₁ ∈ J := J.sub_mem hf₂J (J.mul_mem_left _ (hle hf₁I))
    have hgI : f₂ - constQ hq * f₁ ∈ bigIdeal (ordI I + 1) := by
      rw [mem_bigIdeal, PowerSeries.X_pow_dvd_iff]
      intro m hm
      have hcoe : ((f₂ - constQ hq * f₁ : R_123) : PowerSeries ℂ)
          = (f₂ : PowerSeries ℂ) - PowerSeries.C q * (f₁ : PowerSeries ℂ) := by
        simp [coe_constQ]
      rw [hcoe, map_sub, PowerSeries.coeff_C_mul]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
      · rw [PowerSeries.X_pow_dvd_iff.mp h₂ m hm', PowerSeries.X_pow_dvd_iff.mp h₁ m hm']
        ring
      · subst hm'; rw [hq2]; ring
    have hgI' : f₂ - constQ hq * f₁ ∈ I := bigIdeal_succ_le hI hgI
    refine hf₂I ?_
    have := I.add_mem hgI' (I.mul_mem_left (constQ hq) hf₁I)
    simpa using this
  have hJbig : J = bigIdeal (ordI J) := by
    refine le_antisymm (le_bigIdeal_ordI J) ?_
    rw [heq]
    exact bigIdeal_le_of_two_independent hJdiv (hle hf₁I) hf₂J h₁ h₂ hw₁ hind
  have hInotbig : I ≠ bigIdeal (ordI I) := by
    intro hcon
    rw [← heq] at hcon
    exact absurd (hcon.trans hJbig.symm) (ne_of_lt hlt)
  unfold measure
  rw [show (if J = bigIdeal (ordI J) then 0 else 1) = 0 from by simp [← hJbig],
    show (if I = bigIdeal (ordI I) then 0 else 1) = 1 from by simp [hInotbig], heq]
  omega

theorem wellFoundedGT_divisorial :
    WellFoundedGT {I : Ideal R_123 // I ≠ ⊥ ∧ IsDivisorialIdeal I} := by
  have hwf : WellFounded (InvImage (· < ·)
      (fun a : {I : Ideal R_123 // I ≠ ⊥ ∧ IsDivisorialIdeal I} => measure a.val)) :=
    InvImage.wf _ (wellFounded_lt (α := ℕ))
  refine Subrelation.wf ?_ hwf
  intro a b hab
  exact measure_lt b.property.1 a.property.2 hab

end R_123

open R_123 in
/-- DART records `RING_000123 × PROP_000122` as **has**: `ℚ̄ + X ℂ⟦X⟧` is a Mori domain.
G. W. Chang, *Some characterizations of Krull domains*, Korean J. Math. (1999), Example 7
(DART `CITE_000400`). -/
@[dart_ring_property]
theorem P_122_R_123 : P_122 R_123 :=
  ⟨inferInstance, inferInstance, wellFoundedGT_divisorial⟩

end DartLean
