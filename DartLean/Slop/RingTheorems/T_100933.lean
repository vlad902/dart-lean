module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_16.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Divisibility.PIRJohnson
public import DartLean.Slop.Divisibility.PIRSemiprimeSplit

@[expose] public section

universe u

namespace DartLean

/-! # `T_100933` — directly irreducible ∧ fully semiprime ∧ PIR (L) ⟹ simple

**Strengthened** from the informal rule *prime ∧ fully semiprime ∧ PIR (L) ⟹ simple*: "prime" is
weakened to "directly irreducible" (`P_38`), which prime implies.

**Proof.**  This project's own argument; DaRT's publications were searched (Goldie, Jategaonkar,
principal ideal rings) and none states it.  Let `R` be nontrivial, directly irreducible, fully
semiprime and a left PIR.
1. *`R` is prime.*  The zero ideal is semiprime.  A semiprime left PIR which is not prime has a
   central idempotent `≠ 0, 1` (`PIRSemiprimeSplit.exists_centralIdempotent`, Jategaonkar LNM 123,
   II.4.9), excluded by direct irreducibility.
2. Let `0 ≠ M ≠ R` be an ideal, `M = R m`.  As `R m` is two-sided, `m r = s m`, so `R m²` is a
   two-sided ideal inside `M`, hence proper and semiprime; `m r m = s m² ∈ R m²` gives
   `m ∈ R m²`, i.e. `m = a m m` and `(1 - a m) m = 0`.
3. In a left Noetherian prime ring a nonzero `m` with `R m` two-sided is left regular
   (`PIRJohnson.mul_pow_eq_zero_of_prime`, Johnson's third theorem, LNM 123 II.4.6).  So
   `1 = a m ∈ M`: contradiction.

`Nontrivial R` is needed (the zero ring satisfies the hypotheses); DaRT assumes it.
-/

open Ideal in
/-- **T_100933** (matching `T_100933/LOG.yaml`, `0:38 ∧ 0:16 ∧ 2:66 ⟹ 0:3`): *a nontrivial directly
irreducible, fully semiprime left principal ideal ring is simple.* -/
@[dart_ring_theorem]
theorem T_100933 {R : Type u} [Ring R] [Nontrivial R] :
    P_38 R ∧ P_16 R ∧ P_66.left R → P_3 R := by
  rintro ⟨h38, h16, h66⟩
  have : IsPrincipalIdealRing R := h66
  -- every proper two-sided ideal is semiprime
  have hsp : ∀ I : Ideal R, I.IsTwoSided → I ≠ ⊤ → ∀ a, (∀ r, a * r * a ∈ I) → a ∈ I := by
    intro I hI2 hI a ha
    have hI' : I.toTwoSided ≠ ⊤ := by
      intro h
      apply hI
      rw [eq_top_iff_one, ← mem_toTwoSided, h]
      exact TwoSidedIdeal.mem_top _
    have := (semiprime_quotient_iff _).mp (h16 _ hI') a fun r => mem_toTwoSided.mpr (ha r)
    exact mem_toTwoSided.mp this
  have hsemi0 : ∀ a : R, (∀ r, a * r * a = 0) → a = 0 := by
    intro a ha
    have := hsp ⊥ inferInstance bot_ne_top a (by simpa using ha)
    simpa using this
  -- `R` is prime
  have hprime : ∀ x y : R, (∀ r, x * r * y = 0) → x = 0 ∨ y = 0 := by
    intro x y hxy
    by_contra hc
    push Not at hc
    obtain ⟨f, hf, hfc, hf0, hf1⟩ :=
      PIRSemiprimeSplit.exists_centralIdempotent hsemi0 hc.1 hc.2 hxy
    rcases h38 f hf hfc with h | h
    · exact hf0 h
    · exact hf1 h
  change IsSimpleRing R
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨inferInstance, fun I hI2 => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hI0, hItop⟩ := hc
  obtain ⟨m, hm⟩ := (IsPrincipalIdealRing.principal I).principal
  replace hm : I = span {m} := hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hI0 (by rw [hm, span_singleton_eq_bot.mpr rfl])
  have hmI : m ∈ I := hm ▸ mem_span_singleton_self m
  have hcomm : ∀ r, ∃ s, m * r = s * m := fun r => by
    have : m * r ∈ I := hI2.mul_mem_of_left r hmI
    rw [hm] at this
    obtain ⟨s, hs⟩ := mem_span_singleton'.mp this
    exact ⟨s, hs.symm⟩
  have : (span {m}).IsTwoSided := hm ▸ hI2
  have hreg : ∀ x, x * m = 0 → x = 0 := fun x hx =>
    PIRJohnson.mul_pow_eq_zero_of_prime hprime m hm0 1 x (by rwa [pow_one])
  -- `K = R m²` is a proper two-sided ideal containing `m`
  have hK2 : (span {m * m} : Ideal R).IsTwoSided := by
    refine ⟨fun r hk => ?_⟩
    obtain ⟨t, rfl⟩ := mem_span_singleton'.mp hk
    obtain ⟨s, hs⟩ := hcomm r
    obtain ⟨s', hs'⟩ := hcomm s
    refine mem_span_singleton'.mpr ⟨t * s', ?_⟩
    calc t * s' * (m * m) = t * (s' * m) * m := by simp only [mul_assoc]
      _ = t * (m * s) * m := by rw [hs']
      _ = t * m * (s * m) := by simp only [mul_assoc]
      _ = t * m * (m * r) := by rw [hs]
      _ = t * (m * m) * r := by simp only [mul_assoc]
  have hKtop : (span {m * m} : Ideal R) ≠ ⊤ := fun h => hItop (top_le_iff.mp
    (h ▸ (span_singleton_le_iff_mem I).mpr (I.mul_mem_left m hmI)))
  have hmK : m ∈ (span {m * m} : Ideal R) := hsp _ hK2 hKtop m fun r => by
    obtain ⟨s, hs⟩ := hcomm r
    rw [hs, mul_assoc]
    exact Ideal.mul_mem_left _ s (mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := mem_span_singleton'.mp hmK
  have h1 : (1 - a * m) * m = 0 := by rw [sub_mul, one_mul, mul_assoc, ha, sub_self]
  apply hItop
  rw [eq_top_iff_one, sub_eq_zero.mp (hreg _ h1)]
  exact I.mul_mem_left a hmI

/-- Mirror of **T_100933** (`0:38 ∧ 0:16 ∧ 3:66 ⟹ 0:3`), applied to `Rᵐᵒᵖ`. -/
theorem T_100933_right {R : Type u} [Ring R] [Nontrivial R] :
    P_38 R ∧ P_16 R ∧ P_66.right R → P_3 R := by
  rintro ⟨h38, h16, h66⟩
  exact (P_3.symmetric_iff R).mpr (T_100933 (R := Rᵐᵒᵖ)
    ⟨(P_38.symmetric_iff R).mp h38, (P_16.symmetric_iff R).mp h16, h66⟩)

end DartLean
