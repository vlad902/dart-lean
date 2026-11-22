module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_104.Def
public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.RingTheorems.T_74
public import DartLean.Slop.RingTheorems.T_423
public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Chain rings and the distributive ideal lattice (`PROP_000104`)

A packaging layer over `T_74` (uniserial ⟹ distributive) and `T_423` (commutative +
distributive ⟹ Armendariz), plus the two constructions that supply `PreValuationRing` for the
rings of DART's "commutative chain ring" cluster.

Mathlib's `PreValuationRing R` (`∀ a b, ∃ c, a * c = b ∨ b * c = a`) is *exactly* DART's
`PROP_000076` ("uniserial") for a commutative ring, by `PreValuationRing.iff_ideal_total`; no
domain hypothesis is involved, so it applies to all the local Artinian/nil examples below. -/

/-- For a commutative ring, Mathlib's `PreValuationRing` is DART's `PROP_000076` (uniserial):
the ideal lattice is a chain. -/
theorem P_76_left_of_preValuationRing (R : Type u) [CommRing R] [PreValuationRing R] :
    P_76.left R :=
  fun I J => (PreValuationRing.iff_ideal_total.mp ‹_›).total I J

/-- A commutative chain ring has a distributive ideal lattice (`PROP_000104`), by `T_74`. -/
theorem P_104_left_of_preValuationRing (R : Type u) [CommRing R] [PreValuationRing R] :
    P_104.left R :=
  T_74 (P_76_left_of_preValuationRing R)

/-- `PROP_000104` from the elementwise arithmetical criterion. -/
theorem P_104_left_of_arithCriterion {R : Type u} [CommRing R] (h : ArithCriterion R) :
    P_104.left R :=
  distrib_of_arithCriterion h

/-- A commutative chain ring satisfies the elementwise arithmetical criterion. -/
theorem arithCriterion_of_preValuationRing (R : Type u) [CommRing R] [PreValuationRing R] :
    ArithCriterion R :=
  arithCriterion_of_distrib (P_104_left_of_preValuationRing R)

/-- `PROP_000155` (Armendariz) for a commutative ring with distributive ideal lattice: `T_423`
with the disjunction resolved on the left. -/
theorem P_155_of_P_104_left {R : Type u} [CommRing R] (h : P_104.left R) : P_155 R :=
  T_423 ⟨CommMagma.to_isCommutative, Or.inl h⟩

/-- `PROP_000155` for a commutative chain ring. -/
theorem P_155_of_preValuationRing (R : Type u) [CommRing R] [PreValuationRing R] : P_155 R :=
  P_155_of_P_104_left (P_104_left_of_preValuationRing R)

/-! ### Trivial extensions `T(D, M)` over a chain ring -/

/-- **`T(D, M)` is a chain ring** whenever `D` is a commutative chain ring, `M` is divisible by
every nonzero element of `D`, and the cyclic submodules of `M` are comparable.

Compare `DartLean/Slop/Idealization/TrivialExtensionOverInt.lean`, which proves the weaker *arithmetical*
conclusion for `D = ℤ` — there `D` itself is not a chain ring, so `T(ℤ, M)` is not either. -/
theorem preValuationRing_trivSqZeroExt {D : Type u} {M : Type u} [CommRing D] [AddCommGroup M]
    [Module D M] [Module Dᵐᵒᵖ M] [IsCentralScalar D M] [PreValuationRing D]
    (hdiv : ∀ d : D, d ≠ 0 → ∀ y : M, ∃ z, d • z = y)
    (hcmp : ∀ x y : M, (∃ d : D, d • x = y) ∨ (∃ d : D, d • y = x)) :
    PreValuationRing (TrivSqZeroExt D M) := by
  constructor
  intro a b
  -- the "both first coordinates vanish" case, used twice
  have key : ∀ a b : TrivSqZeroExt D M, a.fst = 0 → b.fst = 0 →
      ∃ c : TrivSqZeroExt D M, a * c = b ∨ b * c = a := by
    intro a b ha hb
    rcases hcmp a.snd b.snd with ⟨d, hd⟩ | ⟨d, hd⟩
    · refine ⟨TrivSqZeroExt.inl d, Or.inl (TrivSqZeroExt.ext ?_ ?_)⟩
      · simp [ha, hb]
      · simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul, ha, hd]
    · refine ⟨TrivSqZeroExt.inl d, Or.inr (TrivSqZeroExt.ext ?_ ?_)⟩
      · simp [ha, hb]
      · simp [TrivSqZeroExt.snd_mul, op_smul_eq_smul, hb, hd]
  -- the "the first coordinate of `a` divides that of `b`, and is nonzero" case
  have main : ∀ a b : TrivSqZeroExt D M, ∀ c₁ : D, a.fst * c₁ = b.fst → a.fst ≠ 0 →
      ∃ c : TrivSqZeroExt D M, a * c = b := by
    intro a b c₁ hc₁ ha
    obtain ⟨c₂, hc₂⟩ := hdiv a.fst ha (b.snd - c₁ • a.snd)
    refine ⟨TrivSqZeroExt.inl c₁ + TrivSqZeroExt.inr c₂, TrivSqZeroExt.ext ?_ ?_⟩
    · simpa using hc₁
    · have h : a.fst • c₂ + c₁ • a.snd = b.snd := by rw [hc₂]; abel
      simpa [TrivSqZeroExt.snd_mul, op_smul_eq_smul] using h
  obtain ⟨c₁, hc₁ | hc₁⟩ := PreValuationRing.cond a.fst b.fst
  · by_cases ha : a.fst = 0
    · exact key a b ha (by rw [← hc₁, ha, zero_mul])
    · obtain ⟨c, hc⟩ := main a b c₁ hc₁ ha
      exact ⟨c, Or.inl hc⟩
  · by_cases hb : b.fst = 0
    · exact key a b (by rw [← hc₁, hb, zero_mul]) hb
    · obtain ⟨c, hc⟩ := main b a c₁ hc₁ hb
      exact ⟨c, Or.inr hc⟩

/-- **The dual numbers over a field are a chain ring**: the only ideals are `0`, `(ε)` and the
whole ring.  A special case of `preValuationRing_trivSqZeroExt` with `M = K`. -/
theorem preValuationRing_dualNumber (K : Type u) [Field K] : PreValuationRing (DualNumber K) := by
  refine preValuationRing_trivSqZeroExt (D := K) (M := K) (fun d hd y => ⟨d⁻¹ * y, ?_⟩)
    (fun x y => ?_)
  · rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  · rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inl ⟨y * x⁻¹, by rw [smul_eq_mul, inv_mul_cancel_right₀ hx]⟩

/-! ### `ZMod (p ^ k)` -/

/-- Every element of `ZMod (p ^ k)` is a power of `p` times a unit (`0` itself being
`p ^ k · 1`). -/
theorem exists_pow_mul_isUnit_zmod {p : ℕ} (hp : p.Prime) (k : ℕ) (x : ZMod (p ^ k)) :
    ∃ (i : ℕ) (u : ZMod (p ^ k)), IsUnit u ∧ x = (p : ZMod (p ^ k)) ^ i * u := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.pos.ne'⟩
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨k, 1, isUnit_one, ?_⟩
    rw [mul_one, ← Nat.cast_pow, ZMod.natCast_self]
  · have hval : ((x.val : ℕ) : ZMod (p ^ k)) = x := ZMod.natCast_rightInverse x
    have hne : x.val ≠ 0 := fun h => hx (by rw [← hval, h, Nat.cast_zero])
    obtain ⟨i, m, hm, hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hne p hp.ne_one
    refine ⟨i, (m : ZMod (p ^ k)), ?_, ?_⟩
    · exact (ZMod.isUnit_iff_coprime m (p ^ k)).mpr
        (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm)
    · rw [← hval, hx']; push_cast; ring

/-- **`ZMod (p ^ k)` is a chain ring**: its ideals are the `(p ^ i)`, which form a chain. -/
theorem preValuationRing_zmod_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    PreValuationRing (ZMod (p ^ k)) := by
  constructor
  intro a b
  obtain ⟨i, u, hu, rfl⟩ := exists_pow_mul_isUnit_zmod hp k a
  obtain ⟨j, v, hv, rfl⟩ := exists_pow_mul_isUnit_zmod hp k b
  set π : ZMod (p ^ k) := (p : ZMod (p ^ k)) with hπ
  rcases le_total i j with h | h
  · obtain ⟨U, hU⟩ := hu
    refine ⟨(↑U⁻¹ : ZMod (p ^ k)) * (π ^ (j - i) * v), Or.inl ?_⟩
    have hpow : π ^ i * π ^ (j - i) = π ^ j := by rw [← pow_add]; congr 1; omega
    have huU : u * (↑U⁻¹ : ZMod (p ^ k)) = 1 := by
      rw [← hU]; exact_mod_cast U.mul_inv
    calc π ^ i * u * ((↑U⁻¹ : ZMod (p ^ k)) * (π ^ (j - i) * v))
        = u * (↑U⁻¹ : ZMod (p ^ k)) * (π ^ i * π ^ (j - i)) * v := by ring
      _ = π ^ j * v := by rw [huU, hpow, one_mul]
  · obtain ⟨V, hV⟩ := hv
    refine ⟨(↑V⁻¹ : ZMod (p ^ k)) * (π ^ (i - j) * u), Or.inr ?_⟩
    have hpow : π ^ j * π ^ (i - j) = π ^ i := by rw [← pow_add]; congr 1; omega
    have hvV : v * (↑V⁻¹ : ZMod (p ^ k)) = 1 := by
      rw [← hV]; exact_mod_cast V.mul_inv
    calc π ^ j * v * ((↑V⁻¹ : ZMod (p ^ k)) * (π ^ (i - j) * u))
        = v * (↑V⁻¹ : ZMod (p ^ k)) * (π ^ j * π ^ (i - j)) * u := by ring
      _ = π ^ i * u := by rw [hvV, hpow, one_mul]

end DartLean
