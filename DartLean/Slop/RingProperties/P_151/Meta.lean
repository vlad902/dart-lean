module

public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_151` (periodic: `∀ x, ∃ n > 1, x ^ n = x`)

DART records `MP_3` (subrings), `MP_4` (quotient rings), `MP_7`/`MP_8` (corner rings `eRe`, the
full-idempotent case via the generic `MP_8_of_MP_7` bridge from the stronger unconditional `MP_7`),
and `MP_10` (center, via the generic `MP_10_of_MP_3` bridge).

DART's own commutativity fact for `P_151` (Jacobson's classical theorem that a periodic ring is
commutative) is out of scope for this file — all four facts below are proved *without* it, as pure
closure properties of the raw periodicity condition `∀ x, ∃ n > 1, x ^ n = x` under substructures,
quotients, and corners. So this is not a reuse of `P_1`'s (commutative) `Meta.lean` at all; every
fact here is a fresh (if short) elementwise argument. -/

/-- **Subrings.** For `x : S`, apply periodicity to `↑x : R` and transport back along
`Subring.coe_pow`/`Subtype.ext`. -/
@[dart_metaproperty]
theorem MP_3_P_151 : MP_3 P_151 := by
  dsimp [MP_3, P_151, RingProperty.left]
  intro R _ S hR x
  obtain ⟨n, hn, heq⟩ := hR (x : R)
  refine ⟨n, hn, Subtype.ext ?_⟩
  rw [S.coe_pow]
  exact heq

@[dart_metaproperty]
theorem MP_10_P_151 : MP_10 P_151 := MP_10_of_MP_3 MP_3_P_151

/-- **Quotients by a proper (two-sided) ideal.** The quotient map `I.ringCon.mk'` is surjective, so
every `y` lifts to some `x` with `I.ringCon.mk' x = y`; periodicity of `x` in `R` pushes forward
along the ring hom. `MP_4`'s hypothesis `I ≠ ⊤` is not used (as with `P_47`'s `MP_4`). -/
@[dart_metaproperty]
theorem MP_4_P_151 : MP_4 P_151 := by
  dsimp [MP_4, P_151, RingProperty.left]
  intro R _ I _ hR y
  obtain ⟨x, rfl⟩ := I.ringCon.mk'_surjective y
  obtain ⟨n, hn, heq⟩ := hR x
  exact ⟨n, hn, by rw [← map_pow, heq]⟩

/-- Powers in a corner ring `eRe` agree with `R`-powers on the underlying value, for exponents
`≥ 1` (the base case `n = 0` differs: `q ^ 0 = 1 = e`, not `q.1 ^ 0 = 1`, but periodicity never
needs `n = 0`). -/
private theorem corner_pow_val {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (q : he.Corner) : ∀ n : ℕ, 1 ≤ n → (q ^ n).val = q.val ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn0 | hn0
    · subst hn0
      simp
    · rw [pow_succ, pow_succ]
      change (q ^ n).val * q.val = q.val ^ n * q.val
      rw [ih hn0]

/-- **The corner `eRe` for an arbitrary idempotent.** For `q : eRe`, apply periodicity of `R` to
`q.1 : R` to get `n > 1` with `q.1 ^ n = q.1`; `corner_pow_val` transports this back to `q ^ n = q`
in `eRe`. No fullness of `e` is needed.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000151`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_151 : MP_7 P_151 := by
  dsimp [MP_7, P_151, RingProperty.left]
  intro R _ e idem hR q
  obtain ⟨n, hn, heq⟩ := hR q.val
  refine ⟨n, hn, Subtype.ext ?_⟩
  rw [corner_pow_val idem q n (by omega)]
  exact heq

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_151` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_151 : MP_8 P_151 := MP_8_of_MP_7 MP_7_P_151

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000151`).

A periodic ring is *von Neumann regular* on the nose (`xⁿ = x` with `n ≥ 2` gives
`x = x · xⁿ⁻² · x`), hence zero-dimensional, so the fifth bridge
(`surjective_algebraMap_localization_of_forall_pow_eq`, here at exponent `m = 1`) makes
`algebraMap R (Localization S)` **surjective** and `MP_9` collapses into `MP_4`; periodicity is
inherited by surjective images by pushing `xⁿ = x` through the map.  Jacobson, *Structure of
Rings*, AMS Colloq. **37**, §XI. -/
@[dart_metaproperty]
theorem MP_9_P_151 : MP_9 P_151 := by
  dsimp [MP_9, P_151, RingProperty.left]
  intro R _ S _ h
  have hsurj : Function.Surjective (algebraMap R (Localization S)) :=
    surjective_algebraMap_localization_of_forall_pow_eq S fun s => by
      obtain ⟨n, hn, hs⟩ := h s
      refine ⟨1, s ^ (n - 2), ?_⟩
      have hn2 : 1 + 1 + (n - 2) = n := by omega
      rw [pow_one, ← pow_add, hn2, hs]
  intro z
  obtain ⟨x, rfl⟩ := hsurj z
  obtain ⟨n, hn, hx⟩ := h x
  exact ⟨n, hn, by rw [← map_pow, hx]⟩

/-! ## Products (`MP_5`/`MP_6`) — `MP_5` **TRUE**, `MP_6` **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000151`). -/

/-- **A periodicity exponent extends along its own cycle**: from `xⁿ = x` (with `n ≥ 1`) we get
`x^(n + k(n-1)) = x` for every `k`, since `x^(n-1)·x = xⁿ = x`.

This is what replaces the simple "take the max" of the neighbouring chain-condition properties:
periodicity exponents cannot just be increased by `1`, but they can be increased by multiples of
`n - 1`, which is enough to synchronise finitely many of them. -/
theorem pow_eq_self_add_mul {M : Type*} [Monoid M] {x : M} {n : ℕ} (hn : 1 ≤ n) (h : x ^ n = x) :
    ∀ k : ℕ, x ^ (n + k * (n - 1)) = x := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hsplit : n + (k + 1) * (n - 1) = (n + k * (n - 1)) + (n - 1) := by
        rw [Nat.succ_mul]; omega
      rw [hsplit, pow_add, ih, ← pow_succ' x (n - 1), show n - 1 + 1 = n from by omega]
      exact h

/-- **Finite products — TRUE.**  Each coordinate has its own exponent `nᵢ > 1`; a common exponent
must be `≡ 1 (mod nᵢ - 1)` and `≥ nᵢ` for every `i` simultaneously, and
`N = (∏ᵢ (nᵢ - 1)) · (sup ᵢ nᵢ) + 1` is such a number.  `pow_eq_self_add_mul` then supplies
`x_iᴺ = x_i` in every coordinate. -/
@[dart_metaproperty]
theorem MP_5_P_151 : MP_5.{u} P_151 := by
  classical
  dsimp [MP_5, P_151, RingProperty.left]
  intro ι _ _ R _ hR x
  cases nonempty_fintype ι
  choose n hn hx using fun i => hR i (x i)
  set L : ℕ := Finset.univ.prod (fun i => n i - 1) with hLdef
  set K : ℕ := Finset.univ.sup n with hKdef
  have hLpos : 0 < L := Finset.prod_pos fun i _ => by have := hn i; omega
  have hKpos : 0 < K :=
    lt_of_lt_of_le (by have := hn (Classical.arbitrary ι); omega)
      (Finset.le_sup (f := n) (Finset.mem_univ (Classical.arbitrary ι)))
  refine ⟨L * K + 1, by have := Nat.mul_pos hLpos hKpos; omega, funext fun i => ?_⟩
  have hni : 1 < n i := hn i
  have hdvd : (n i - 1) ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c, hc⟩ : (n i - 1) ∣ L * K := hdvd.mul_right K
  have hKle : n i ≤ K := Finset.le_sup (f := n) (Finset.mem_univ i)
  have hLK : n i - 1 < L * K := by
    have h1 : 1 * K ≤ L * K := Nat.mul_le_mul_right K hLpos
    simp only [one_mul] at h1
    omega
  have hstep := pow_eq_self_add_mul (x := x i) (n := n i) (by omega) (hx i) (c - 1)
  have hexp : n i + (c - 1) * (n i - 1) = L * K + 1 := by
    have hsub : (c - 1) * (n i - 1) = (n i - 1) * c - (n i - 1) := by
      rw [Nat.sub_mul, one_mul, Nat.mul_comm c (n i - 1)]
    rw [hsub, ← hc]
    omega
  rw [hexp] at hstep
  exact hstep

/-- If `s xⁿ = s x` with `n ≥ 1`, then `s x^(1 + k(n - 1)) = s x` for every `k`. -/
theorem periodic_pow_mul_eq {R : Type*} [CommRing R] {s x : R} {n : ℕ}
    (h : s * x ^ n = s * x) (hn : 1 ≤ n) : ∀ k, s * x ^ (1 + k * (n - 1)) = s * x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have : 1 + (k + 1) * (n - 1) = (1 + k * (n - 1)) + (n - 1) := by ring
    rw [this, pow_add, ← mul_assoc, ih, mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, h]

/-- **`MP_11` ("is local") is TRUE for `P_151` (periodic).** DaRT-unrecorded. Fix `x`. At each prime
`𝔭` some `c ∉ 𝔭` has `c xⁿ = c x` (`n > 1`), so the ideal generated by all `c` with
`c x^{n_c} = c x` is the unit ideal; write `1 = ∑ fᵢ cᵢ` and take `m = 1 + ∏ (n_{cᵢ} - 1)`: then
`cᵢ x^m = cᵢ x` for every `i` (`periodic_pow_mul_eq`), so `x^m = x`. -/
@[dart_metaproperty]
theorem MP_11_P_151 : MP_11 P_151 := by
  intro R _ _ H x
  set S : Set R := {s | ∃ n, 1 < n ∧ s * x ^ n = s * x}
  have hspan : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨n, hn, hxn⟩ := @H m hm.isPrime (algebraMap R (Localization.AtPrime m) x)
    rw [← map_pow] at hxn
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl _).mp hxn
    exact c.property (hle (Ideal.subset_span ⟨n, hn, hc⟩))
  have h1 : (1 : R) ∈ Ideal.span S := by rw [hspan]; trivial
  obtain ⟨k, f, g, hsum⟩ := Submodule.mem_span_set'.mp h1
  choose n hn hg using fun i => (g i).property
  refine ⟨1 + ∏ i, (n i - 1), ?_, ?_⟩
  · have : 0 < ∏ i, (n i - 1) := Finset.prod_pos fun i _ => by have := hn i; omega
    omega
  · have key : ∀ i, (g i : R) * x ^ (1 + ∏ j, (n j - 1)) = g i * x := by
      intro i
      obtain ⟨q, hq⟩ : (n i - 1) ∣ ∏ j, (n j - 1) := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rw [hq, mul_comm (n i - 1) q]
      exact periodic_pow_mul_eq (hg i) (by have := hn i; omega) q
    calc x ^ (1 + ∏ j, (n j - 1)) = (∑ i, f i • (g i : R)) * x ^ (1 + ∏ j, (n j - 1)) := by
          rw [hsum, one_mul]
      _ = (∑ i, f i • (g i : R)) * x := by
          simp only [Finset.sum_mul, smul_eq_mul, mul_assoc, key]
      _ = x := by rw [hsum, one_mul]

/-- **`MP_13` (adic completion) is TRUE for `P_151` (periodic).** DaRT-unrecorded. In a periodic
ring `x = x^n = x^(n-1) · x` with `n ≥ 2`, so every two-sided ideal is idempotent and the `I`-adic
completion is just `R ⧸ I` (`MP_13_of_MP_4_of_mul_self`); quotients of periodic rings are
periodic (`MP_4_P_151`). -/
@[dart_metaproperty]
theorem MP_13_P_151 : MP_13 P_151 := by
  refine DartLean.MP_13_of_MP_4_of_mul_self MP_4_P_151 fun {R} _ hP I _ _ => ?_
  refine le_antisymm Ideal.mul_le_right fun x hx => ?_
  obtain ⟨n, hn, hxn⟩ := hP x
  rw [← hxn, show n = (n - 1) + 1 by omega, pow_succ]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ hx _ (by omega)) hx

end DartLean
