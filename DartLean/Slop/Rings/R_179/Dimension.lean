module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Rings.R_179.Def
public import DartLean.Slop.Rings.R_179.Catenary
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_179 = 𝔠`** (DART `DIM_000003`): a countably infinite product of nontrivial finite
rings. -/
@[dart_ring_fact]
theorem R_179_card_eq : Cardinal.mk R_179 = Cardinal.continuum := by
  have hn : ∀ i : ℕ, NeZero (2 ^ (i + 1)) := fun i => ⟨by positivity⟩
  have hf : ∀ i : ℕ, Fact (1 < 2 ^ (i + 1)) := fun i =>
    ⟨Nat.one_lt_pow (by omega) (by norm_num)⟩
  exact mk_pi_eq_continuum (fun i : ℕ => ZMod (2 ^ (i + 1))) (fun i => by
    have := hn i
    exact (Cardinal.mk_le_aleph0).trans Cardinal.aleph0_le_continuum)

namespace R_179

open Filter

/-- **An infinite strictly increasing chain of primes in `R_179`.**  Start from the primes
`P U ⌊√i⌋ < P U ⌊√⌊√i⌋⌋` of `not_isCatenaryOrder` and insert, again and again, a prime strictly
between the current one and the top `P U ⌊√⌊√i⌋⌋` (`exists_prime_between`, which applies to every
ideal above the `U`-null elements). -/
theorem exists_strictMono_prime_chain : ∃ q : ℕ → PrimeSpectrum R_179, StrictMono q := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : ∀ p : ℕ → Prop, (∀ᶠ i in atTop, p i) → ∀ᶠ i in (U : Filter ℕ), p i :=
    fun p h => hyperfilter_le_cofinite (Nat.cofinite_eq_atTop ▸ h)
  let h : ℕ → ℕ := fun i => Nat.sqrt i
  let g : ℕ → ℕ := fun i => Nat.sqrt (Nat.sqrt i)
  have h1h : ∀ᶠ i in (U : Filter ℕ), 1 ≤ h i :=
    hU _ (eventually_atTop.mpr ⟨1, fun i hi => Nat.le_sqrt.mpr (by omega)⟩)
  have h1g : ∀ᶠ i in (U : Filter ℕ), 1 ≤ g i :=
    hU _ (eventually_atTop.mpr ⟨1, fun i hi =>
      Nat.le_sqrt.mpr (by have := Nat.le_sqrt.mpr (show 1 * 1 ≤ i by omega); omega)⟩)
  have hbh : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * h i ≤ i + 1 := fun k =>
    hU _ (eventually_atTop.mpr ⟨k * k, fun i hi => by
      have hk : k ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi
      have := Nat.sqrt_le i
      calc k * h i ≤ Nat.sqrt i * Nat.sqrt i := Nat.mul_le_mul_right _ hk
        _ ≤ i + 1 := by omega⟩)
  have hgh : ∀ i, g i ≤ h i := fun i => Nat.sqrt_le_self _
  have hbg : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * g i ≤ i + 1 := fun k =>
    (hbh k).mono fun i hi => (Nat.mul_le_mul_left k (hgh i)).trans hi
  have hkg_h : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * g i ≤ h i := fun k =>
    hU _ (eventually_atTop.mpr ⟨k * k * (k * k), fun i hi => by
      have hs : k * k ≤ Nat.sqrt i := Nat.le_sqrt.mpr hi
      have hk : k ≤ Nat.sqrt (Nat.sqrt i) := Nat.le_sqrt.mpr hs
      have := Nat.sqrt_le (Nat.sqrt i)
      calc k * g i ≤ Nat.sqrt (Nat.sqrt i) * Nat.sqrt (Nat.sqrt i) :=
            Nat.mul_le_mul_right _ hk
        _ ≤ h i := this⟩)
  have hPh := P_isPrime U h1h hbh
  have hle : P U h ≤ P U g := fun a ha k =>
    (ha k).mono fun i hi => (pow_dvd_pow 2 (Nat.mul_le_mul_left k (hgh i))).trans hi
  have hne : P U h ≠ P U g := by
    intro hpg
    apply pw_notMem U h1h ((hbh 2).mono fun i h => h)
    rw [hpg, mem_P]
    exact fun k => (hkg_h k).mono fun i h => pow_dvd_pow 2 h
  let C := {Q : Ideal R_179 // Q.IsPrime ∧ P U h ≤ Q ∧ Q < P U g}
  have hstep : ∀ c : C, ∃ c' : C, c.val < c'.val := by
    rintro ⟨Q, hQ, hhQ, hQg⟩
    have hQU : ∀ a : R_179, (∀ᶠ i in (U : Filter ℕ), a i = 0) → a ∈ Q :=
      fun a ha => hhQ (fun k => ha.mono fun i hi => by rw [hi]; exact dvd_zero _)
    obtain ⟨Q', hQ', h1, h2⟩ := exists_prime_between U h1g hbg Q hQU hQg
    exact ⟨⟨Q', hQ', hhQ.trans h1.le, h2⟩, h1⟩
  choose next hnext using hstep
  let c0 : C := ⟨P U h, hPh, le_rfl, lt_of_le_of_ne hle hne⟩
  let seq : ℕ → C := fun n => Nat.rec c0 (fun _ c => next c) n
  exact ⟨fun n => ⟨(seq n).val, (seq n).property.1⟩, strictMono_nat_of_lt_succ fun n =>
    (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (hnext (seq n))⟩

end R_179

/-- **`ringKrullDim R_179 = ⊤`** (`DIM_000001`): `∏_{n ≥ 1} ℤ/2ⁿ` has an infinite strictly
increasing chain of primes (`R_179.exists_strictMono_prime_chain`), built from the
ultrafilter growth-rate primes `P U g` of `Catenary.lean`. -/
@[dart_ring_fact]
theorem R_179_krullDim_eq : ringClassicalKrullDim R_179 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  obtain ⟨q, hq⟩ := R_179.exists_strictMono_prime_chain
  refine ENat.WithBot.eq_top_iff_forall_ge.mpr fun N => ?_
  exact Order.le_krullDim_iff.mpr
    ⟨LTSeries.mk N (fun i : Fin (N + 1) => q i) fun i j hij => hq (show (i : ℕ) < j from hij), rfl⟩

namespace R_179

/-- `R_179 ↠ ℤ/4 ↠ 𝔽₂`, through the coordinate `ℤ/(2²)`. -/
noncomputable def chi : R_179 →+* ZMod 2 :=
  (ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2)).comp
    (Pi.evalRingHom (fun i : ℕ => ZMod (2 ^ (i + 1))) 1)

theorem chi_apply (x : R_179) : chi x = ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num)
    (ZMod 2) (x 1) := rfl

/-- Half of an even residue mod `4`, as an element of `𝔽₂`. -/
def half (a : ZMod (2 ^ (1 + 1))) : ZMod 2 := ((a.val / 2 : ℕ) : ZMod 2)

theorem half_add : ∀ a b : ZMod (2 ^ (1 + 1)),
    ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) a = 0 →
    ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) b = 0 →
    half (a + b) = half a + half b := by decide

theorem half_mul : ∀ r a : ZMod (2 ^ (1 + 1)),
    ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) a = 0 →
    half (r * a) = ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) r * half a := by
  decide

theorem mul_two_of_even : ∀ a : ZMod (2 ^ (1 + 1)),
    ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) a = 0 → a * 2 = 0 := by decide

/-- The element `2` of the `ℤ/4` coordinate. -/
noncomputable def v : R_179 := Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 2

end R_179

open R_179 in
/-- **`DIM_000005` for `RING_000179`: weak global dimension `∞`.**  In the factor `ℤ/4`, the
element `2` is a loop at the maximal ideal `(2)`; placed in that coordinate it is a loop of
`R_179` at the kernel of `R_179 ↠ ℤ/4 ↠ 𝔽₂`. -/
@[dart_ring_fact]
theorem R_179_weakGlobalDim_eq : weakGlobalDim R_179 = ⊤ := by
  have hIv : ∀ a : R_179, chi a = 0 → a * v = 0 := by
    intro a ha
    funext i
    change a i * Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 2 i = 0
    rcases eq_or_ne i 1 with rfl | hi
    · rw [Pi.single_eq_same]; exact mul_two_of_even _ ha
    · rw [Pi.single_eq_of_ne hi, mul_zero]
  refine GlobalDimNonReduced.weakGlobalDim_eq_top_of_loop_char chi (fun k => ?_) (v := v) ?_ ?_
    hIv (fun a ha => by rw [mul_comm]; exact hIv a ha)
    { toFun := fun x => half (x.val 1)
      map_zero' := by decide
      map_add' := fun x y => half_add _ _ x.property y.property } ?_ ?_
  · refine ⟨fun i => (k.val : ZMod (2 ^ (i + 1))), ?_⟩
    rw [chi_apply]; revert k; decide
  · change ZMod.castHom (show 2 ∣ 2 ^ (1 + 1) by norm_num) (ZMod 2) (Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 2 1) = 0
    rw [Pi.single_eq_same]; decide
  · intro h
    have := congrFun h 1
    change Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 2 1 = 0 at this
    rw [Pi.single_eq_same] at this
    exact absurd this (by decide)
  · rintro r ⟨x, hx⟩
    exact half_mul (r 1) (x 1) hx
  · change half (Pi.single (M := fun i : ℕ => ZMod (2 ^ (i + 1))) 1 2 1) = 1
    rw [Pi.single_eq_same]; decide

/-- **`DIM_000004` for `RING_000179`: global dimension `∞`** (both sides, `R_179` being
commutative). -/
@[dart_ring_fact]
theorem R_179_globalDimension_eq : globalDimension.{0} R_179 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_179_weakGlobalDim_eq

end DartLean
