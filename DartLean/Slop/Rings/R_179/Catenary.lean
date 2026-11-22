module

public import DartLean.Slop.Rings.R_179.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
# `R_179 = ∏_{n ≥ 1} ℤ/2ⁿ` is not catenary

Fix an ultrafilter `U` on `ℕ`.  For `g : ℕ → ℕ` with `g ≥ 1` and `k · g(i) ≤ i + 1` `U`-almost
everywhere for every standard `k` ("`g` is infinitesimal against the length `i + 1`"), the set

  `P U g = {a | ∀ k, ∀ᶠ i in U, 2^(k g(i)) ∣ aᵢ}`

is a prime ideal (`P_isPrime`): the valuations of `a ∉ P` and `b ∉ P` are below `k g` and
`k' g`, so that of `ab` is below `(k + k') g`.  In nonstandard language, this is the prime `P(D_g)`.

**No upper cover below `P U g`** (`exists_prime_between`): if `Q` is a prime containing every
`U`-a.e.-vanishing element and `Q < P U g`, pick `c ∈ P U g ∖ Q` with valuation `w` and put
`m = ⌊√(g w)⌋`; then `Q < P U m < P U g`.  (Elements of `Q` must have valuation `> k m` for every
`k`, otherwise they would divide `c` almost everywhere.)

Taking `U` nonprincipal, `h(i) = ⌊√i⌋` and `g(i) = ⌊√⌊√i⌋⌋`, we get primes `P U h < P U g`
with no saturated chain between them (the penultimate term would have no cover), so
`IsCatenaryOrder (PrimeSpectrum R_179)` fails already in its existence conjunct.
-/

namespace DartLean

namespace R_179

open Filter

/-- Divisibility by a power of `2` in `ℤ/2ⁿ` is detected on natural-number representatives, as
long as the exponent is at most `n`. -/
theorem two_pow_dvd_natCast_iff {n M : ℕ} (hM : M ≤ n) (x : ℕ) :
    (2 : ZMod (2 ^ n)) ^ M ∣ (x : ZMod (2 ^ n)) ↔ 2 ^ M ∣ x := by
  constructor
  · rintro ⟨r, hr⟩
    have h1 : ((x : ℕ) : ZMod (2 ^ n)) = ((2 ^ M * r.val : ℕ) : ZMod (2 ^ n)) := by
      rw [hr]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have h2 : x ≡ 2 ^ M * r.val [MOD 2 ^ M] := h1.of_dvd (Nat.pow_dvd_pow 2 hM)
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  · rintro ⟨q, rfl⟩
    exact ⟨q, by push_cast; ring⟩

theorem two_pow_dvd_iff {n M : ℕ} (hM : M ≤ n) (a : ZMod (2 ^ n)) :
    (2 : ZMod (2 ^ n)) ^ M ∣ a ↔ 2 ^ M ∣ a.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact two_pow_dvd_natCast_iff hM _

theorem not_two_pow_dvd_mul {x y m m' : ℕ} (hx : ¬ 2 ^ m ∣ x) (hy : ¬ 2 ^ m' ∣ y) :
    ¬ 2 ^ (m + m') ∣ x * y := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hx0] at hx
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hy0] at hy
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hx0 hy0),
    Nat.factorization_mul hx0 hy0, Finsupp.add_apply]
  omega

/-- In `ℤ/2ⁿ`: if `2^M ∤ a` and `2^M ∣ c` (with `M ≤ n`), then `a ∣ c`. -/
theorem dvd_of_two_pow {n M : ℕ} (hM : M ≤ n) {a c : ZMod (2 ^ n)}
    (ha : ¬ (2 : ZMod (2 ^ n)) ^ M ∣ a) (hc : (2 : ZMod (2 ^ n)) ^ M ∣ c) : a ∣ c := by
  rw [two_pow_dvd_iff hM] at ha
  set x := a.val with hxdef
  have hx0 : x ≠ 0 := by intro h; rw [h] at ha; exact ha (dvd_zero _)
  set s := x.factorization 2 with hs
  have hsM : s < M := by
    by_contra h
    exact ha ((Nat.pow_dvd_pow 2 (not_lt.mp h)).trans (Nat.ordProj_dvd x 2))
  set u := x / 2 ^ s with hu
  have hcop : Nat.Coprime u (2 ^ n) :=
    (Nat.coprime_ordCompl Nat.prime_two hx0).symm.pow_right n
  have hax : a = (2 : ZMod (2 ^ n)) ^ s * (u : ZMod (2 ^ n)) := by
    have hxe : x = 2 ^ s * u := (Nat.ordProj_mul_ordCompl_eq_self x 2).symm
    have h1 : a = ((x : ℕ) : ZMod (2 ^ n)) := (ZMod.natCast_zmod_val a).symm
    rw [h1]
    conv_lhs => rw [hxe]
    push_cast
    rfl
  obtain ⟨r, rfl⟩ := hc
  let v := ZMod.unitOfCoprime u hcop
  refine ⟨((v⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) * 2 ^ (M - s) * r, ?_⟩
  have hv : (u : ZMod (2 ^ n)) * ((v⁻¹ : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 1 := by
    rw [← ZMod.coe_unitOfCoprime u hcop, Units.mul_inv]
  have h2 : (2 : ZMod (2 ^ n)) ^ M = 2 ^ s * 2 ^ (M - s) := by
    rw [← pow_add]; congr 1; omega
  rw [hax, h2]
  linear_combination (-(2 ^ s * 2 ^ (M - s) * r : ZMod (2 ^ n))) * hv

variable (U : Ultrafilter ℕ)

/-- The ideal `{a | ∀ k, ∀ᶠ i in U, 2^(k g(i)) ∣ aᵢ}`. -/
def P (g : ℕ → ℕ) : Ideal R_179 where
  carrier := {a | ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), (2 : ZMod (2 ^ (i + 1))) ^ (k * g i) ∣ a i}
  add_mem' {a b} ha hb k := ((ha k).and (hb k)).mono fun i h => by
    change _ ∣ a i + b i
    exact dvd_add h.1 h.2
  zero_mem' k := Eventually.of_forall fun i => dvd_zero _
  smul_mem' c a ha k := (ha k).mono fun i h => by
    change _ ∣ c i * a i
    exact Dvd.dvd.mul_left h (c i)

theorem mem_P {g : ℕ → ℕ} {a : R_179} :
    a ∈ P U g ↔ ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), (2 : ZMod (2 ^ (i + 1))) ^ (k * g i) ∣ a i :=
  Iff.rfl

/-- The witness `(2^(m i))ᵢ`. -/
def pw (m : ℕ → ℕ) : R_179 := fun i => (2 : ZMod (2 ^ (i + 1))) ^ m i

theorem pw_notMem {m : ℕ → ℕ} (h1 : ∀ᶠ i in (U : Filter ℕ), 1 ≤ m i)
    (hb : ∀ᶠ i in (U : Filter ℕ), 2 * m i ≤ i + 1) : pw m ∉ P U m := by
  intro h
  obtain ⟨i, hd, h1i, hbi⟩ := ((h 2).and (h1.and hb)).exists
  have hd' : (2 : ZMod (2 ^ (i + 1))) ^ (2 * m i) ∣ ((2 ^ m i : ℕ) : ZMod (2 ^ (i + 1))) := by
    push_cast; exact hd
  rw [two_pow_dvd_natCast_iff hbi, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at hd'
  omega

theorem P_isPrime {g : ℕ → ℕ} (h1 : ∀ᶠ i in (U : Filter ℕ), 1 ≤ g i)
    (hb : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * g i ≤ i + 1) : (P U g).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    intro h
    obtain ⟨i, hd, hg, hgb⟩ := ((h 1).and (h1.and (hb 1))).exists
    rw [one_mul] at hd hgb
    have hd' : (2 : ZMod (2 ^ (i + 1))) ^ g i ∣ ((1 : ℕ) : ZMod (2 ^ (i + 1))) := by
      push_cast; exact hd
    rw [two_pow_dvd_natCast_iff hgb] at hd'
    have := Nat.le_of_dvd one_pos hd'
    have := Nat.one_lt_two_pow (n := g i) (by omega)
    omega
  · intro a b hab
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨ha, hb'⟩ := hcon
    rw [mem_P] at ha hb' hab
    obtain ⟨k, hk⟩ := not_forall.mp ha
    obtain ⟨k', hk'⟩ := not_forall.mp hb'
    rw [← Ultrafilter.eventually_not] at hk hk'
    obtain ⟨i, hd, hka, hkb, hbd⟩ :=
      ((hab (k + k')).and (hk.and (hk'.and (hb (k + k'))))).exists
    have hle1 : k * g i ≤ i + 1 := le_trans (by nlinarith) hbd
    have hle2 : k' * g i ≤ i + 1 := le_trans (by nlinarith) hbd
    rw [two_pow_dvd_iff hle1] at hka
    rw [two_pow_dvd_iff hle2] at hkb
    have hab' : (a * b) i = (((a i).val * (b i).val : ℕ) : ZMod (2 ^ (i + 1))) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rfl
    rw [hab', two_pow_dvd_natCast_iff hbd, add_mul] at hd
    exact not_two_pow_dvd_mul hka hkb hd

/-- **No prime strictly below `P U g` (and above the `U`-null elements) is covered by it.** -/
theorem exists_prime_between {g : ℕ → ℕ} (h1 : ∀ᶠ i in (U : Filter ℕ), 1 ≤ g i)
    (hb : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * g i ≤ i + 1) (Q : Ideal R_179)
    (hQU : ∀ a : R_179, (∀ᶠ i in (U : Filter ℕ), a i = 0) → a ∈ Q) (hlt : Q < P U g) :
    ∃ Q' : Ideal R_179, Q'.IsPrime ∧ Q < Q' ∧ Q' < P U g := by
  classical
  obtain ⟨c, hcP, hcQ⟩ := IsConcreteLE.exists_of_lt hlt
  let w : ℕ → ℕ := fun i => if (c i).val = 0 then i + 1 else (c i).val.factorization 2
  have W1 : ∀ i, (2 : ZMod (2 ^ (i + 1))) ^ w i ∣ c i := by
    intro i
    by_cases h0 : (c i).val = 0
    · rw [(ZMod.val_eq_zero (c i)).mp h0]; exact dvd_zero _
    · simp only [w, h0, ↓reduceIte]
      obtain ⟨q, hq⟩ := Nat.ordProj_dvd (c i).val 2
      refine ⟨(q : ZMod (2 ^ (i + 1))), ?_⟩
      conv_lhs => rw [← ZMod.natCast_zmod_val (c i), hq]
      push_cast
      rfl
  have W2 : ∀ i M, M ≤ i + 1 → (2 : ZMod (2 ^ (i + 1))) ^ M ∣ c i → M ≤ w i := by
    intro i M hM hd
    by_cases h0 : (c i).val = 0
    · simp only [w, h0, ↓reduceIte]; exact hM
    · simp only [w, h0, ↓reduceIte]
      rw [two_pow_dvd_iff hM, Nat.prime_two.pow_dvd_iff_le_factorization h0] at hd
      exact hd
  have W3 : ∀ i, w i ≤ i + 1 := by
    intro i
    by_cases h0 : (c i).val = 0
    · simp only [w, h0, ↓reduceIte, le_refl]
    · simp only [w, h0, ↓reduceIte]
      have h1 := Nat.ordProj_le 2 h0
      have h2 := ZMod.val_lt (c i)
      have h3 : 2 ^ (c i).val.factorization 2 < 2 ^ (i + 1) := lt_of_le_of_lt h1 h2
      exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h3).le
  have hw : ∀ K : ℕ, ∀ᶠ i in (U : Filter ℕ), K * g i ≤ w i := fun K =>
    ((hcP K).and (hb K)).mono fun i h => W2 i _ h.2 h.1
  let m : ℕ → ℕ := fun i => Nat.sqrt (g i * w i)
  have hmm : ∀ i, m i * m i ≤ g i * w i := fun i => Nat.sqrt_le _
  have hm_ge : ∀ᶠ i in (U : Filter ℕ), g i ≤ m i := (hw 1).mono fun i h => by
    rw [one_mul] at h
    exact Nat.le_sqrt.mpr (Nat.mul_le_mul_left _ h)
  have hm1 : ∀ᶠ i in (U : Filter ℕ), 1 ≤ m i := (h1.and hm_ge).mono fun i h => h.1.trans h.2
  have hmb : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * m i ≤ i + 1 := fun k =>
    (hb (k * k)).mono fun i h => by
      have hw3 := W3 i
      have hm := hmm i
      have : (k * m i) * (k * m i) ≤ (i + 1) * (i + 1) := by
        calc (k * m i) * (k * m i) = (k * k) * (m i * m i) := by ring
          _ ≤ (k * k) * (g i * w i) := Nat.mul_le_mul_left _ hm
          _ = (k * k * g i) * w i := by ring
          _ ≤ (i + 1) * (i + 1) := Nat.mul_le_mul h hw3
      exact Nat.mul_self_le_mul_self_iff.mp this
  have hkm_w : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * m i ≤ w i := fun k =>
    (hw (k * k)).mono fun i h => by
      have hm := hmm i
      have : (k * m i) * (k * m i) ≤ w i * w i := by
        calc (k * m i) * (k * m i) = (k * k) * (m i * m i) := by ring
          _ ≤ (k * k) * (g i * w i) := Nat.mul_le_mul_left _ hm
          _ = (k * k * g i) * w i := by ring
          _ ≤ w i * w i := Nat.mul_le_mul_right _ h
      exact Nat.mul_self_le_mul_self_iff.mp this
  have hkg_m : ∀ k : ℕ, ∀ᶠ i in (U : Filter ℕ), k * g i ≤ m i := fun k =>
    (hw (k * k)).mono fun i h => by
      refine Nat.le_sqrt.mpr ?_
      calc (k * g i) * (k * g i) = g i * (k * k * g i) := by ring
        _ ≤ g i * w i := Nat.mul_le_mul_left _ h
  have hPm := P_isPrime U hm1 hmb
  refine ⟨P U m, hPm, lt_of_le_of_ne ?_ ?_, lt_of_le_of_ne ?_ ?_⟩
  · intro a haQ k
    by_contra hne
    rw [← Ultrafilter.eventually_not] at hne
    let r : R_179 := fun i => if h : a i ∣ c i then h.choose else 0
    have hgood : ∀ᶠ i in (U : Filter ℕ), a i ∣ c i :=
      (hne.and ((hkm_w k).and (hmb k))).mono fun i h =>
        dvd_of_two_pow h.2.2 h.1 ((pow_dvd_pow 2 h.2.1).trans (W1 i))
    have hdiff : c - a * r ∈ Q := hQU _ (hgood.mono fun i hi => by
      change c i - a i * r i = 0
      simp only [r, hi, ↓reduceDIte]
      rw [← hi.choose_spec, sub_self])
    have hc : c = (c - a * r) + a * r := by ring
    exact hcQ (hc ▸ Q.add_mem hdiff (Q.mul_mem_right r haQ))
  · intro h
    apply hcQ
    rw [h, mem_P]
    exact fun k => (hkm_w k).mono fun i h => (pow_dvd_pow 2 h).trans (W1 i)
  · intro a ha k
    exact ((ha k).and hm_ge).mono fun i h =>
      (pow_dvd_pow 2 (Nat.mul_le_mul_left k h.2)).trans h.1
  · intro h
    apply pw_notMem U hm1 ((hmb 2).mono fun i h => h)
    rw [h, mem_P]
    exact fun k => (hkg_m k).mono fun i h => pow_dvd_pow 2 h

/-- **`R_179` is not catenary**: there is no saturated chain between the primes
`P U ⌊√i⌋ < P U ⌊√⌊√i⌋⌋` for a nonprincipal ultrafilter `U`. -/
theorem not_isCatenaryOrder : ¬ IsCatenaryOrder (PrimeSpectrum R_179) := by
  intro hcat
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
  have hPg := P_isPrime U h1g hbg
  let ph : PrimeSpectrum R_179 := ⟨P U h, hPh⟩
  let pg : PrimeSpectrum R_179 := ⟨P U g, hPg⟩
  have hle : ph ≤ pg := fun a ha k =>
    (ha k).mono fun i hi => (pow_dvd_pow 2 (Nat.mul_le_mul_left k (hgh i))).trans hi
  have hne : ph ≠ pg := by
    intro hpg
    have : P U h = P U g := congrArg PrimeSpectrum.asIdeal hpg
    apply pw_notMem U h1h ((hbh 2).mono fun i h => h)
    rw [this, mem_P]
    exact fun k => (hkg_h k).mono fun i h => pow_dvd_pow 2 h
  obtain ⟨s, hs0, hsl, hsc⟩ := hcat.1 ph pg hle
  have hlen : s.length ≠ 0 := by
    intro h0
    apply hne
    rw [← hs0, ← hsl]
    simp only [RelSeries.head, RelSeries.last]
    congr 1
    ext
    simp [h0]
  let j : Fin s.length := ⟨s.length - 1, by omega⟩
  have hcov := hsc j
  have hjs : j.succ = Fin.last s.length := by ext; simp [j]; omega
  rw [hjs] at hcov
  change s j.castSucc ⋖ s.last at hcov
  rw [hsl] at hcov
  have hhead : ph ≤ s j.castSucc := hs0 ▸ s.head_le _
  have hQU : ∀ a : R_179, (∀ᶠ i in (U : Filter ℕ), a i = 0) → a ∈ (s j.castSucc).asIdeal :=
    fun a ha => hhead (fun k => ha.mono fun i hi => by rw [hi]; exact dvd_zero _)
  obtain ⟨Q', hQ', hlt1, hlt2⟩ :=
    exists_prime_between U h1g hbg (s j.castSucc).asIdeal hQU hcov.lt
  exact hcov.2 (c := ⟨Q', hQ'⟩) hlt1 hlt2

end R_179

end DartLean
