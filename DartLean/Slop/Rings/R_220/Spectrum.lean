module

public import DartLean.Slop.Rings.R_220.Def
public import DartLean.Slop.Dimension.UltrafilterOrdChain
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace DartLean

namespace R_220

open Filter

/-! # Ultrafilter primes of the necklace ring

Index the ghost coordinates by the odd primes `q` (`χ q = ψ_q`) and fix a free ultrafilter `𝒰` on
them. An element `ofPrimes β`, with coefficient `β q` at each prime `q` and `0` elsewhere, has
`χ q (ofPrimes β) = q · β q`, so ghost coordinates at the primes can be prescribed freely.

* The `2`-adic orders of the `χ q x` give `UOrd.Data` (`twoAdicData`), so `UOrd.ordIdeal` produces
  primes `{x | ord₂ χ_q x dominates every multiple of g q, 𝒰-almost everywhere}`. Growth rates
  `q ↦ q^k` give an infinite chain, hence infinite Krull dimension.
* `Qbot = {x | χ_q x = 0 a.e.}` and `Qtop = {x | 2 ∣ χ_q x a.e.}` are primes, and no prime lies
  directly above `Qbot` below `Qtop` (`exists_between_Qbot`): there is no finite saturated chain
  from `Qbot` to `Qtop`, so `R_220` is not catenary.
-/

/-- The odd primes. -/
abbrev OddPrime : Type := {q : ℕ // q.Prime ∧ q ≠ 2}

instance : Infinite OddPrime := by
  have h : {q : ℕ | q.Prime ∧ q ≠ 2} = {q | q.Prime} \ {2} := by ext; simp
  have hinf : ({q : ℕ | q.Prime ∧ q ≠ 2}).Infinite := by
    rw [h]; exact Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
  exact hinf.to_subtype

/-- The ghost coordinate at `n`, for any `n : ℕ` (`n = 0` is read as `1`). -/
noncomputable def χ' (n : ℕ) : R_220 →+* ℤ := ψ (Nat.toPNat' n)

/-- The ghost coordinate at an odd prime. -/
noncomputable def χ (q : OddPrime) : R_220 →+* ℤ := χ' q.val

/-- The free ultrafilter on the odd primes. -/
noncomputable abbrev 𝒰 : Ultrafilter OddPrime := hyperfilter OddPrime

theorem eventually_le (m : ℕ) : {q : OddPrime | m ≤ q.val} ∈ 𝒰 := by
  have : {q : OddPrime | q.val < m}.Finite :=
    (Set.finite_lt_nat m).preimage (fun a _ b _ h ↦ Subtype.ext h)
  have h := this.compl_mem_hyperfilter
  refine Filter.mem_of_superset h fun q hq ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hq
  exact hq

/-- An element with coefficient `β q` at each prime `q` and `0` elsewhere. -/
def ofPrimes (β : ℕ → ℤ) : R_220 := fun m ↦ if (m : ℕ).Prime then β m else 0

theorem χ_ofPrimes (β : ℕ → ℤ) (q : OddPrime) : χ q (ofPrimes β) = q.val * β q.val := by
  have hq := q.property.1
  have hc : ((Nat.toPNat' q.val : ℕ+) : ℕ) = q.val := by simp [Nat.toPNat'_coe, hq.pos]
  rw [χ, χ', ψ_apply, ghost_apply, hc, hq.divisors,
    Finset.sum_pair (Ne.symm hq.one_lt.ne')]
  have h1 : coeff (ofPrimes β) 1 = 0 := by
    simp only [coeff, Nat.one_pos, ↓reduceDIte]
    change (if (1 : ℕ).Prime then β 1 else 0) = 0
    simp [Nat.not_prime_one]
  have hq' : coeff (ofPrimes β) q.val = β q.val := by
    simp only [coeff, hq.pos, ↓reduceDIte]
    change (if q.val.Prime then β q.val else 0) = β q.val
    simp [hq]
  rw [h1, hq']
  ring

theorem odd_of_oddPrime (q : OddPrime) : ¬ (2 : ℤ) ∣ (q.val : ℤ) := by
  intro h
  have : 2 ∣ q.val := by exact_mod_cast h
  exact q.property.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two q.property.1).mp this).symm

/-- `2`-adic cancellation in `ℤ`. -/
theorem two_pow_cancel {A B : ℕ} {a b : ℤ} (h : (2 : ℤ) ^ (A + B) ∣ a * b)
    (ha : ¬ (2 : ℤ) ^ B ∣ a) : (2 : ℤ) ^ A ∣ b := by
  by_cases hb : b = 0
  · rw [hb]; exact dvd_zero _
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ dvd_zero _)
  have e : ∀ n : ℕ, (2 : ℤ) ^ n = ((2 : ℕ) : ℤ) ^ n := fun n ↦ by norm_num
  rw [e, padicValInt_dvd_iff] at h ha ⊢
  rw [padicValInt.mul ha0 hb] at h
  simp only [ha0, hb, mul_eq_zero, or_self, false_or] at h ha ⊢
  omega

/-- The `2`-adic filtrations of the ghost coordinates at the odd primes. -/
noncomputable def twoAdicData : UOrd.Data R_220 OddPrime where
  𝒰 := 𝒰
  S q N := {x | (2 : ℤ) ^ N ∣ χ q x}
  zero_mem _ _ := by simp
  add_mem _ _ x y hx hy := by simp only [Set.mem_ofPred_eq, map_add] at *; exact dvd_add hx hy
  mul_mem _ a b x y hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, pow_add] at *; exact mul_dvd_mul hx hy
  antitone _ a b hab x hx := (pow_dvd_pow 2 hab).trans hx
  cancel _ a b x y hxy hx := by
    simp only [Set.mem_ofPred_eq, map_mul] at *; exact two_pow_cancel hxy hx
  one_notMem _ := by simp only [Set.mem_ofPred_eq, map_one, pow_one]; norm_num
  bdd _ := Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ by simp

theorem mem_S {q : OddPrime} {N : ℕ} {x : R_220} :
    x ∈ twoAdicData.S q N ↔ (2 : ℤ) ^ N ∣ χ q x := Iff.rfl

theorem mem_ordIdeal_iff {g : OddPrime → ℕ} {x : R_220} :
    x ∈ UOrd.ordIdeal twoAdicData g ↔ ∀ m : ℕ, {q | (2 : ℤ) ^ (m * g q) ∣ χ q x} ∈ 𝒰 := Iff.rfl

/-! ### Infinite Krull dimension -/

/-- `ofPrimes (q ↦ 2^{q^{k+1}})` separates the growth rates `q^k` and `q^{k+1}`. -/
theorem ordChain_sep (k : ℕ) : ∃ x : R_220,
    x ∈ UOrd.ordIdeal twoAdicData (fun q ↦ q.val ^ k) ∧
      x ∉ UOrd.ordIdeal twoAdicData (fun q ↦ q.val ^ (k + 1)) := by
  refine ⟨ofPrimes fun m ↦ 2 ^ (m ^ (k + 1)), fun m ↦ ?_, fun h ↦ ?_⟩
  · refine Filter.mem_of_superset (eventually_le m) fun q hq ↦ ?_
    simp only [Set.mem_ofPred_eq] at hq
    change (2 : ℤ) ^ _ ∣ χ q _
    rw [χ_ofPrimes]
    refine Dvd.dvd.mul_left (pow_dvd_pow 2 ?_) _
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hq
  · have h2 := h 2
    have hempty : {q : OddPrime | (2 : ℤ) ^ (2 * q.val ^ (k + 1)) ∣
        χ q (ofPrimes fun m ↦ 2 ^ (m ^ (k + 1)))} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, χ_ofPrimes]
      intro hd
      rw [two_mul, pow_add, mul_comm ((q.val : ℕ) : ℤ)] at hd
      have hq1 : (2 : ℤ) ^ (q.val ^ (k + 1)) ∣ q.val :=
        (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp hd
      exact odd_of_oddPrime q ((dvd_pow_self 2 (pow_ne_zero _ q.property.1.ne_zero)).trans hq1)
    exact Filter.empty_notMem (𝒰 : Filter OddPrime) (hempty ▸ h2)

/-! ### Ultrafilter kernels: `Qbot` and `Qtop` -/

/-- `{x | χ_q x ∈ J for 𝒰-almost every q}`, for an ideal `J` of `ℤ`. -/
def ultraKer (J : Ideal ℤ) : Ideal R_220 where
  carrier := {x | {q | χ q x ∈ J} ∈ 𝒰}
  zero_mem' := Filter.mem_of_superset Filter.univ_mem fun _ _ ↦ by simp
  add_mem' hx hy := Filter.mem_of_superset (Filter.inter_mem hx hy) fun _ h ↦ by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact J.add_mem h.1 h.2
  smul_mem' c x hx := Filter.mem_of_superset hx fun _ h ↦ by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *; exact J.mul_mem_left _ h

theorem mem_ultraKer {J : Ideal ℤ} {x : R_220} : x ∈ ultraKer J ↔ {q | χ q x ∈ J} ∈ 𝒰 := Iff.rfl

theorem ultraKer_isPrime {J : Ideal ℤ} (hJ : J.IsPrime) : (ultraKer J).IsPrime := by
  refine ⟨fun h ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 : (1 : R_220) ∈ ultraKer J := h ▸ Submodule.mem_top
    have : {q : OddPrime | χ q 1 ∈ J} = ∅ := by
      ext q; simp [map_one, (Ideal.ne_top_iff_one J).mp hJ.ne_top]
    exact Filter.empty_notMem (𝒰 : Filter OddPrime) (this ▸ h1)
  · have : {q | χ q x ∈ J} ∪ {q | χ q y ∈ J} ∈ 𝒰 :=
      Filter.mem_of_superset hxy fun q h ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at h
        exact hJ.mem_or_mem h
    exact (Ultrafilter.union_mem_iff).mp this

/-- `Qbot = {x | χ_q x = 0, 𝒰-a.e.}`. -/
noncomputable def Qbot : Ideal R_220 := ultraKer ⊥
/-- `Qtop = {x | 2 ∣ χ_q x, 𝒰-a.e.}`. -/
noncomputable def Qtop : Ideal R_220 := ultraKer (Ideal.span {2})

instance : Qbot.IsPrime := ultraKer_isPrime Ideal.isPrime_bot

instance : Qtop.IsPrime :=
  ultraKer_isPrime ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two)

theorem mem_Qbot {x : R_220} : x ∈ Qbot ↔ {q | χ q x = 0} ∈ 𝒰 := by
  simp [Qbot, mem_ultraKer]

theorem mem_Qtop {x : R_220} : x ∈ Qtop ↔ {q | (2 : ℤ) ∣ χ q x} ∈ 𝒰 := by
  simp [Qtop, mem_ultraKer, Ideal.mem_span_singleton]

theorem Qbot_le_ordIdeal (g : OddPrime → ℕ) : Qbot ≤ UOrd.ordIdeal twoAdicData g :=
  fun _ hx m ↦ Filter.mem_of_superset (mem_Qbot.mp hx) fun q hq ↦ by
    simp only [Set.mem_ofPred_eq] at hq ⊢; rw [mem_S, hq]; exact dvd_zero _

theorem ordIdeal_le_Qtop {g : OddPrime → ℕ} (hg : ∀ q, 1 ≤ g q) :
    UOrd.ordIdeal twoAdicData g ≤ Qtop := fun _ hx ↦
  mem_Qtop.mpr (Filter.mem_of_superset (hx 1) fun q hq ↦ by
    have hq' : (2 : ℤ) ^ (1 * g q) ∣ χ q _ := hq
    rw [one_mul] at hq'
    exact (dvd_pow_self 2 (by have := hg q; omega)).trans hq')

/-- `ofPrimes (q ↦ 2^{M q})` lies in `ordIdeal g` when `M` eventually dominates every multiple of
`g`, and it is never in `Qbot`. -/
theorem ofPrimes_mem_ordIdeal {g : OddPrime → ℕ} {M : ℕ → ℕ}
    (h : ∀ m : ℕ, {q : OddPrime | m * g q ≤ M q.val} ∈ 𝒰) :
    ofPrimes (fun n ↦ 2 ^ M n) ∈ UOrd.ordIdeal twoAdicData g ∧
      ofPrimes (fun n ↦ 2 ^ M n) ∉ Qbot := by
  refine ⟨fun m ↦ Filter.mem_of_superset (h m) fun q hq ↦ ?_, fun h0 ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hq
    change (2 : ℤ) ^ _ ∣ χ q _
    rw [χ_ofPrimes]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 hq) _
  · have : {q : OddPrime | χ q (ofPrimes fun n ↦ 2 ^ M n) = 0} = ∅ := by
      ext q
      simp [χ_ofPrimes, q.property.1.ne_zero]
    exact Filter.empty_notMem (𝒰 : Filter OddPrime) (this ▸ mem_Qbot.mp h0)

/-! ### No prime directly above `Qbot` -/

/-- `ord₂ (χ'_n x)`. -/
noncomputable def v (n : ℕ) (x : R_220) : ℕ := padicValInt 2 (χ' n x)

theorem two_pow_v_dvd (n : ℕ) (x : R_220) : (2 : ℤ) ^ v n x ∣ χ' n x := by
  have := padicValInt_dvd (p := 2) (χ' n x)
  simpa [v] using this

theorem not_two_dvd_div {n : ℕ} {x : R_220} (hx : χ' n x ≠ 0) :
    ¬ (2 : ℤ) ∣ χ' n x / 2 ^ v n x := by
  rintro ⟨c, hc⟩
  have h : (2 : ℤ) ^ (v n x + 1) ∣ χ' n x := by
    refine ⟨c, ?_⟩
    rw [← Int.ediv_mul_cancel (two_pow_v_dvd n x), hc, pow_succ]; ring
  have e : (2 : ℤ) ^ (v n x + 1) = ((2 : ℕ) : ℤ) ^ (v n x + 1) := by norm_num
  rw [e, padicValInt_dvd_iff] at h
  simp only [hx, false_or] at h
  exact absurd h (by simp [v])

/-- **Divisibility transfer.** If `P` is a prime between `Qbot` and `Qtop`, `x ∈ P` has
`χ_q x ≠ 0` a.e., and `2^{ord₂ χ_q x} ∣ χ_q y` a.e., then `y ∈ P`. With `X = χ_q x`,
`Y = χ_q y`, `v = ord₂ X`: `B = ofPrimes (X / 2^v)` and `A = ofPrimes (Y / 2^v)` satisfy
`B y − A x ∈ Qbot ⊆ P`, while `χ_q B = q · X / 2^v` is odd, so `B ∉ Qtop ⊇ P`. -/
theorem mem_of_dvd {P : Ideal R_220} [hP : P.IsPrime] (hbot : Qbot ≤ P) (htop : P ≤ Qtop)
    {x y : R_220} (hx : x ∈ P) (hx0 : {q : OddPrime | χ q x ≠ 0} ∈ 𝒰)
    (hy : {q : OddPrime | (2 : ℤ) ^ v q.val x ∣ χ q y} ∈ 𝒰) : y ∈ P := by
  set B := ofPrimes fun n ↦ χ' n x / 2 ^ v n x
  set A := ofPrimes fun n ↦ χ' n y / 2 ^ v n x
  have hdiff : B * y - A * x ∈ P := hbot <| mem_Qbot.mpr <|
    Filter.mem_of_superset hy fun q hq ↦ by
      simp only [Set.mem_ofPred_eq] at hq ⊢
      rw [map_sub, map_mul, map_mul, χ_ofPrimes, χ_ofPrimes]
      change (q.val : ℤ) * (χ' q.val x / 2 ^ v q.val x) * χ' q.val y -
        (q.val : ℤ) * (χ' q.val y / 2 ^ v q.val x) * χ' q.val x = 0
      have h2 : (2 : ℤ) ^ v q.val x ≠ 0 := pow_ne_zero _ two_ne_zero
      obtain ⟨X', hX'⟩ := two_pow_v_dvd q.val x
      obtain ⟨Y', hY'⟩ : (2 : ℤ) ^ v q.val x ∣ χ' q.val y := hq
      rw [hX', hY', Int.mul_ediv_cancel_left _ h2, Int.mul_ediv_cancel_left _ h2]
      ring
  have hB : B ∉ P := fun hB ↦ by
    have := mem_Qtop.mp (htop hB)
    have hempty : {q : OddPrime | (2 : ℤ) ∣ χ q B} ∩ {q | χ q x ≠ 0} = ∅ := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, B, χ_ofPrimes]
      intro h2 hx0
      rcases Int.prime_two.dvd_or_dvd h2 with h | h
      · exact odd_of_oddPrime q h
      · exact not_two_dvd_div hx0 h
    exact Filter.empty_notMem (𝒰 : Filter OddPrime) (hempty ▸ Filter.inter_mem this hx0)
  have hBy : B * y ∈ P := by
    have := P.add_mem hdiff (P.mul_mem_left A hx)
    rwa [sub_add_cancel] at this
  exact (hP.mem_or_mem hBy).resolve_left hB

/-- **No prime of `R_220` lies directly above `Qbot` inside `[Qbot, Qtop]`.** -/
theorem exists_between_Qbot {P : Ideal R_220} [hP : P.IsPrime] (hlt : Qbot < P)
    (htop : P ≤ Qtop) : ∃ P' : Ideal R_220, P'.IsPrime ∧ Qbot < P' ∧ P' < P := by
  obtain ⟨x, hxP, hxQ⟩ := IsConcreteLE.exists_of_lt hlt
  have hx0 : {q : OddPrime | χ q x ≠ 0} ∈ 𝒰 := by
    have := Ultrafilter.compl_mem_iff_notMem.mpr (fun h ↦ hxQ (mem_Qbot.mpr h))
    simpa [Set.compl_def] using this
  by_cases hbdd : ∃ K : ℕ, {q : OddPrime | v q.val x ≤ K} ∈ 𝒰
  · -- bounded order: `2 ∈ P`, and `P' = {ord₂ → ∞}` sits strictly between
    obtain ⟨K, hK⟩ := hbdd
    have h2K : (2 : R_220) ^ K ∈ P := mem_of_dvd (hlt.le) htop hxP hx0 <|
      Filter.mem_of_superset hK fun q hq ↦ by
        simp only [Set.mem_ofPred_eq, map_pow, map_ofNat] at hq ⊢
        exact pow_dvd_pow 2 hq
    have h2 : (2 : R_220) ∈ P := hP.mem_of_pow_mem K h2K
    refine ⟨UOrd.ordIdeal twoAdicData fun _ ↦ 1,
      UOrd.ordIdeal_isPrime twoAdicData fun _ ↦ le_rfl, ?_, ?_⟩
    · obtain ⟨hw, hw0⟩ := ofPrimes_mem_ordIdeal (g := fun _ ↦ 1) (M := id) fun m ↦
        Filter.mem_of_superset (eventually_le m) fun q hq ↦ by simpa using hq
      exact lt_of_le_of_ne (Qbot_le_ordIdeal _) fun h ↦ hw0 (h ▸ hw)
    · refine lt_of_le_of_ne (fun y hy ↦ mem_of_dvd hlt.le htop hxP hx0 ?_) fun h ↦ ?_
      · refine Filter.mem_of_superset (Filter.inter_mem (hy K) hK) fun q hq ↦ ?_
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mul_one] at hq ⊢
        exact (pow_dvd_pow 2 hq.2).trans hq.1
      · have h2' : (2 : R_220) ∈ UOrd.ordIdeal twoAdicData fun _ ↦ 1 := h ▸ h2
        have : {q : OddPrime | (2 : ℤ) ^ (2 * 1) ∣ χ q 2} = ∅ := by
          ext q; simp only [map_ofNat, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          norm_num
        exact Filter.empty_notMem (𝒰 : Filter OddPrime) (this ▸ h2' 2)
  · -- unbounded order: `P' = {ord₂ ≫ ord₂ x}` sits strictly between
    push Not at hbdd
    have hgt : ∀ K : ℕ, {q : OddPrime | K < v q.val x} ∈ 𝒰 := fun K ↦ by
      have := Ultrafilter.compl_mem_iff_notMem.mpr (hbdd K)
      simpa [Set.compl_def] using this
    set N : OddPrime → ℕ := fun q ↦ max 1 (v q.val x)
    refine ⟨UOrd.ordIdeal twoAdicData N,
      UOrd.ordIdeal_isPrime twoAdicData fun _ ↦ le_max_left _ _, ?_, ?_⟩
    · obtain ⟨hw, hw0⟩ := ofPrimes_mem_ordIdeal (g := N)
        (M := fun n ↦ max 1 (v n x) * max 1 (v n x)) fun m ↦
          Filter.mem_of_superset (hgt m) fun q hq ↦ by
            simp only [Set.mem_ofPred_eq, N] at hq ⊢
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ (by omega)
      exact lt_of_le_of_ne (Qbot_le_ordIdeal _) fun h ↦ hw0 (h ▸ hw)
    · refine lt_of_le_of_ne (fun y hy ↦ mem_of_dvd hlt.le htop hxP hx0 ?_) fun h ↦ ?_
      · refine Filter.mem_of_superset (hy 1) fun q hq ↦ ?_
        simp only [Set.mem_ofPred_eq, one_mul, N] at hq ⊢
        exact (pow_dvd_pow 2 (le_max_right _ _)).trans hq
      · have hx' : x ∈ UOrd.ordIdeal twoAdicData N := h ▸ hxP
        have hempty : {q : OddPrime | (2 : ℤ) ^ (2 * N q) ∣ χ q x} ∩
            ({q | χ q x ≠ 0} ∩ {q | 0 < v q.val x}) = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and, N]
          intro hd hne hpos
          have e : (2 : ℤ) ^ (2 * max 1 (v q.val x)) =
              ((2 : ℕ) : ℤ) ^ (2 * max 1 (v q.val x)) := by norm_num
          rw [e, padicValInt_dvd_iff] at hd
          simp only [hne, false_or] at hd
          change 2 * max 1 (v q.val x) ≤ v q.val x at hd
          omega
        exact Filter.empty_notMem (𝒰 : Filter OddPrime)
          (hempty ▸ Filter.inter_mem (hx' 2) (Filter.inter_mem hx0 (hgt 0)))

theorem Qbot_lt_Qtop : Qbot < Qtop := by
  refine lt_of_le_of_ne (fun x hx ↦ mem_Qtop.mpr (Filter.mem_of_superset (mem_Qbot.mp hx)
    fun q hq ↦ by simp only [Set.mem_ofPred_eq] at hq ⊢; rw [hq]; exact dvd_zero _)) fun h ↦ ?_
  have h2 : (2 : R_220) ∈ Qtop := mem_Qtop.mpr (Filter.mem_of_superset Filter.univ_mem
    fun q _ ↦ by simp only [Set.mem_ofPred_eq]; rw [map_ofNat])
  rw [← h] at h2
  have : {q : OddPrime | χ q 2 = 0} = ∅ := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; rw [map_ofNat]
    norm_num
  exact Filter.empty_notMem (𝒰 : Filter OddPrime) (this ▸ mem_Qbot.mp h2)

end R_220

end DartLean
