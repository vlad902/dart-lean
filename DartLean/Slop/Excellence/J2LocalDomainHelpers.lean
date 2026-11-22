module

public import DartLean.Slop.Excellence.J2ChainObstruction
public import DartLean.Slop.Excellence.UniversallyJapanese

@[expose] public section

/-! # Lemmas on J-2 local rings

Consequences of the witness-free NN obstruction `NotJ2.not_isJ2_of_chain_ne`.

* `J2LocalDomain.not_strictMono_of_isJ2`, `J2LocalDomain.exists_maximal_prime_of_isJ2`: the spectrum of a J-2
  ring satisfies ACC (NN at the union `U` of a strictly increasing chain of primes, in `R_U`).
* `J2LocalDomain.not_isJ2_of_divisible_layer`: a local ring with a nonzero square-zero prime `p`,
  `R ⧸ p` a DVR and `p = 𝔐 p` is not J-2 (Zorn + a chain `Jₙ = {m ∈ p | πⁿ m ∈ y₀R + Z}`).
* `J2LocalDomain.false_of_layer` and `false_of_layer_of_surjective`: a local J-2 ring
  `Λ` with `Λ ⧸ p` a DVR has no ideal `𝔦 ⊆ p` with `Λ ⧸ 𝔦` Noetherian, `𝔦 = 𝔐 𝔦`, `𝔦 ≠ p 𝔦`
  (reduce to the divisible layer modulo `𝔤 + p𝔦`, `p = 𝔦 + 𝔤`; `exists_fg_inf_le` is the syzygy
  step).
* `J2LocalDomain.exists_notMem_pow_of_isJ2`: in a J-2 local ring `(A, 𝔭)`, if `a ∈ 𝔭` is
  not nilpotent and `𝔭 = √(aA)`, then `a ∉ 𝔭ⁿ` for some `n`.  The ideals
  `K(n, k) = {x | ∃ p q, 0 < q, aᵖ ∣ x^q, k q < (n+1) p}` ("`x` has order `> k/(n+1)` relative to
  `a`") exhaust `𝔭` for `k = 1` as `n` grows, so NN gives `𝔭 = K(n, 1)` for some `n`; then
  `𝔭^{n+1} ⊆ K(n, n+1) ∌ a`.
-/

universe u

namespace DartLean

namespace J2LocalDomain

open IsLocalRing

section SN

variable {A : Type u} [CommRing A]

theorem div_add_div_add_one {Q m i : ℕ} (hQ : 0 < Q) (hi : i ≤ m * Q) :
    m ≤ i / Q + (m * Q - i) / Q + 1 := by
  have h1 := Nat.lt_mul_div_succ i hQ
  have h2 := Nat.lt_mul_div_succ (m * Q - i) hQ
  have h4 : i + (m * Q - i) = Q * m := by rw [Nat.add_sub_cancel' hi, mul_comm]
  generalize i / Q = α at *
  generalize (m * Q - i) / Q = β at *
  have h3 : Q * m < Q * (α + β + 2) := by nlinarith
  have := Nat.lt_of_mul_lt_mul_left h3
  omega

/-- If `aᵖ ∣ x^Q` and `aᵖ ∣ y^Q` then `a^{p(m-1)} ∣ (x + y)^{mQ}`. -/
theorem pow_dvd_add_pow {a x y : A} {p Q : ℕ} (hQ : 0 < Q) (hx : a ^ p ∣ x ^ Q)
    (hy : a ^ p ∣ y ^ Q) (m : ℕ) : a ^ (p * (m - 1)) ∣ (x + y) ^ (m * Q) := by
  rw [add_pow]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i ≤ m * Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hxi : a ^ (p * (i / Q)) ∣ x ^ i := by
    rw [pow_mul]
    calc (a ^ p) ^ (i / Q) ∣ (x ^ Q) ^ (i / Q) := pow_dvd_pow_of_dvd hx _
      _ = x ^ (Q * (i / Q)) := by rw [← pow_mul]
      _ ∣ x ^ i := pow_dvd_pow x (Nat.mul_div_le i Q)
  have hyi : a ^ (p * ((m * Q - i) / Q)) ∣ y ^ (m * Q - i) := by
    rw [pow_mul]
    calc (a ^ p) ^ ((m * Q - i) / Q) ∣ (y ^ Q) ^ ((m * Q - i) / Q) := pow_dvd_pow_of_dvd hy _
      _ = y ^ (Q * ((m * Q - i) / Q)) := by rw [← pow_mul]
      _ ∣ y ^ (m * Q - i) := pow_dvd_pow y (Nat.mul_div_le _ Q)
  refine Dvd.dvd.mul_right ?_ _
  have hle : p * (m - 1) ≤ p * (i / Q) + p * ((m * Q - i) / Q) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left p (show m - 1 ≤ i / Q + (m * Q - i) / Q by
      have := div_add_div_add_one hQ hi'
      generalize i / Q = α at this ⊢
      generalize (m * Q - i) / Q = β at this ⊢
      omega)
  exact (pow_dvd_pow a hle).trans (by rw [pow_add]; exact mul_dvd_mul hxi hyi)

variable (a : A)

/-- `x` has order `> k / (n + 1)` relative to `a`. -/
def Good (n k : ℕ) (x : A) : Prop := ∃ p q : ℕ, 0 < q ∧ a ^ p ∣ x ^ q ∧ k * q < (n + 1) * p

theorem good_pow {n k : ℕ} {x : A} (h : Good a n k x) (m : ℕ) (hm : 0 < m) :
    ∃ p q : ℕ, 0 < q ∧ a ^ p ∣ x ^ q ∧ k * q < (n + 1) * p ∧ m ∣ q := by
  obtain ⟨p, q, hq, hd, hlt⟩ := h
  refine ⟨p * m, q * m, Nat.mul_pos hq hm, ?_, ?_, dvd_mul_left _ _⟩
  · rw [pow_mul, pow_mul]; exact pow_dvd_pow_of_dvd hd _
  · nlinarith

theorem good_add {n k : ℕ} {x y : A} (hx : Good a n k x) (hy : Good a n k y) :
    Good a n k (x + y) := by
  obtain ⟨p, q, hq, hd, hlt⟩ := hx
  obtain ⟨p', q', hq', hd', hlt'⟩ := hy
  set Q := q * q'
  set P0 := min (p * q') (p' * q)
  have hQ : 0 < Q := Nat.mul_pos hq hq'
  have hxQ : a ^ P0 ∣ x ^ Q := by
    refine (pow_dvd_pow a (min_le_left _ _)).trans ?_
    calc a ^ (p * q') = (a ^ p) ^ q' := pow_mul _ _ _
      _ ∣ (x ^ q) ^ q' := pow_dvd_pow_of_dvd hd _
      _ = x ^ Q := (pow_mul _ _ _).symm
  have hyQ : a ^ P0 ∣ y ^ Q := by
    refine (pow_dvd_pow a (min_le_right _ _)).trans ?_
    calc a ^ (p' * q) = (a ^ p') ^ q := pow_mul _ _ _
      _ ∣ (y ^ q') ^ q := pow_dvd_pow_of_dvd hd' _
      _ = y ^ Q := by rw [← pow_mul, mul_comm]
  have hkQ : k * Q < (n + 1) * P0 := by
    rcases min_choice (p * q') (p' * q) with h | h <;> rw [show P0 = _ from h]
    · have := Nat.mul_lt_mul_of_pos_right hlt hq'; simp only [Q]; nlinarith
    · have := Nat.mul_lt_mul_of_pos_right hlt' hq; simp only [Q]; nlinarith
  set m := (n + 1) * P0 + 1
  refine ⟨P0 * (m - 1), m * Q, Nat.mul_pos (Nat.succ_pos _) hQ, pow_dvd_add_pow hQ hxQ hyQ m, ?_⟩
  -- `k m Q < (n+1) (m-1) P0`
  have hm1 : m - 1 = (n + 1) * P0 := by omega
  rw [hm1]
  obtain ⟨d, hd⟩ : ∃ d, (n + 1) * P0 = k * Q + d + 1 := ⟨(n + 1) * P0 - k * Q - 1, by omega⟩
  have : k * (m * Q) = k * Q * m := by ring
  rw [this, show (n + 1) * (P0 * ((n + 1) * P0)) = (n + 1) * P0 * ((n + 1) * P0) by ring, hd]
  simp only [m, hd]
  nlinarith

/-- The ideal `K(n, k)` of elements of order `> k / (n + 1)` relative to `a` (for `k ≥ 1`
it contains `0`: take `p = k + 1`, `q = 1`). -/
def K (n k : ℕ) : Ideal A where
  carrier := {x | Good a n k x}
  add_mem' := good_add a
  zero_mem' := ⟨k + 1, 1, one_pos, by simp, by nlinarith⟩
  smul_mem' c x := by
    rintro ⟨p, q, hq, hd, hlt⟩
    exact ⟨p, q, hq, by rw [smul_eq_mul, mul_pow]; exact Dvd.dvd.mul_left hd _, hlt⟩

theorem mem_K {n k : ℕ} {x : A} : x ∈ K a n k ↔ Good a n k x := Iff.rfl

theorem K_mul_le (n k k' : ℕ) : K a n k * K a n k' ≤ K a n (k + k') := by
  rw [Ideal.mul_le]
  rintro x ⟨p, q, hq, hd, hlt⟩ y ⟨p', q', hq', hd', hlt'⟩
  refine ⟨p * q' + p' * q, q * q', Nat.mul_pos hq hq', ?_, ?_⟩
  · have e1 : (x * y) ^ (q * q') = (x ^ q) ^ q' * (y ^ q') ^ q := by ring
    have e2 : a ^ (p * q' + p' * q) = (a ^ p) ^ q' * (a ^ p') ^ q := by ring
    rw [e1, e2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) (pow_dvd_pow_of_dvd hd' _)
  · have h1 := Nat.mul_lt_mul_of_pos_right hlt hq'
    have h2 := Nat.mul_lt_mul_of_pos_right hlt' hq
    nlinarith

theorem K_pow_le (n : ℕ) : ∀ k, 0 < k → K a n 1 ^ k ≤ K a n k
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ]
    exact (Ideal.mul_mono_left (K_pow_le n (k + 1) (Nat.succ_pos _))).trans (K_mul_le a n _ _)

/-- In a J-2 local ring `(A, 𝔭)`, if `a ∈ 𝔭` is not nilpotent and every element
of `𝔭` has a power divisible by `a`, then `a ∉ 𝔭ⁿ` for some `n`. -/
theorem exists_notMem_pow_of_isJ2 [IsLocalRing A] (hJ : IsJ2 A) {a : A}
    (ha : a ∈ maximalIdeal A) (hna : ¬ IsNilpotent a)
    (hrad : ∀ x ∈ maximalIdeal A, ∃ q, a ∣ x ^ q) : ∃ n, a ∉ maximalIdeal A ^ n := by
  set 𝔭 := maximalIdeal A
  have hau : ¬ IsUnit a := (mem_maximalIdeal a).mp ha
  -- `a^q = a^p c` with `q < p` forces `a` nilpotent
  have hkey : ∀ p q : ℕ, q < p → ¬ a ^ p ∣ a ^ q := by
    rintro p q hqp ⟨c, hc⟩
    apply hna
    refine ⟨q, ?_⟩
    have h1 : a ^ q * (1 - a ^ (p - q) * c) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hqp.le, ← hc, sub_self]
    have hy : a ^ (p - q) * c ∈ 𝔭 :=
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ha _ (by omega))
    have hu : IsUnit (1 - a ^ (p - q) * c) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).mp hy)
    exact (hu.mul_left_eq_zero).mp h1
  have hK𝔭 : ∀ n, K a n 1 ≤ 𝔭 := by
    rintro n x ⟨p, q, hq, hd, hlt⟩
    have hp : 1 ≤ p := by
      by_contra h0; push Not at h0; interval_cases p; omega
    have : x ^ q ∈ 𝔭 := by
      obtain ⟨c, hc⟩ := (pow_dvd_pow a hp).trans hd
      rw [hc, pow_one]; exact Ideal.mul_mem_right _ _ ha
    exact (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem q this
  let _ : Field (A ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have hmono : Monotone fun n => K a n 1 := by
    intro n n' hnn' x ⟨p, q, hq, hd, hlt⟩
    exact ⟨p, q, hq, hd, by nlinarith⟩
  have hcov : ∀ t ∈ 𝔭, ∃ n, t ∈ K a n 1 := by
    intro t ht
    obtain ⟨q, hq⟩ := hrad t ht
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, pow_zero] at hq; exact absurd (isUnit_of_dvd_one hq) hau
      · exact h
    exact ⟨q, 1, q, hq0, by rwa [pow_one], by omega⟩
  by_contra! hall
  refine NotJ2.not_isJ2_of_chain_ne 𝔭 (fun n => K a n 1) hmono hK𝔭 hcov ?_ hJ
  intro n hn
  have h1 := hall (n + 1)
  have h2 : a ∈ K a n (n + 1) := K_pow_le a n (n + 1) (Nat.succ_pos _) (by rw [hn]; exact h1)
  obtain ⟨p, q, hq, hd, hlt⟩ := h2
  exact hkey p q (by nlinarith) hd

end SN

section ACC

variable {R : Type u} [CommRing R]

theorem mem_iSup_of_monotone {q : ℕ → Ideal R} (hq : Monotone q) {x : R} :
    x ∈ ⨆ n, q n ↔ ∃ n, x ∈ q n :=
  Submodule.mem_iSup_of_directed q hq.directed_le

theorem isPrime_iSup_of_monotone {q : ℕ → Ideal R} (hq : Monotone q) (hp : ∀ n, (q n).IsPrime) :
    (⨆ n, q n).IsPrime := by
  refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨n, hn⟩ := (mem_iSup_of_monotone hq).mp (h ▸ Submodule.mem_top : (1 : R) ∈ _)
    exact (hp n).ne_top ((Ideal.eq_top_iff_one _).mpr hn)
  · obtain ⟨n, hn⟩ := (mem_iSup_of_monotone hq).mp hxy
    rcases (hp n).mem_or_mem hn with h | h
    · exact Or.inl ((mem_iSup_of_monotone hq).mpr ⟨n, h⟩)
    · exact Or.inr ((mem_iSup_of_monotone hq).mpr ⟨n, h⟩)

/-- **ACC on primes.**  A J-2 ring has no strictly increasing sequence of primes: localize at the
union `U` and apply NN at the maximal ideal of `R_U` with the chain `qₙ R_U`. -/
theorem not_strictMono_of_isJ2 (hJ : IsJ2 R) (q : ℕ → Ideal R) (hp : ∀ n, (q n).IsPrime) :
    ¬ StrictMono q := by
  intro hsm
  have hmono := hsm.monotone
  set U := ⨆ n, q n
  have hU : U.IsPrime := isPrime_iSup_of_monotone hmono hp
  let A := Localization.AtPrime U
  have hJA : IsJ2 A := hJ.of_isLocalization U.primeCompl A
  have hqU : ∀ n, q n ≤ U := fun n => le_iSup q n
  set f := algebraMap R A
  let J : ℕ → Ideal A := fun n => (q n).map f
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hmax : U.map f = maximalIdeal A := Localization.AtPrime.map_eq_maximalIdeal
  have hdisj : ∀ n, Disjoint (U.primeCompl : Set R) (q n) := fun n =>
    Set.disjoint_left.mpr fun x hx hxq => hx (hqU n hxq)
  refine NotJ2.not_isJ2_of_chain_ne (maximalIdeal A) J (fun m n h => Ideal.map_mono (hmono h))
    (fun n => hmax ▸ Ideal.map_mono (hqU n)) ?_ ?_ hJA
  · intro t ht
    rw [← hmax, IsLocalization.mem_map_algebraMap_iff U.primeCompl A] at ht
    obtain ⟨⟨⟨r, hr⟩, s⟩, hrs⟩ := ht
    obtain ⟨n, hn⟩ := (mem_iSup_of_monotone hmono).mp hr
    refine ⟨n, ?_⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units A s
    have : t = f r * ↑u⁻¹ := by
      simp only at hrs
      rw [← hrs, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f hn)
  · intro n hn
    have h1 : (J n).comap f = q n :=
      IsLocalization.under_map_of_isPrime_disjoint U.primeCompl A (hp n) (hdisj n)
    have h2 : (U.map f).comap f = U :=
      IsLocalization.under_map_of_isPrime_disjoint U.primeCompl A hU
        (Set.disjoint_left.mpr fun x hx hxU => hx hxU)
    have : q n = U :=
      h1.symm.trans ((congrArg (Ideal.comap f) (hn.trans hmax.symm)).trans h2)
    exact (hsm (Nat.lt_succ_self n)).not_ge (this ▸ hqU (n + 1))

/-- In a J-2 ring every nonempty set of primes has a maximal element. -/
theorem exists_maximal_prime_of_isJ2 (hJ : IsJ2 R) (S : Set (Ideal R))
    (hS : ∀ Q ∈ S, Q.IsPrime) (hne : S.Nonempty) :
    ∃ Q ∈ S, ∀ Q' ∈ S, Q ≤ Q' → Q' = Q := by
  by_contra! h
  choose g hgS hgle hgne using fun Q : S => h Q.val Q.property
  obtain ⟨Q₀, hQ₀⟩ := hne
  let seq : ℕ → S := fun n => Nat.rec ⟨Q₀, hQ₀⟩ (fun _ Q => ⟨g Q, hgS Q⟩) n
  refine not_strictMono_of_isJ2 hJ (fun n => (seq n).val) (fun n => hS _ (seq n).property) ?_
  refine strictMono_nat_of_lt_succ fun n => lt_of_le_of_ne (hgle (seq n)) (hgne (seq n)).symm

end ACC

section Layer

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- In a local ring, an element whose image in a quotient is a unit is a unit. -/
theorem isUnit_of_isUnit_mk (p : Ideal R) [p.IsPrime] {u : R}
    (hu : IsUnit (Ideal.Quotient.mk p u)) : IsUnit u := by
  by_contra h
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← map_mul, ← map_one (Ideal.Quotient.mk p), Ideal.Quotient.eq] at hv
  have h1 : u * v ∈ maximalIdeal R := Ideal.mul_mem_right _ _ ((mem_maximalIdeal u).mpr h)
  have h2 : u * v - 1 ∈ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) hv
  have := (maximalIdeal R).sub_mem h1 h2
  rw [sub_sub_cancel] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr this)

/-- **The divisible layer refutes J-2.**  Let `(R, 𝔐)` be local, `p` a prime with `R ⧸ p` a
DVR, `p² = 0`, `p = 𝔐 p` and `p ≠ 0`.  Then `R` is not J-2.

Lift a uniformizer to `π`, so `𝔐 = πR + p` and `p = π p`.  Pick `0 ≠ y₀ ∈ p` and (Zorn) an
ideal `Z ⊆ p` maximal with `y₀ ∉ Z`.  The ideals `Jₙ = {m ∈ p | πⁿ m ∈ y₀R + Z}` increase and
exhaust `p` (for `m ∉ Z`, `y₀ = z + a m` with `a ∉ p`, and `a ≡ u πʲ` mod `p` with `u` a unit),
and no `Jₙ` is `p` (else `p = πⁿ p ⊆ y₀R + Z`, and Nakayama puts `y₀` in `Z`).  NN applies. -/
theorem not_isJ2_of_divisible_layer (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (R ⧸ p)]
    (hsq : p * p = ⊥) (hdiv : p ≤ maximalIdeal R * p) (hne : p ≠ ⊥) : ¬ IsJ2 R := by
  set 𝔐 := maximalIdeal R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R ⧸ p)
  obtain ⟨π, rfl⟩ := Ideal.Quotient.mk_surjective ϖ
  have hpp : ∀ a ∈ p, ∀ b ∈ p, a * b = 0 := fun a ha b hb => by
    have := Ideal.mul_mem_mul ha hb
    rwa [hsq, Ideal.mem_bot] at this
  -- `𝔐 ≤ πR + p`
  have h𝔐 : 𝔐 ≤ Ideal.span {π} ⊔ p := by
    intro x hx
    have hx' : Ideal.Quotient.mk p x ∈ maximalIdeal (R ⧸ p) := by
      rw [mem_maximalIdeal]
      exact fun hu => (mem_maximalIdeal x).mp hx (isUnit_of_isUnit_mk p hu)
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hx'
    obtain ⟨c, hc⟩ := hx'
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq] at hc
    have : x = c * π + (x - c * π) := by ring
    rw [this]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self π))
      (by simpa using p.neg_mem hc)
  -- `p ≤ πⁿ p`
  have hpπ : p ≤ Ideal.span {π} * p := by
    refine hdiv.trans ((Ideal.mul_mono_left h𝔐).trans ?_)
    rw [Ideal.sup_mul, hsq, sup_bot_eq]
  have hpπn : ∀ n, p ≤ Ideal.span {π ^ n} * p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc p ≤ Ideal.span {π ^ n} * p := ih
        _ ≤ Ideal.span {π ^ n} * (Ideal.span {π} * p) := Ideal.mul_mono_right hpπ
        _ = Ideal.span {π ^ (n + 1)} * p := by
          rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, pow_succ]
  obtain ⟨y₀, hy₀p, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- Zorn
  set S : Set (Ideal R) := {Z | Z ≤ p ∧ y₀ ∉ Z}
  obtain ⟨Z, -, hZmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc Y hY => by
    refine ⟨sSup c, ⟨sSup_le fun Z hZ => (hcS hZ).1, fun hmem => ?_⟩, fun Z hZ => le_sSup hZ⟩
    obtain ⟨Z, hZc, hZ⟩ := (Submodule.mem_sSup_of_directed ⟨Y, hY⟩ hc.directedOn).mp hmem
    exact (hcS hZc).2 hZ) ⊥ ⟨bot_le, by simpa using hy₀⟩
  have hZp : Z ≤ p := hZmax.prop.1
  have hy₀Z : y₀ ∉ Z := hZmax.prop.2
  set W := Ideal.span {y₀} ⊔ Z
  let J : ℕ → Ideal R := fun n =>
    { carrier := {m | m ∈ p ∧ π ^ n * m ∈ W}
      add_mem' := fun ha hb => ⟨p.add_mem ha.1 hb.1, by rw [mul_add]; exact W.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨p.zero_mem, by simp⟩
      smul_mem' := fun c m hm => ⟨p.mul_mem_left c hm.1, by
        rw [smul_eq_mul, mul_left_comm]; exact W.mul_mem_left c hm.2⟩ }
  have hmono : Monotone J := by
    refine monotone_nat_of_le_succ fun n m hm => ⟨hm.1, ?_⟩
    rw [pow_succ, mul_comm (π ^ n), mul_assoc]
    exact W.mul_mem_left π hm.2
  refine NotJ2.not_isJ2_of_chain_ne p J hmono (fun n m hm => hm.1) ?_ ?_
  · -- exhaustion
    intro m hm
    by_cases hmZ : m ∈ Z
    · exact ⟨0, hm, by rw [pow_zero, one_mul]; exact Submodule.mem_sup_right hmZ⟩
    have hy : y₀ ∈ Z ⊔ Ideal.span {m} := by
      by_contra hy
      have hle : Z ≤ Z ⊔ Ideal.span {m} := le_sup_left
      have := hZmax.eq_of_le ⟨sup_le hZp (by rwa [Ideal.span_le, Set.singleton_subset_iff]), hy⟩
        hle
      exact hmZ (this ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self m))
    obtain ⟨z, hz, am, ham, hzam⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ham
    have ha : a ∉ p := by
      intro hap
      rw [hpp a hap m hm, add_zero] at hzam
      exact hy₀Z (hzam ▸ hz)
    have ha0 : Ideal.Quotient.mk p a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨j, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    obtain ⟨u', hu'⟩ := Ideal.Quotient.mk_surjective (u : R ⧸ p)
    have hu'unit : IsUnit u' := isUnit_of_isUnit_mk p (hu' ▸ u.isUnit)
    have hdiff : a - u' * π ^ j ∈ p := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hu', hu, sub_self]
    have hkey : u' * (π ^ j * m) = y₀ - z := by
      have h1 := hpp _ hdiff m hm
      rw [← hzam]
      linear_combination -h1
    refine ⟨j, hm, ?_⟩
    obtain ⟨v, hv⟩ := hu'unit.exists_left_inv
    have : π ^ j * m = v * (y₀ - z) := by rw [← hkey, ← mul_assoc, hv, one_mul]
    rw [this]
    exact W.mul_mem_left v (W.sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton_self y₀))
      (Submodule.mem_sup_right hz))
  · -- no `J n` is `p`
    intro n hn
    have hpW : p ≤ W := by
      refine (hpπn n).trans ?_
      rw [Ideal.mul_le]
      intro r hr m hm
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [mul_assoc]
      exact W.mul_mem_left c (hn ▸ hm : m ∈ J n).2
    have hnak : Ideal.span {y₀} ≤ Z := by
      refine Submodule.le_of_le_smul_of_le_jacobson (Submodule.fg_span_singleton y₀)
        (by rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have h1 : y₀ ∈ 𝔐 * W := Ideal.mul_mono_right hpW (hdiv hy₀p)
      have h2 : 𝔐 * W ≤ Z ⊔ 𝔐 • Ideal.span {y₀} := by
        rw [Ideal.mul_sup, smul_eq_mul]
        exact sup_le (le_sup_of_le_right le_rfl) (le_sup_of_le_left Ideal.mul_le_right)
      exact h2 h1
    exact hy₀Z (hnak (Ideal.mem_span_singleton_self y₀))

end Layer

end J2LocalDomain

namespace J2LC

/-- Noetherianity descends along a surjective change of scalars. -/
theorem isNoetherian_of_surjective_algebraMap {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (h : IsNoetherian S M) : IsNoetherian R M := by
  rw [isNoetherian_def] at h ⊢
  intro N
  let NS : Submodule S M :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun c x hx => by
        obtain ⟨r, rfl⟩ := hs c
        rw [algebraMap_smul]
        exact N.smul_mem r hx }
  obtain ⟨t, ht⟩ := h NS
  refine ⟨t, ?_⟩
  rw [← Submodule.restrictScalars_span R S hs, ht]
  rfl

end J2LC

namespace J2LocalDomain

open IsLocalRing

section LayerF

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ]

omit [IsLocalRing Λ] in
/-- The syzygy step: for ideals `𝔦`, `𝔤` with `𝔤` finitely generated and `Λ ⧸ 𝔦` Noetherian,
`𝔦 ∩ 𝔤 ⊆ H + 𝔦 𝔤` for a finitely generated `H ⊆ 𝔦` (`(𝔦 ∩ 𝔤)/𝔦𝔤` is a submodule of the
finitely generated `Λ ⧸ 𝔦`-module `𝔤/𝔦𝔤`). -/
theorem exists_fg_inf_le (𝔦 𝔤 : Ideal Λ) (hN : IsNoetherianRing (Λ ⧸ 𝔦)) (h𝔤 : 𝔤.FG) :
    ∃ H : Ideal Λ, H.FG ∧ H ≤ 𝔦 ∧ 𝔦 ⊓ 𝔤 ≤ H ⊔ 𝔦 * 𝔤 := by
  classical
  let K : Submodule Λ 𝔤 := 𝔦 • ⊤
  let Q := 𝔤 ⧸ K
  have : Module.Finite Λ 𝔤 := Module.Finite.iff_fg.mpr h𝔤
  have hT : Module.IsTorsionBySet Λ Q (𝔦 : Set Λ) := fun x ⟨a, ha⟩ => by
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  let _ := hT.module
  have : Module.Finite (Λ ⧸ 𝔦) Q := Module.Finite.of_restrictScalars_finite Λ _ _
  have : IsNoetherian (Λ ⧸ 𝔦) Q := inferInstance
  have hQ : IsNoetherian Λ Q :=
    J2LC.isNoetherian_of_surjective_algebraMap Ideal.Quotient.mk_surjective this
  let L : Submodule Λ 𝔤 := Submodule.comap 𝔤.subtype 𝔦
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (L.map K.mkQ)
  have hlift : ∀ s ∈ S, ∃ x ∈ L, K.mkQ x = s := fun s hs => by
    have : s ∈ L.map K.mkQ := hS ▸ Submodule.subset_span hs
    exact this
  choose g hgL hg using hlift
  let T : Set 𝔤 := Set.range fun s : S => g s.val s.property
  refine ⟨Submodule.span Λ (Subtype.val '' T), Submodule.fg_span ((Set.finite_range _).image _),
    ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact hgL s.val s.property
  · rintro x ⟨hx𝔦, hx𝔤⟩
    have hxL : (⟨x, hx𝔤⟩ : 𝔤) ∈ L := hx𝔦
    have hmem : K.mkQ ⟨x, hx𝔤⟩ ∈ (Submodule.span Λ T).map K.mkQ := by
      rw [Submodule.map_span]
      have : K.mkQ '' T = (S : Set Q) := by
        ext q
        constructor
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; rw [hg]; exact s.property
        · intro hq; exact ⟨_, ⟨⟨q, hq⟩, rfl⟩, hg q hq⟩
      rw [this, hS]
      exact Submodule.mem_map_of_mem hxL
    obtain ⟨y, hy, hyx⟩ := hmem
    have hxy : (⟨x, hx𝔤⟩ : 𝔤) - y ∈ K := (Submodule.Quotient.eq K).mp hyx.symm
    have h1 : (y : Λ) ∈ Submodule.span Λ (Subtype.val '' T) := by
      have : (y : Λ) ∈ (Submodule.span Λ T).map 𝔤.subtype := ⟨y, hy, rfl⟩
      rwa [Submodule.map_span] at this
    have h2 : x - (y : Λ) ∈ 𝔦 * 𝔤 := by
      have : ((⟨x, hx𝔤⟩ : 𝔤) - y : Λ) ∈ K.map 𝔤.subtype := ⟨_, hxy, rfl⟩
      rwa [Submodule.map_smul'', Submodule.map_subtype_top] at this
    have : x = (y : Λ) + (x - y) := by ring
    rw [this]
    exact Submodule.add_mem_sup h1 h2

/-- **No J-2 layer.**  Let `(Λ, 𝔐)` be a local J-2 ring, `p` a prime with `Λ ⧸ p` a DVR, and `𝔦 ⊆ p`
an ideal with `Λ ⧸ 𝔦` Noetherian, `𝔦 = 𝔐 𝔦` and `𝔦 ≠ p 𝔦`.  Contradiction.

Write `p = 𝔦 + 𝔤` with `𝔤` finitely generated and pass to `Λ ⧸ (𝔤 + p𝔦)`, where the image of
`p` is a nonzero square-zero `𝔐`-divisible prime (nonzero by `exists_fg_inf_le` and Nakayama);
`not_isJ2_of_divisible_layer` applies. -/
theorem false_of_layer (hJ : IsJ2 Λ) (p : Ideal Λ) [p.IsPrime] [IsDiscreteValuationRing (Λ ⧸ p)]
    (𝔦 : Ideal Λ) (h𝔦p : 𝔦 ≤ p) (hN : IsNoetherianRing (Λ ⧸ 𝔦))
    (hdiv : 𝔦 ≤ maximalIdeal Λ * 𝔦) (hrank : ¬ 𝔦 ≤ p * 𝔦) : False := by
  classical
  set 𝔐 := maximalIdeal Λ
  -- `p = 𝔦 + 𝔤`
  obtain ⟨t, ht⟩ := (p.map (Ideal.Quotient.mk 𝔦)).fg_of_isNoetherianRing
  have hlift : ∀ s ∈ t, ∃ x ∈ p, Ideal.Quotient.mk 𝔦 x = s := fun s hs =>
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (ht ▸ Ideal.subset_span hs)
  choose g hgp hg using hlift
  set 𝔤 : Ideal Λ := Ideal.span (Set.range fun s : t => g s.val s.property)
  have h𝔤fg : 𝔤.FG := Submodule.fg_span (Set.finite_range _)
  have h𝔤p : 𝔤 ≤ p := by
    rw [Ideal.span_le]; rintro _ ⟨s, rfl⟩; exact hgp s.val s.property
  have hp𝔦𝔤 : p ≤ 𝔦 ⊔ 𝔤 := by
    intro x hx
    have h1 : Ideal.Quotient.mk 𝔦 x ∈ 𝔤.map (Ideal.Quotient.mk 𝔦) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have : ((Ideal.Quotient.mk 𝔦) ∘ fun s : t => g s.val s.property) = fun s : t => s.val :=
        funext fun s => hg s.val s.property
      rw [this, Subtype.range_coe_subtype, Finset.setOfPred_mem, ht]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
    rw [Ideal.Quotient.eq] at hyx
    have : x = (x - y) + y := by ring
    rw [this]
    exact Submodule.add_mem_sup (by simpa using 𝔦.neg_mem hyx) hy
  -- `𝔦 ⊄ 𝔤 + p 𝔦`
  set 𝔟 := 𝔤 ⊔ p * 𝔦
  have h𝔟p : 𝔟 ≤ p := sup_le h𝔤p Ideal.mul_le_left
  have h𝔦𝔟 : ¬ 𝔦 ≤ 𝔟 := by
    intro hle
    obtain ⟨H, hHfg, hH𝔦, hH⟩ := exists_fg_inf_le 𝔦 𝔤 hN h𝔤fg
    have h1 : 𝔦 ≤ H ⊔ p * 𝔦 := by
      intro x hx
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp (hle hx)
      have hw𝔦 : w ∈ 𝔦 := Ideal.mul_le_right hw
      have hy𝔦 : y ∈ 𝔦 := by simpa using 𝔦.sub_mem hx hw𝔦
      obtain ⟨h, hh, v, hv, rfl⟩ := Submodule.mem_sup.mp (hH ⟨hy𝔦, hy⟩)
      have hv' : v ∈ p * 𝔦 :=
        ((Ideal.mul_mono_right h𝔤p).trans (le_of_eq (mul_comm 𝔦 p))) hv
      rw [add_assoc]
      exact Submodule.add_mem_sup hh ((p * 𝔦).add_mem hv' hw)
    have h2 : H ≤ p * 𝔦 := by
      refine Submodule.le_of_le_smul_of_le_jacobson hHfg
        (by rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
      intro x hx
      have h3 : x ∈ 𝔐 * (H ⊔ p * 𝔦) := Ideal.mul_mono_right h1 (hdiv (hH𝔦 hx))
      rw [Ideal.mul_sup] at h3
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h3
      rw [add_comm]
      exact Submodule.add_mem_sup (Ideal.mul_le_right hb) (by rwa [smul_eq_mul])
    exact hrank (h1.trans (sup_le h2 le_rfl))
  -- the quotient `Λ ⧸ 𝔟`
  let Λ' := Λ ⧸ 𝔟
  let π' := Ideal.Quotient.mk 𝔟
  set p' := p.map π'
  have hker : RingHom.ker π' ≤ p := by rw [Ideal.mk_ker]; exact h𝔟p
  have : p'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have : Nontrivial Λ' := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) h𝔟p)
  have : IsLocalRing Λ' := IsLocalRing.of_surjective' π' Ideal.Quotient.mk_surjective
  have : IsDiscreteValuationRing (Λ' ⧸ p') :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (DoubleQuot.quotQuotEquivQuotOfLE h𝔟p).symm
  have hJ' : IsJ2 Λ' := IsJ2.of_finiteType hJ
    (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ 𝔟) (Ideal.Quotient.mkₐ_surjective Λ 𝔟))
  have h𝔐' : 𝔐.map π' = maximalIdeal Λ' := by
    have hmax : (𝔐.map π').IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (hker.trans (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)))
    exact (IsLocalRing.eq_maximalIdeal hmax)
  have hp'𝔦 : p' = 𝔦.map π' := by
    refine le_antisymm ?_ (Ideal.map_mono h𝔦p)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp (hp𝔦𝔤 hx)
    rw [Ideal.mem_comap, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_sup_left hy : y ∈ 𝔟), add_zero]
    exact Ideal.mem_map_of_mem _ hi
  apply not_isJ2_of_divisible_layer p' _ _ _ hJ'
  · rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    -- `p * p ≤ 𝔟`
    calc p * p ≤ (𝔦 ⊔ 𝔤) * p := Ideal.mul_mono_left hp𝔦𝔤
      _ = 𝔦 * p ⊔ 𝔤 * p := Ideal.sup_mul _ _ _
      _ ≤ 𝔟 := sup_le (by rw [mul_comm]; exact le_sup_right) (Ideal.mul_le_left.trans le_sup_left)
  · rw [hp'𝔦, ← h𝔐', ← Ideal.map_mul]
    exact Ideal.map_mono hdiv
  · rw [hp'𝔦]
    intro h0
    apply h𝔦𝔟
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h0

/-- `false_of_layer` with the DVR given as the target of a surjection `φ : Λ ↠ V`. -/
theorem false_of_layer_of_surjective (hJ : IsJ2 Λ) {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (φ : Λ →+* V) (hφ : Function.Surjective φ)
    (𝔦 : Ideal Λ) (h𝔦p : 𝔦 ≤ RingHom.ker φ) (hN : IsNoetherianRing (Λ ⧸ 𝔦))
    (hdiv : 𝔦 ≤ maximalIdeal Λ * 𝔦) (hrank : ¬ 𝔦 ≤ RingHom.ker φ * 𝔦) : False := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : IsDiscreteValuationRing (Λ ⧸ RingHom.ker φ) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (RingHom.quotientKerEquivOfSurjective hφ).symm
  exact false_of_layer hJ (RingHom.ker φ) 𝔦 h𝔦p hN hdiv hrank

end LayerF

end J2LocalDomain

end DartLean
