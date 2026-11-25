module

public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Radicals.MSystem
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # Right chain left nonsingular rings are 2-primal

Let `S` be a ring whose principal right ideals are comparable (`RChain S`: a right chain ring)
and which is left nonsingular.  Then every minimal prime of `S` is completely prime
(`P_34_of_rChain`).  This is the local case of `T_101339`.

For `b ≠ 0` put `Z b = {z | ∃ x, x b ≠ 0 ∧ x b z = 0}`, the union of the right annihilators of the
nonzero elements of `S b`; it is a right ideal (`Z_add`, `Z_mul`).  Call `d` *stable* if `d ≠ 0`,
`d` is not a unit and `d ∉ Z d` (that is, `l(d²) = l(d)`).

* `Z_mul_left` (key lemma): for stable `d`, `Z d` is a **two-sided** ideal.  Steps: `d Z d ⊆ Z d`
  (the unit `1 - d` commutes with `d`); `Z d ⊆ d Z d`; for a unit `w` with `w d ∉ Z d` the element
  `d w` is stable and `w⁻¹ Z d = Z d`; comparability of `w Z d` and `Z d` covers the other units,
  and `1 + r` is a unit for every nonunit `r`.
* `false_of_stable`: if `P` is prime, `c ∉ P` is nilpotent and `d ∉ P` is stable, then
  `Z d ⊄ P`.
* `exists_rann_of_minimal` (Bessenrodt–Brungs–Törner, *Right chain rings, Part 1* (1990),
  Theorem 1.15(i),(ii), specialised): a nonzero minimal prime `P` which is not completely prime
  is nilpotent, so some `0 ≠ e ∈ P` has `P e = 0`.  Powers of `P` are built with `mulI`.
* Main proof: a minimal prime `P` is nil (`isNilpotent_of_mem_minimal`) and is completely prime
  as soon as it contains every nilpotent element (squares test `isPrime_of_sq`).  For a nilpotent
  `c ∉ P` with `c² ∈ P`, left nonsingularity gives `b ≠ 0` with `S b ∩ l(c) = 0` (if `P = 0`) or
  `S b ∩ l(e) = 0` (if `P ≠ 0`), and from it a stable `d ∉ P` with `Z d ⊆ P`, contradicting
  `false_of_stable`.  The case `P = 0` uses the key lemma.
-/

namespace DartLean.ChainTwoPrimal

universe u

variable {S : Type u} [Ring S]

/-- Principal right ideals are comparable (a right chain ring, elementwise). -/
def RChain (S : Type u) [Ring S] : Prop := ∀ x y : S, (∃ u, x = y * u) ∨ (∃ u, y = x * u)

/-- Left nonsingularity, elementwise: every `x ≠ 0` has some `b ≠ 0` with `S b ∩ l(x) = 0`. -/
def LNonsing (S : Type u) [Ring S] : Prop :=
  ∀ x : S, x ≠ 0 → ∃ b : S, b ≠ 0 ∧ ∀ s : S, s * b * x = 0 → s * b = 0

theorem lNonsing_of_isLeftNonsingular (h : IsLeftNonsingular S) : LNonsing S := by
  intro x hx
  have hne : ¬ IsEssential (leftAnnihilator ({x} : Set S)) := fun h' => hx (h x h')
  simp only [IsEssential, not_forall, not_not] at hne
  obtain ⟨K, hK, hKe⟩ := hne
  obtain ⟨b, hbK, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨b, hb, fun s hs => ?_⟩
  have hmem : s * b ∈ leftAnnihilator ({x} : Set S) ⊓ K :=
    ⟨mem_leftAnnihilator_singleton.mpr hs, K.smul_mem s hbK⟩
  rw [hKe] at hmem
  simpa using hmem

/-- `Z b z`: some nonzero element of `S b` kills `z` from the left. -/
def Z (b z : S) : Prop := ∃ x : S, x * b ≠ 0 ∧ x * b * z = 0

theorem Z_mul {b z : S} (h : Z b z) (r : S) : Z b (z * r) := by
  obtain ⟨x, hx, hxz⟩ := h
  exact ⟨x, hx, by rw [← mul_assoc, hxz, zero_mul]⟩

theorem Z_zero {b : S} (hb : b ≠ 0) : Z b 0 := ⟨1, by simpa using hb, by simp⟩

theorem Z_of_mul_left {s b z : S} (h : Z (s * b) z) : Z b z := by
  obtain ⟨x, hx, hxz⟩ := h
  exact ⟨x * s, by rwa [mul_assoc], by rwa [mul_assoc x s b]⟩

theorem Z_unit_left (w : Sˣ) {b z : S} : Z ((w : S) * b) z ↔ Z b z := by
  refine ⟨Z_of_mul_left, fun ⟨x, hx, hxz⟩ => ⟨x * ↑w⁻¹, ?_, ?_⟩⟩
  · rwa [mul_assoc, ← mul_assoc (↑w⁻¹ : S), Units.inv_mul, one_mul]
  · rwa [mul_assoc x, ← mul_assoc (↑w⁻¹ : S), Units.inv_mul, one_mul]

theorem Z_unit_right (w : Sˣ) {b z : S} : Z (b * (w : S)) z ↔ Z b ((w : S) * z) := by
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨x, fun h => hx (by rw [← mul_assoc, h, zero_mul]), ?_⟩
    rw [← mul_assoc]; simpa [mul_assoc] using hxz
  · rintro ⟨x, hx, hxz⟩
    refine ⟨x, fun h => hx ?_, ?_⟩
    · calc x * b = x * (b * w) * ↑w⁻¹ := by simp [mul_assoc]
        _ = 0 := by rw [h, zero_mul]
    · simpa [mul_assoc] using hxz

section Chain

variable (hch : RChain S)
include hch

theorem Z_add {b z₁ z₂ : S} (h₁ : Z b z₁) (h₂ : Z b z₂) : Z b (z₁ + z₂) := by
  obtain ⟨x₁, hx₁, e₁⟩ := h₁
  obtain ⟨x₂, hx₂, e₂⟩ := h₂
  rcases hch z₁ z₂ with ⟨u, hu⟩ | ⟨u, hu⟩
  · refine ⟨x₂, hx₂, ?_⟩
    rw [mul_add, e₂, add_zero, hu, ← mul_assoc, e₂, zero_mul]
  · refine ⟨x₁, hx₁, ?_⟩
    rw [mul_add, e₁, zero_add, hu, ← mul_assoc, e₁, zero_mul]

theorem Z_sub {b z₁ z₂ : S} (h₁ : Z b z₁) (h₂ : Z b z₂) : Z b (z₁ - z₂) := by
  rw [sub_eq_add_neg, ← mul_neg_one z₂]
  exact Z_add hch h₁ (Z_mul h₂ _)

/-- Everything in `Z b` is a right multiple of any `c ∉ Z b`. -/
theorem eq_mul_of_not_Z {b c z : S} (hc : ¬ Z b c) (hz : Z b z) : ∃ u, z = c * u := by
  rcases hch z c with h | ⟨u, hu⟩
  · exact h
  · exact absurd (hu ▸ Z_mul hz u) hc

/-- Comparability of two-sided ideals. -/
theorem le_total_twoSided (I J : TwoSidedIdeal S) : I ≤ J ∨ J ≤ I := by
  by_contra h
  simp only [not_or, IsConcreteLE.not_le_iff_exists] at h
  obtain ⟨⟨a, haI, haJ⟩, ⟨b, hbJ, hbI⟩⟩ := h
  rcases hch a b with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact haJ (hu ▸ J.mul_mem_right _ _ hbJ)
  · exact hbI (hu ▸ I.mul_mem_right _ _ haI)

/-- Everything in a two-sided ideal is a right multiple of any element outside it. -/
theorem eq_mul_of_not_mem {A : TwoSidedIdeal S} {a z : S} (ha : a ∉ A) (hz : z ∈ A) :
    ∃ u, z = a * u := by
  rcases hch z a with h | ⟨u, hu⟩
  · exact h
  · exact absurd (hu ▸ A.mul_mem_right _ _ hz) ha

/-- The squares test (Bessenrodt–Brungs–Törner, Lemma 1.8(iii)). -/
theorem isPrime_of_sq {P : TwoSidedIdeal S} (hP : P ≠ ⊤) (hsq : ∀ x, x * x ∈ P → x ∈ P) :
    P.asIdeal.IsPrime := by
  refine ⟨(asIdeal_ne_top_iff P).mpr hP, fun {x y} hxy => ?_⟩
  replace hxy : x * y ∈ P := hxy
  simp only [TwoSidedIdeal.mem_asIdeal]
  rcases hch x y with ⟨s, hs⟩ | ⟨s, hs⟩
  · left
    refine hsq x ?_
    have : x * (y * s) ∈ P := by rw [← mul_assoc]; exact P.mul_mem_right _ _ hxy
    rwa [← hs] at this
  · right
    have h1 : y * x ∈ P := hsq _ (by
      have : y * (x * y) * x ∈ P := P.mul_mem_right _ _ (P.mul_mem_left _ _ hxy)
      simpa [mul_assoc] using this)
    refine hsq y ?_
    have : y * (x * s) ∈ P := by rw [← mul_assoc]; exact P.mul_mem_right _ _ h1
    rwa [← hs] at this

/-- A two-sided ideal closed under square roots is prime. -/
theorem isPrimeIdeal_of_sq {P : TwoSidedIdeal S} (hP : P ≠ ⊤) (hsq : ∀ x, x * x ∈ P → x ∈ P) :
    IsPrimeIdeal P := by
  have hp := isPrime_of_sq hch hP hsq
  refine ⟨hP, fun a b hab => ?_⟩
  have h1 : a * b ∈ P.asIdeal := by simpa using hab 1
  rcases hp.mem_or_mem h1 with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Minimal primes of a right chain ring are nil. -/
theorem isNilpotent_of_mem_minimal {P : TwoSidedIdeal S} (hP : Minimal IsPrimeIdeal P) {x : S}
    (hx : x ∈ P) : IsNilpotent x := by
  by_contra hn
  obtain ⟨P', hP', hpow⟩ := exists_isPrimeIdeal_of_not_isNilpotent hn
  obtain ⟨Q, hQ, hQle⟩ := exists_isMinimalPrimeIdeal_le hP'
  have hxQ : x ∉ Q := fun h => hpow 1 le_rfl (by simpa using hQle h)
  rcases le_total_twoSided hch P Q with h | h
  · exact hxQ (h hx)
  · exact hxQ (hP.2 hQ.1 h hx)

section Nontrivial

variable [Nontrivial S]

theorem isUnit_of_mul_eq_one {x y : S} (h : x * y = 1) : IsUnit x := by
  have hidem : (y * x) * (y * x) = y * x := by
    rw [mul_assoc, ← mul_assoc x, h, one_mul]
  rcases hch (y * x) (1 - y * x) with ⟨u, hu⟩ | ⟨u, hu⟩
  · exfalso
    have h0 : y * x = 0 := by
      have hz : y * x * (1 - y * x) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
      calc y * x = (y * x) * (y * x) := hidem.symm
        _ = (y * x) * ((1 - y * x) * u) := by rw [← hu]
        _ = 0 := by rw [← mul_assoc, hz, zero_mul]
    apply one_ne_zero (α := S)
    calc (1 : S) = (x * y) * (x * y) := by rw [h, one_mul]
      _ = x * (y * x) * y := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  · have hz : (1 - y * x) * (y * x) = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
    have h1 : 1 - y * x = 0 := by
      calc 1 - y * x = (1 - y * x) * (1 - y * x) := by
            rw [mul_sub, mul_one, sub_mul, one_mul, hidem]; abel
        _ = (1 - y * x) * (y * x * u) := by rw [← hu]
        _ = 0 := by rw [← mul_assoc, hz, zero_mul]
    exact ⟨⟨x, y, h, (sub_eq_zero.mp h1).symm⟩, rfl⟩

theorem isUnit_or_of_add {a b : S} (h : a + b = 1) : IsUnit a ∨ IsUnit b := by
  rcases hch a b with ⟨u, hu⟩ | ⟨u, hu⟩
  · right
    exact isUnit_of_mul_eq_one hch (y := u + 1) (by rw [mul_add, mul_one, ← hu, h])
  · left
    exact isUnit_of_mul_eq_one hch (y := 1 + u) (by rw [mul_add, mul_one, ← hu, h])

theorem isUnit_one_sub {j : S} (hj : ¬ IsUnit j) : IsUnit (1 - j) :=
  (isUnit_or_of_add hch (sub_add_cancel 1 j)).resolve_right hj

theorem isUnit_one_add {j : S} (hj : ¬ IsUnit j) : IsUnit (1 + j) := by
  have := isUnit_one_sub hch (j := -j) (fun h => hj (by simpa using h.neg))
  simpa [sub_neg_eq_add] using this

/-! ### Stable elements -/

omit hch in
theorem not_isNilpotent_of_stable {d : S} (hd : d ≠ 0) (hs : ¬ Z d d) : ¬ IsNilpotent d := by
  have key : ∀ k : ℕ, ∀ x : S, x * d ^ (k + 1) = 0 → x * d = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      refine ih x ?_
      by_contra hne
      have e1 : x * d ^ (k + 1) = x * d ^ k * d := by rw [pow_succ, mul_assoc]
      have e2 : x * d ^ (k + 1 + 1) = x * d ^ k * d * d := by
        rw [pow_succ, pow_succ, mul_assoc, mul_assoc, mul_assoc]
      exact hs ⟨x * d ^ k, by rwa [← e1], by rw [← e2, hx]⟩
  rintro ⟨m, hm⟩
  cases m with
  | zero => simp at hm
  | succ m => exact hd (by simpa using key m 1 (by rw [one_mul, hm]))

/-- `d Z d ⊆ Z d` for a nonunit `d`. -/
theorem Z_mul_self_left {d z : S} (hdu : ¬ IsUnit d) (hz : Z d z) : Z d (d * z) := by
  obtain ⟨u, hu⟩ := isUnit_one_sub hch hdu
  have hcomm : (u : S) * d = d * u := by rw [hu]; noncomm_ring
  have h1 : Z d ((u : S) * z) := by
    rw [← Z_unit_right u, ← hcomm, Z_unit_left u]; exact hz
  have h2 := Z_sub hch hz h1
  rwa [hu, sub_mul, one_mul, sub_sub_cancel] at h2

omit [Nontrivial S] in
/-- `Z d ⊆ d Z d` for `d ∉ Z d`. -/
theorem exists_eq_mul_Z {d z : S} (hs : ¬ Z d d) (hz : Z d z) : ∃ z', z = d * z' ∧ Z d z' := by
  obtain ⟨z', rfl⟩ := eq_mul_of_not_Z hch hs hz
  obtain ⟨x, hx, hxz⟩ := hz
  have hxd : x * d * d ≠ 0 := fun h => hs ⟨x, hx, h⟩
  exact ⟨z', rfl, x * d, hxd, by simpa [mul_assoc] using hxz⟩

/-- If `w d ∉ Z d` for a unit `w`, then `w z ∈ Z d ↔ z ∈ Z d`. -/
theorem Z_unit_iff {d : S} (hd : d ≠ 0) (hdu : ¬ IsUnit d) (hs : ¬ Z d d) (w : Sˣ)
    (hw : ¬ Z d ((w : S) * d)) (z : S) : Z d ((w : S) * z) ↔ Z d z := by
  set d' : S := d * w with hd'
  have hd'0 : d' ≠ 0 := fun h => hd (by
    calc d = d * w * ↑w⁻¹ := by simp [mul_assoc]
      _ = 0 := by rw [← hd', h, zero_mul])
  have hd'u : ¬ IsUnit d' := fun h => hdu (by
    have : IsUnit (d' * ↑w⁻¹) := h.mul (Units.isUnit _)
    simpa [hd', mul_assoc] using this)
  have hs' : ¬ Z d' d' := by
    rintro ⟨x, hx, hxz⟩
    have hxd : x * d ≠ 0 := fun h => hx (by rw [hd', ← mul_assoc, h, zero_mul])
    refine hw ⟨x, hxd, ?_⟩
    calc x * d * (↑w * d) = x * d' * d' * ↑w⁻¹ := by simp [hd', mul_assoc]
      _ = 0 := by rw [hxz, zero_mul]
  have hZ' : ∀ y, Z d' y ↔ Z d ((w : S) * y) := fun y => Z_unit_right w
  constructor
  · intro h
    obtain ⟨z'', hz, hz''⟩ := exists_eq_mul_Z hch hs' ((hZ' z).mpr h)
    have := Z_mul_self_left hch hdu ((hZ' z'').mp hz'')
    rwa [hz, hd', mul_assoc]
  · intro h
    obtain ⟨z', hz, hz'⟩ := exists_eq_mul_Z hch hs h
    have hz'' : Z d' ((↑w⁻¹ : S) * z') := (hZ' _).mpr (by simpa [← mul_assoc] using hz')
    have := Z_mul_self_left hch hd'u hz''
    have heq : d' * ((↑w⁻¹ : S) * z') = z := by
      rw [hz, hd', mul_assoc, ← mul_assoc (w : S), Units.mul_inv, one_mul]
    rw [heq] at this
    exact (hZ' z).mp this

/-- Units preserve `Z d` for stable `d`. -/
theorem Z_unit_mul {d : S} (hd : d ≠ 0) (hdu : ¬ IsUnit d) (hs : ¬ Z d d) (w : Sˣ) {z : S}
    (hz : Z d z) : Z d ((w : S) * z) := by
  by_cases h1 : Z d ((w : S) * d)
  · by_cases h2 : Z d ((↑w⁻¹ : S) * d)
    · exfalso
      rcases hch d ((w : S) * d) with ⟨u, hu⟩ | ⟨u, hu⟩
      · have h3 := Z_mul h1 u
        rw [← hu] at h3
        exact hs h3
      · have h3 : Z d ((↑w⁻¹ : S) * (d * u)) := by rw [← mul_assoc]; exact Z_mul h2 u
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at h3
        exact hs h3
    · have := (Z_unit_iff hch hd hdu hs w⁻¹ h2 ((w : S) * z)).mp
      rw [← mul_assoc, Units.inv_mul, one_mul] at this
      exact this hz
  · exact (Z_unit_iff hch hd hdu hs w h1 z).mpr hz

/-- **Key lemma** (G222r3 L2): for stable `d`, `Z d` is closed under left multiplication. -/
theorem Z_mul_left {d : S} (hd : d ≠ 0) (hdu : ¬ IsUnit d) (hs : ¬ Z d d) (r : S) {z : S}
    (hz : Z d z) : Z d (r * z) := by
  by_cases hr : IsUnit r
  · obtain ⟨w, rfl⟩ := hr
    exact Z_unit_mul hch hd hdu hs w hz
  · obtain ⟨w, hw⟩ := isUnit_one_add hch hr
    have h := Z_sub hch (Z_unit_mul hch hd hdu hs w hz) hz
    rwa [hw, add_mul, one_mul, add_sub_cancel_left] at h

omit [Nontrivial S] in
/-- **L4**: if `P` is prime, `c ∉ P` nilpotent and `d ∉ P` stable, then `Z d ⊄ P`. -/
theorem false_of_stable {P : TwoSidedIdeal S} (hP : IsPrimeIdeal P) {c d : S}
    (hc : IsNilpotent c) (hcP : c ∉ P) (hd : d ≠ 0) (hdP : d ∉ P) (hT : ∀ z, Z d z → z ∈ P) :
    False := by
  classical
  obtain ⟨m, hm⟩ := hc
  have hex : ∃ j, ∀ x : S, c ^ j * x * d = 0 := ⟨m, fun x => by simp [hm]⟩
  set j₀ := Nat.find hex with hj₀
  have hspec : ∀ x : S, c ^ j₀ * x * d = 0 := Nat.find_spec hex
  have hj0 : j₀ ≠ 0 := fun h => hd (by simpa [h] using hspec 1)
  obtain ⟨j, hj⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  have hmin : ¬ ∀ x : S, c ^ j * x * d = 0 := Nat.find_min hex (by omega)
  push Not at hmin
  obtain ⟨x, hx⟩ := hmin
  obtain ⟨x', hx'⟩ : ∃ x' : S, c * x' * d ∉ P := by
    by_contra h
    push Not at h
    rcases hP.2 c d h with h' | h'
    · exact hcP h'
    · exact hdP h'
  set e₀ := c * x' * d
  have hze : c ^ j * e₀ = 0 := by
    have : c ^ (j + 1) * x' * d = 0 := by rw [← hj]; exact hspec x'
    rw [pow_succ] at this
    simpa [e₀, mul_assoc] using this
  rcases hch e₀ (x * d) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkP : k ∉ P := by
      intro h
      apply hx'
      rw [hk]
      exact P.mul_mem_left _ _ h
    refine hkP (hT k ⟨c ^ j * x, hx, ?_⟩)
    calc c ^ j * x * d * k = c ^ j * (x * d * k) := by simp [mul_assoc]
      _ = 0 := by rw [← hk, hze]
  · apply hx
    calc c ^ j * x * d = c ^ j * (x * d) := by rw [mul_assoc]
      _ = 0 := by rw [hk, ← mul_assoc, hze, zero_mul]

end Nontrivial

end Chain

/-! ### Powers of a two-sided ideal -/

section Powers

/-- The product of two two-sided ideals. -/
def mulI (A B : TwoSidedIdeal S) : TwoSidedIdeal S :=
  TwoSidedIdeal.span {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}

theorem mul_mem_mulI {A B : TwoSidedIdeal S} {a b : S} (ha : a ∈ A) (hb : b ∈ B) :
    a * b ∈ mulI A B :=
  TwoSidedIdeal.subset_span ⟨a, ha, b, hb, rfl⟩

theorem mulI_induction {A B : TwoSidedIdeal S} {p : S → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hneg : ∀ x, p x → p (-x))
    (hgen : ∀ a ∈ A, ∀ b ∈ B, p (a * b)) {x : S} (hx : x ∈ mulI A B) : p x := by
  rw [mulI, TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure_absorbing] at hx
  · induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨a, ha, b, hb, rfl⟩ := hx; exact hgen a ha b hb
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd x y hx hy
    | neg x _ hx => exact hneg x hx
  · rintro r - ⟨a, ha, b, hb, rfl⟩
    exact ⟨r * a, A.mul_mem_left _ _ ha, b, hb, by rw [mul_assoc]⟩
  · rintro - r ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b * r, B.mul_mem_right _ _ hb, by rw [mul_assoc]⟩

theorem mulI_le_left (A B : TwoSidedIdeal S) : mulI A B ≤ A :=
  TwoSidedIdeal.span_le.mpr (by rintro - ⟨a, ha, b, -, rfl⟩; exact A.mul_mem_right _ _ ha)

theorem mulI_le_right (A B : TwoSidedIdeal S) : mulI A B ≤ B :=
  TwoSidedIdeal.span_le.mpr (by rintro - ⟨a, -, b, hb, rfl⟩; exact B.mul_mem_left _ _ hb)

theorem mulI_mono {A A' B B' : TwoSidedIdeal S} (hA : A ≤ A') (hB : B ≤ B') :
    mulI A B ≤ mulI A' B' :=
  TwoSidedIdeal.span_mono (by rintro - ⟨a, ha, b, hb, rfl⟩; exact ⟨a, hA ha, b, hB hb, rfl⟩)

theorem mulI_assoc (A B C : TwoSidedIdeal S) : mulI (mulI A B) C = mulI A (mulI B C) := by
  apply le_antisymm
  · refine TwoSidedIdeal.span_le.mpr ?_
    rintro - ⟨x, hx, c, hc, rfl⟩
    refine mulI_induction (p := fun x => x * c ∈ mulI A (mulI B C)) (by simp [zero_mem])
      (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy)
      (fun x hx => by rw [neg_mul]; exact neg_mem hx)
      (fun a ha b hb => by rw [mul_assoc]; exact mul_mem_mulI ha (mul_mem_mulI hb hc)) hx
  · refine TwoSidedIdeal.span_le.mpr ?_
    rintro - ⟨a, ha, y, hy, rfl⟩
    refine mulI_induction (p := fun y => a * y ∈ mulI (mulI A B) C) (by simp [zero_mem])
      (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
      (fun x hx => by rw [mul_neg]; exact neg_mem hx)
      (fun b hb c hc => by rw [← mul_assoc]; exact mul_mem_mulI (mul_mem_mulI ha hb) hc) hy

theorem mulI_top_left (A : TwoSidedIdeal S) : mulI ⊤ A = A :=
  le_antisymm (mulI_le_right _ _) fun a ha => by
    simpa using mul_mem_mulI (A := ⊤) (TwoSidedIdeal.mem_top (x := (1 : S))) ha

theorem mulI_top_right (A : TwoSidedIdeal S) : mulI A ⊤ = A :=
  le_antisymm (mulI_le_left _ _) fun a ha => by
    simpa using mul_mem_mulI (B := ⊤) ha (TwoSidedIdeal.mem_top (x := (1 : S)))

/-- `x ∈ A B` is `a y` with `y ∈ B` once every element of `A` is a right multiple of `a`. -/
theorem exists_eq_mul_of_mem_mulI {A B : TwoSidedIdeal S} {a : S}
    (hA : ∀ x ∈ A, ∃ u, x = a * u) {x : S} (hx : x ∈ mulI A B) : ∃ y ∈ B, x = a * y :=
  mulI_induction (p := fun x => ∃ y ∈ B, x = a * y) ⟨0, zero_mem _, by simp⟩
    (fun x y ⟨y₁, h₁, e₁⟩ ⟨y₂, h₂, e₂⟩ => ⟨y₁ + y₂, add_mem h₁ h₂, by rw [e₁, e₂, mul_add]⟩)
    (fun x ⟨y, h, e⟩ => ⟨-y, neg_mem h, by rw [e, mul_neg]⟩)
    (fun a' ha' b hb => by
      obtain ⟨u, rfl⟩ := hA a' ha'
      exact ⟨u * b, B.mul_mem_left _ _ hb, by rw [mul_assoc]⟩) hx

variable (P : TwoSidedIdeal S)

/-- `pw P n = Pⁿ`. -/
def pw : ℕ → TwoSidedIdeal S
  | 0 => ⊤
  | n + 1 => mulI (pw n) P

theorem pw_one : pw P 1 = P := mulI_top_left P

theorem pw_add (n k : ℕ) : pw P (n + k) = mulI (pw P n) (pw P k) := by
  induction k with
  | zero => exact (mulI_top_right _).symm
  | succ k ih =>
    change mulI (pw P (n + k)) P = mulI (pw P n) (mulI (pw P k) P)
    rw [ih, mulI_assoc]

theorem pw_succ_le (n : ℕ) : pw P (n + 1) ≤ pw P n := mulI_le_left _ _

theorem pw_anti {n m : ℕ} (h : n ≤ m) : pw P m ≤ pw P n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (pw_succ_le P _).trans ih

end Powers

/-! ### Bessenrodt–Brungs–Törner, Theorem 1.15 (specialised) -/

section BBT

variable (hch : RChain S) [Nontrivial S]
include hch

/-- **BBT 1.15(i)**: a nonzero two-sided ideal `A ⊆ A²` passes the squares test. -/
theorem mem_of_sq_mem_of_idem {A : TwoSidedIdeal S} {e₀ : S} (he₀ : e₀ ∈ A) (he₀0 : e₀ ≠ 0)
    (hA : A ≤ mulI A A) {a : S} (ha : a * a ∈ A) : a ∈ A := by
  by_contra haA
  have hdiv : ∀ x ∈ A, ∃ y ∈ A, x = a * y := fun x hx =>
    exists_eq_mul_of_mem_mulI (fun z hz => eq_mul_of_not_mem hch haA hz) (hA hx)
  obtain ⟨y, hyA, hy⟩ := hdiv _ ha
  obtain ⟨j, rfl⟩ := eq_mul_of_not_mem hch haA hyA
  have hj : ¬ IsUnit j := by
    rintro ⟨w, rfl⟩
    exact haA (by simpa [mul_assoc] using A.mul_mem_right _ (↑w⁻¹ : S) hyA)
  obtain ⟨v, hv⟩ := isUnit_one_sub hch hj
  have haa : a * a = 0 := by
    have h1 : a * a * (1 - j) = 0 := by
      have e : a * a * (1 - j) = a * a - a * (a * j) := by noncomm_ring
      rw [e, ← hy, sub_self]
    calc a * a = a * a * ((1 - j) * ↑v⁻¹) := by rw [← hv, Units.mul_inv, mul_one]
      _ = 0 := by rw [← mul_assoc, h1, zero_mul]
  obtain ⟨y₀, hy₀A, hy₀⟩ := hdiv _ he₀
  obtain ⟨u, rfl⟩ := eq_mul_of_not_mem hch haA hy₀A
  exact he₀0 (by rw [hy₀, ← mul_assoc, haa, zero_mul])

/-- **BBT 1.15(i),(ii) for a minimal prime**: a nonzero minimal prime `P` with some `c ∉ P`,
`c² ∈ P` is nilpotent; so some `0 ≠ e ∈ P` has `P e = 0`. -/
theorem exists_rann_of_minimal {P : TwoSidedIdeal S} (hP : Minimal IsPrimeIdeal P) {e₀ : S}
    (he₀ : e₀ ∈ P) (he₀0 : e₀ ≠ 0) {c : S} (hcP : c ∉ P) (hcc : c * c ∈ P) :
    ∃ e : S, e ≠ 0 ∧ e ∈ P ∧ ∀ p ∈ P, p * e = 0 := by
  classical
  have hPtop : P ≠ ⊤ := hP.1.1
  have hpwP : ∀ n, 1 ≤ n → pw P n ≤ P := fun n hn => (pw_anti P hn).trans (pw_one P).le
  -- a completely prime ideal below `P` swallows `P`, which contains `c * c`
  have hcp : ∀ A : TwoSidedIdeal S, A ≤ P → (∀ x, x * x ∈ A → x ∈ A) → False := by
    intro A hAP hsq
    have hAtop : A ≠ ⊤ := fun h => hPtop (top_le_iff.mp (h ▸ hAP))
    have hle := hP.2 (isPrimeIdeal_of_sq hch hAtop hsq) hAP
    exact hcP (hAP (hsq c (hle hcc)))
  by_cases hstrict : ∀ n, ¬ pw P n ≤ pw P (n + 1)
  · exfalso
    let D : TwoSidedIdeal S := .mk' {x | ∀ n, x ∈ pw P n} (fun n => zero_mem _)
      (fun hx hy n => add_mem (hx n) (hy n)) (fun hx n => neg_mem (hx n))
      (fun hy n => (pw P n).mul_mem_left _ _ (hy n)) (fun hx n => (pw P n).mul_mem_right _ _ (hx n))
    have hmemD : ∀ x, x ∈ D ↔ ∀ n, x ∈ pw P n := fun x => TwoSidedIdeal.mem_mk' ..
    refine hcp D (fun x hx => by simpa [pw_one] using (hmemD x).mp hx 1) fun x hx => ?_
    rw [hmemD] at hx ⊢
    by_contra hn
    push Not at hn
    obtain ⟨n, hxn⟩ := hn
    apply hstrict (n + n)
    intro z hz
    rw [pw_add] at hz
    obtain ⟨y, hy, rfl⟩ := exists_eq_mul_of_mem_mulI
      (fun w hw => eq_mul_of_not_mem hch hxn hw) hz
    obtain ⟨u, rfl⟩ := eq_mul_of_not_mem hch hxn hy
    rw [← mul_assoc]
    exact (pw P _).mul_mem_right _ _ (hx _)
  · push Not at hstrict
    obtain ⟨m, hm⟩ := hstrict
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · have h0 := hm
        change (⊤ : TwoSidedIdeal S) ≤ pw P (0 + 1) at h0
        rw [zero_add, pw_one] at h0
        exact absurd (top_le_iff.mp h0) hPtop
      · exact h
    have hstab : ∀ k, pw P m ≤ pw P (m + k) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        calc pw P m ≤ pw P (m + 1) := hm
          _ = mulI (pw P m) P := rfl
          _ ≤ mulI (pw P (m + k)) P := mulI_mono ih le_rfl
          _ = pw P (m + (k + 1)) := rfl
    by_cases hzero : ∃ x ∈ pw P m, x ≠ 0
    · exfalso
      obtain ⟨x, hx, hx0⟩ := hzero
      have hidem : pw P m ≤ mulI (pw P m) (pw P m) := by rw [← pw_add]; exact hstab m
      exact hcp (pw P m) (hpwP m hm1) fun a ha => mem_of_sq_mem_of_idem hch hx hx0 hidem ha
    · push Not at hzero
      have hex : ∃ n, ∀ x ∈ pw P n, x = 0 := ⟨m, hzero⟩
      set n₀ := Nat.find hex
      have hn₀ : ∀ x ∈ pw P n₀, x = 0 := Nat.find_spec hex
      have hn0 : n₀ ≠ 0 := fun h => one_ne_zero (hn₀ 1 (by rw [h]; exact TwoSidedIdeal.mem_top S))
      have hn1 : n₀ ≠ 1 := fun h => he₀0 (hn₀ e₀ (by rw [h, pw_one]; exact he₀))
      obtain ⟨k, hk⟩ : ∃ k, n₀ = k + 1 := Nat.exists_eq_succ_of_ne_zero hn0
      have hmin : ¬ ∀ x ∈ pw P k, x = 0 := Nat.find_min hex (by omega)
      push Not at hmin
      obtain ⟨e, he, he0⟩ := hmin
      refine ⟨e, he0, hpwP k (by omega) he, fun p hp => hn₀ _ ?_⟩
      rw [hk, add_comm, pw_add, pw_one]
      exact mul_mem_mulI hp he

end BBT

/-! ### The main theorem -/

/-- **A right chain, left nonsingular ring is 2-primal.** -/
theorem P_34_of_rChain (hch : RChain S) (hns : LNonsing S) : P_34 S := by
  classical
  intro P hP
  have hPtop : P ≠ ⊤ := hP.1.1
  have : Nontrivial S := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hPtop (by ext x; simp [Subsingleton.elim x 0, zero_mem])
  have hnil := fun x (hx : x ∈ P) => isNilpotent_of_mem_minimal hch hP hx
  -- every nilpotent element lies in `P`
  have key : ∀ c : S, IsNilpotent c → c ∈ P := by
    intro c₁ hc₁
    by_contra hc₁P
    -- pass to a power `c` with `c ∉ P`, `c² ∈ P`
    obtain ⟨c, hc, hcP, hcc⟩ : ∃ c : S, IsNilpotent c ∧ c ∉ P ∧ c * c ∈ P := by
      obtain ⟨m, hm⟩ := hc₁
      have hex : ∃ n, c₁ ^ n ∈ P := ⟨m, by rw [hm]; exact zero_mem _⟩
      set n₀ := Nat.find hex
      have hn₀ : c₁ ^ n₀ ∈ P := Nat.find_spec hex
      have hn0 : n₀ ≠ 0 := fun h => hPtop ((TwoSidedIdeal.one_mem_iff P).mp (by
        simpa [h] using hn₀))
      have hn1 : n₀ ≠ 1 := fun h => hc₁P (by simpa [h] using hn₀)
      obtain ⟨k, hk⟩ : ∃ k, n₀ = k + 1 := Nat.exists_eq_succ_of_ne_zero hn0
      refine ⟨c₁ ^ k, IsNilpotent.pow_of_pos ⟨m, hm⟩ (by omega),
        Nat.find_min hex (by omega), ?_⟩
      rw [← pow_add, show k + k = (k + 1) + (k - 1) by omega, pow_add, ← hk]
      exact P.mul_mem_right _ _ hn₀
    -- a stable `d` with `Z d ⊆ P`
    obtain ⟨d, hd0, hdu, hs, hT⟩ : ∃ d : S, d ≠ 0 ∧ ¬ IsUnit d ∧ ¬ Z d d ∧ ∀ z, Z d z → z ∈ P := by
      by_cases hP0 : ∃ e₀ ∈ P, e₀ ≠ 0
      · obtain ⟨e₀, he₀, he₀0⟩ := hP0
        obtain ⟨e, he0, heP, hPe⟩ := exists_rann_of_minimal hch hP he₀ he₀0 hcP hcc
        obtain ⟨b, hb0, hb⟩ := hns e he0
        have heZ : ¬ Z b e := fun ⟨x, hx, hxe⟩ => hx (hb x hxe)
        have hZP : ∀ z, Z b z → z ∈ P := fun z hz => by
          obtain ⟨u, rfl⟩ := eq_mul_of_not_Z hch heZ hz
          exact P.mul_mem_right _ _ heP
        have hbP : b ∉ P := fun h => hb0 (by simpa using hb 1 (by simpa using hPe b h))
        refine ⟨b, hb0, ?_, fun h => hbP (hZP b h), hZP⟩
        rintro ⟨w, rfl⟩
        exact heZ ⟨e * ↑w⁻¹, by simpa [mul_assoc] using he0, by simp [mul_assoc, hPe e heP]⟩
      · push Not at hP0
        have hc0 : c ≠ 0 := fun h => hcP (h ▸ zero_mem _)
        have hcc0 : c * c = 0 := hP0 _ hcc
        obtain ⟨b, hb0, hb⟩ := hns c hc0
        have hcZ : ¬ Z b c := fun ⟨x, hx, hxc⟩ => hx (hb x hxc)
        -- `c (S z) ⊆ c c S ⊆ P` for `S z ⊆ Z b`
        have hcz : ∀ z, (∀ r, Z b (r * z)) → z ∈ P := by
          intro z hz
          rcases hP.1.2 c z (fun r => by
            obtain ⟨u, hu⟩ := eq_mul_of_not_Z hch hcZ (hz r)
            rw [mul_assoc, hu, ← mul_assoc]
            exact P.mul_mem_right _ _ hcc) with h | h
          · exact absurd h hcP
          · exact h
        obtain ⟨s, hsb⟩ : ∃ s, ¬ Z b (s * b) := by
          by_contra h
          push Not at h
          exact hb0 (hP0 b (hcz b h))
        have hd0 : s * b ≠ 0 := fun h => hsb (h ▸ Z_zero hb0)
        have hdu : ¬ IsUnit (s * b) := by
          rintro ⟨w, hw⟩
          exact hcZ (Z_of_mul_left (s := s) ⟨c * ↑w⁻¹,
            by rw [← hw, mul_assoc, Units.inv_mul, mul_one]; exact hc0,
            by rw [← hw, mul_assoc c, Units.inv_mul, mul_one, hcc0]⟩)
        have hs' : ¬ Z (s * b) (s * b) := fun h => hsb (Z_of_mul_left h)
        exact ⟨s * b, hd0, hdu, hs', fun z hz => hcz z fun r => Z_of_mul_left
          (Z_mul_left hch hd0 hdu hs' r hz)⟩
    exact false_of_stable hch hP.1 hc hcP hd0
      (fun h => not_isNilpotent_of_stable hd0 hs (hnil d h)) hT
  refine isPrime_of_sq hch hPtop fun x hx => key x ?_
  obtain ⟨m, hm⟩ := hnil _ hx
  exact ⟨2 * m, by rw [pow_mul, sq, hm]⟩

end DartLean.ChainTwoPrimal
