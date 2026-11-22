module

public import DartLean.Slop.Rings.R_220.GhostImage
public import DartLean.Slop.Dimension.FlatDimensionVNRQuotient
public import DartLean.Slop.Dimension.FlatDimensionChangeOfRings
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.EReal.Inv

@[expose] public section

/-! # `R_220` has infinite weak global dimension

Notation: `O`/`E` are the odd/even indices; `t = 2 − e₂` (ghost `2` on `O`, `0` on `E`) and
`e₂` (ghost `2` on `E`, `0` on `O`).

* `Iod = {x | ψ = 0 on E}`, `Jev = {x | ψ = 0 on O}`, `Kev = {x | 2 ∣ ψ}`.
* `Iod ≅ R ⧸ Jev` via `r ↦ r t` (halving, `exists_mul_t_eq`); `Kev ≅ Iod × Jev`
  (`exists_split`); `R ⧸ Kev` is Boolean, hence von Neumann regular.
* `A := R ⧸ Iod` embeds in `Jev` via `r ↦ r e₂`; the cokernel `Q` is killed by `Kev`
  (`exists_mul_e2_eq`), so `fd Q ≤ fd (R ⧸ Kev)`
  (`FlatDimVNR.hasFlatDimensionLT_of_vonNeumannRegular_quotient`).
* `R ⧸ Jev` is not flat (`e₂ · 1 = 0` would need `1 ∈ ann(e₂) + Jev ⊆ Kev`).

If `f` is least with `fd Jev < f + 1`, then `fd (R ⧸ Jev), fd Iod, fd Kev < f + 2`,
`fd (R ⧸ Kev), fd Q < f + 3`, hence (`0 → A → Jev → Q → 0`) `fd A < f + 2`, hence
(`0 → Iod → R → A → 0`) `fd (R ⧸ Jev) = fd Iod < f + 1`, hence `fd Jev < f` (or `R ⧸ Jev` flat
when `f = 0`): a contradiction. So `w.gl.dim R_220 = ∞`.
-/

namespace DartLean

namespace R_220

open CategoryTheory FlatDimVNR

theorem ite_pos' {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-! ### The ideals -/

/-- Elements whose ghost coordinates vanish at even indices. -/
def Iod : Ideal R_220 where
  carrier := {x | ∀ n : ℕ+, 2 ∣ (n : ℕ) → ψ n x = 0}
  add_mem' := fun {a b} ha hb n hn ↦ by rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' := fun n _ ↦ map_zero _
  smul_mem' := fun c x hx n hn ↦ by rw [smul_eq_mul, map_mul, hx n hn, mul_zero]

/-- Elements whose ghost coordinates vanish at odd indices. -/
def Jev : Ideal R_220 where
  carrier := {x | ∀ n : ℕ+, ¬ 2 ∣ (n : ℕ) → ψ n x = 0}
  add_mem' := fun {a b} ha hb n hn ↦ by rw [map_add, ha n hn, hb n hn, add_zero]
  zero_mem' := fun n _ ↦ map_zero _
  smul_mem' := fun c x hx n hn ↦ by rw [smul_eq_mul, map_mul, hx n hn, mul_zero]

/-- Elements with all ghost coordinates even. -/
def Kev : Ideal R_220 where
  carrier := {x | ∀ n : ℕ+, (2 : ℤ) ∣ ψ n x}
  add_mem' := fun {a b} ha hb n ↦ by rw [map_add]; exact dvd_add (ha n) (hb n)
  zero_mem' := fun n ↦ by rw [map_zero]; exact dvd_zero _
  smul_mem' := fun c x hx n ↦ by rw [smul_eq_mul, map_mul]; exact (hx n).mul_left _

theorem mem_Iod {x : R_220} : x ∈ Iod ↔ ∀ n : ℕ+, 2 ∣ (n : ℕ) → ψ n x = 0 := Iff.rfl

theorem mem_Jev {x : R_220} : x ∈ Jev ↔ ∀ n : ℕ+, ¬ 2 ∣ (n : ℕ) → ψ n x = 0 := Iff.rfl

theorem mem_Kev {x : R_220} : x ∈ Kev ↔ ∀ n : ℕ+, (2 : ℤ) ∣ ψ n x := Iff.rfl

theorem ψ_e2 (n : ℕ+) : ψ n (e 2) = if 2 ∣ (n : ℕ) then 2 else 0 := by
  rw [ψ_e n (by norm_num)]; norm_num

theorem ψ_t (n : ℕ+) : ψ n (2 - e 2) = if 2 ∣ (n : ℕ) then 0 else 2 := by
  rw [map_sub, ψ_e2, map_ofNat]; split_ifs <;> norm_num

/-! ### Parity facts -/

theorem two_ne_of_prime_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ p * m ↔ 2 ∣ m := by
  refine ⟨fun h ↦ ?_, fun h ↦ dvd_mul_of_dvd_right h p⟩
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm hp2
  · exact h

/-- `ψ (2m) ≡ ψ m (mod 2)`. -/
theorem two_dvd_ψ_two_mul_sub (a : R_220) {n m : ℕ+} (hnm : (n : ℕ) = 2 * m) :
    (2 : ℤ) ∣ ψ n a - ψ m a := by
  have := ψ_sub_ψ_div_dvd a Nat.prime_two hnm
  exact_mod_cast this

theorem two_dvd_ψ_of_mem_Jev {y : R_220} (hy : y ∈ Jev) (n : ℕ+) : (2 : ℤ) ∣ ψ n y := by
  induction hk : (n : ℕ) using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst hk
    by_cases h2 : 2 ∣ (n : ℕ)
    · obtain ⟨m, hm⟩ := h2
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
      have h := two_dvd_ψ_two_mul_sub y (m := ⟨m, hm0⟩) hm
      have := ih m (by omega) ⟨m, hm0⟩ rfl
      have := dvd_add h this
      rwa [sub_add_cancel] at this
    · rw [hy n h2]; exact dvd_zero _

theorem two_dvd_ψ_of_mem_Iod {x : R_220} (hx : x ∈ Iod) (n : ℕ+) : (2 : ℤ) ∣ ψ n x := by
  by_cases h2 : 2 ∣ (n : ℕ)
  · rw [hx n h2]; exact dvd_zero _
  · have h := two_dvd_ψ_two_mul_sub x (n := 2 * n) (m := n) (by rw [PNat.mul_coe]; rfl)
    rw [hx (2 * n) (by rw [PNat.mul_coe]; exact dvd_mul_right _ _), zero_sub, dvd_neg] at h
    exact h

theorem Iod_le_Kev : Iod ≤ Kev := fun _ hx ↦ two_dvd_ψ_of_mem_Iod hx

theorem Jev_le_Kev : Jev ≤ Kev := fun _ hy ↦ two_dvd_ψ_of_mem_Jev hy

/-- `p^e` is coprime to `2` for an odd prime `p`. -/
theorem isCoprime_pow_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) 2 := by
  have : Nat.Coprime (p ^ e) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h := Nat.isCoprime_iff_coprime.2 this
  push_cast at h
  exact h

/-- Halving preserves a divisibility by a number coprime to `2`. -/
theorem dvd_half_sub {c a b : ℤ} (hc : IsCoprime c 2) (ha : (2 : ℤ) ∣ a) (hb : (2 : ℤ) ∣ b)
    (h : c ∣ a - b) : c ∣ a / 2 - b / 2 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [← mul_sub] at h
  exact hc.dvd_of_dvd_mul_left h

/-! ### Constructions by Dwork's lemma -/

/-- The odd part of `n`. -/
def oddPart (n : ℕ+) : ℕ+ := ⟨ordCompl[2] (n : ℕ), Nat.ordCompl_pos 2 n.ne_zero⟩

theorem oddPart_coe (n : ℕ+) : (oddPart n : ℕ) = ordCompl[2] (n : ℕ) := rfl

theorem not_two_dvd_oddPart (n : ℕ+) : ¬ 2 ∣ (oddPart n : ℕ) :=
  Nat.not_dvd_ordCompl Nat.prime_two n.ne_zero

theorem oddPart_of_odd {n : ℕ+} (hn : ¬ 2 ∣ (n : ℕ)) : oddPart n = n :=
  PNat.eq ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr hn))

theorem oddPart_two_mul {n m : ℕ+} (hnm : (n : ℕ) = 2 * m) : oddPart n = oddPart m := by
  apply PNat.eq
  rw [oddPart_coe, oddPart_coe, hnm, Nat.ordCompl_mul]
  have : ordCompl[2] 2 = 1 := by
    simpa using Nat.ordCompl_self_pow (k := 1) Nat.prime_two
  rw [this, one_mul]

theorem oddPart_odd_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n m : ℕ+}
    (hnm : (n : ℕ) = p * m) : (oddPart n : ℕ) = p * oddPart m := by
  rw [oddPart_coe, oddPart_coe, hnm, Nat.ordCompl_mul]
  have : ¬ 2 ∣ p := fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
  rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).2 (Or.inr this)]

theorem factorization_oddPart {p : ℕ} (hp2 : p ≠ 2) (m : ℕ+) :
    (oddPart m : ℕ).factorization p = (m : ℕ).factorization p := by
  rw [oddPart_coe, Nat.factorization_ordCompl, Finsupp.erase_ne hp2]

/-- **Halving**: every `x ∈ Iod` is a multiple of `t = 2 − e₂`. -/
theorem exists_mul_t_eq {x : R_220} (hx : x ∈ Iod) : ∃ z : R_220, z * (2 - e 2) = x := by
  let g : ℕ+ → ℤ := fun n ↦ ψ (oddPart n) x / 2
  have hg : ∀ (p : ℕ) (m n : ℕ+), p.Prime → (n : ℕ) = p * m →
      (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ g n - g m := by
    intro p m n hp hnm
    by_cases hp2 : p = 2
    · subst hp2
      simp only [g, oddPart_two_mul hnm, sub_self]
      exact dvd_zero _
    · have h := ψ_sub_ψ_dvd_pow x hp (n := oddPart n) (m := oddPart m)
        (oddPart_odd_mul hp hp2 hnm) (Nat.ordProj_dvd _ p)
      rw [factorization_oddPart hp2] at h
      exact dvd_half_sub (isCoprime_pow_two hp hp2 _) (two_dvd_ψ_of_mem_Iod hx _)
        (two_dvd_ψ_of_mem_Iod hx _) h
  obtain ⟨z, hz⟩ := exists_ψ_eq g hg
  refine ⟨z, eq_of_ψ_eq fun n ↦ ?_⟩
  rw [map_mul, hz, ψ_t]
  by_cases h2 : 2 ∣ (n : ℕ)
  · rw [ite_pos' h2, mul_zero, hx n h2]
  · rw [ite_neg' h2]
    simp only [g, oddPart_of_odd h2]
    exact Int.ediv_mul_cancel (two_dvd_ψ_of_mem_Iod hx n)

/-- **Splitting**: every `x ∈ Kev` is `u + v` with `u ∈ Iod`, `v ∈ Jev`. -/
theorem exists_split {x : R_220} (hx : x ∈ Kev) : ∃ u ∈ Iod, x - u ∈ Jev := by
  classical
  let g : ℕ+ → ℤ := fun n ↦ if 2 ∣ (n : ℕ) then 0 else ψ n x
  have hg : ∀ (p : ℕ) (m n : ℕ+), p.Prime → (n : ℕ) = p * m →
      (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ g n - g m := by
    intro p m n hp hnm
    have hn2 : 2 ∣ (n : ℕ) ↔ 2 ∣ (m : ℕ) ∨ p = 2 := by
      rw [hnm]
      constructor
      · intro h
        rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h with h | h
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm
        · exact Or.inl h
      · rintro (h | rfl)
        · exact dvd_mul_of_dvd_right h p
        · exact dvd_mul_right _ _
    by_cases hp2 : p = 2
    · subst hp2
      have hn : 2 ∣ (n : ℕ) := hn2.2 (Or.inr rfl)
      by_cases hm : 2 ∣ (m : ℕ)
      · simp [g, hn, hm]
      · simp only [g, hn, hm, ite_true, ite_false, zero_sub, dvd_neg]
        rw [Nat.factorization_eq_zero_of_not_dvd hm, zero_add, pow_one]
        exact_mod_cast hx m
    · by_cases hm : 2 ∣ (m : ℕ)
      · simp [g, hn2.2 (Or.inl hm), hm]
      · have hn : ¬ 2 ∣ (n : ℕ) := fun h ↦ (hn2.1 h).elim hm hp2
        simp only [g, hn, hm, ite_false]
        exact ψ_sub_ψ_dvd_pow x hp hnm (Nat.ordProj_dvd _ p)
  obtain ⟨u, hu⟩ := exists_ψ_eq g hg
  refine ⟨u, fun n hn ↦ by rw [hu]; simp [g, hn], fun n hn ↦ ?_⟩
  rw [map_sub, hu]
  simp [g, hn]

/-- **`Kev · Jev ⊆ R e₂`.** -/
theorem exists_mul_e2_eq {k y : R_220} (hk : k ∈ Kev) (hy : y ∈ Jev) :
    ∃ z : R_220, z * e 2 = k * y := by
  classical
  set w := k * y with hw
  have hw2 : ∀ n, (2 : ℤ) ∣ ψ n w := fun n ↦ by rw [hw, map_mul]; exact (hk n).mul_right _
  have hw4 : ∀ n, (4 : ℤ) ∣ ψ n w := fun n ↦ by
    rw [hw, map_mul, show (4 : ℤ) = 2 * 2 by norm_num]
    exact mul_dvd_mul (hk n) (two_dvd_ψ_of_mem_Jev hy n)
  let g : ℕ+ → ℤ := fun n ↦ if 2 ∣ (n : ℕ) then ψ n w / 2 else 0
  have hg : ∀ (p : ℕ) (m n : ℕ+), p.Prime → (n : ℕ) = p * m →
      (p : ℤ) ^ ((m : ℕ).factorization p + 1) ∣ g n - g m := by
    intro p m n hp hnm
    by_cases hp2 : p = 2
    · subst hp2
      have hn : 2 ∣ (n : ℕ) := hnm ▸ dvd_mul_right _ _
      by_cases hm : 2 ∣ (m : ℕ)
      · simp only [g, hn, hm, ite_true]
        -- `2^{v+2} ∣ ψ_n w − ψ_m w`, then halve.
        set v := (m : ℕ).factorization 2
        have hy1 := ψ_sub_ψ_dvd_pow y Nat.prime_two hnm (Nat.ordProj_dvd (m : ℕ) 2)
        have hk1 := ψ_sub_ψ_dvd_pow k Nat.prime_two hnm (Nat.ordProj_dvd (m : ℕ) 2)
        push_cast at hy1 hk1
        have hdiff : ψ n w - ψ m w =
            ψ n k * (ψ n y - ψ m y) + (ψ n k - ψ m k) * ψ m y := by
          rw [hw, map_mul, map_mul]; ring
        have h4 : (2 : ℤ) * 2 ^ (v + 1) ∣ ψ n w - ψ m w := by
          rw [hdiff]
          have hsec := mul_dvd_mul (two_dvd_ψ_of_mem_Jev hy m) hk1
          rw [mul_comm (ψ m y)] at hsec
          exact dvd_add (mul_dvd_mul (hk n) hy1) hsec
        obtain ⟨a', ha'⟩ := hw2 n
        obtain ⟨b', hb'⟩ := hw2 m
        rw [ha', hb', ← mul_sub] at h4
        rw [ha', hb', Int.mul_ediv_cancel_left _ two_ne_zero,
          Int.mul_ediv_cancel_left _ two_ne_zero]
        push_cast
        exact (mul_dvd_mul_iff_left two_ne_zero).1 h4
      · simp only [g, hn, hm, ite_true, ite_false, sub_zero]
        rw [Nat.factorization_eq_zero_of_not_dvd hm, zero_add, pow_one]
        obtain ⟨c, hc⟩ := hw4 n
        rw [hc, show (4 : ℤ) = 2 * 2 by norm_num, mul_assoc, Int.mul_ediv_cancel_left _
          two_ne_zero]
        push_cast
        exact dvd_mul_right _ _
    · have hpar : 2 ∣ (n : ℕ) ↔ 2 ∣ (m : ℕ) := hnm ▸ two_ne_of_prime_dvd hp hp2
      by_cases hm : 2 ∣ (m : ℕ)
      · simp only [g, hpar.2 hm, hm, ite_true]
        exact dvd_half_sub (isCoprime_pow_two hp hp2 _) (hw2 n) (hw2 m)
          (ψ_sub_ψ_dvd_pow w hp hnm (Nat.ordProj_dvd _ p))
      · simp [g, hm, mt hpar.1 hm]
  obtain ⟨z, hz⟩ := exists_ψ_eq g hg
  refine ⟨z, eq_of_ψ_eq fun n ↦ ?_⟩
  rw [map_mul, hz, ψ_e2]
  by_cases h2 : 2 ∣ (n : ℕ)
  · simp only [g, h2, ite_true]
    exact Int.ediv_mul_cancel (hw2 n)
  · simp only [g, h2, ite_false, mul_zero]
    rw [hw, map_mul, hy n h2, mul_zero]

/-! ### Module-theoretic consequences -/

/-- `R ⧸ Kev` is Boolean, hence von Neumann regular. -/
theorem isVonNeumannRegular_quotient_Kev : IsVonNeumannRegular (R_220 ⧸ Kev) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨1, ?_⟩
  rw [mul_one, ← map_mul, Ideal.Quotient.eq]
  intro n
  rw [map_sub, map_mul]
  have := (Int.even_mul_pred_self (ψ n x)).two_dvd
  have h : ψ n x - ψ n x * ψ n x = -(ψ n x * (ψ n x - 1)) := by ring
  rw [h]
  exact dvd_neg.2 this

/-- `R ⧸ Jev` is not flat. -/
theorem not_flat_quotient_Jev : ¬ Module.Flat R_220 (R_220 ⧸ Jev) := by
  intro hfl
  have he2 : e 2 ∈ Jev := fun n hn ↦ by rw [ψ_e2, ite_neg' hn]
  have hrel : ∑ i : Unit, (fun _ ↦ e 2) i • (fun _ ↦ (Ideal.Quotient.mk Jev 1)) i = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
      Ideal.Quotient.eq_zero_iff_mem]
    exact he2
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  let ρ : R_220 →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp (ψ 1)
  have hρJ : ∀ x ∈ Jev, ρ x = 0 := fun x hx ↦ by
    simp [ρ, hx 1 (by norm_num)]
  let ρ' : R_220 ⧸ Jev →+* ZMod 2 := Ideal.Quotient.lift Jev ρ hρJ
  have haj : ∀ j, ρ (a () j) = 0 := fun j ↦ by
    have h0 : e 2 * a () j = 0 := by simpa using ha j
    have h2 : ψ 2 (a () j) = 0 := by
      have := congrArg (ψ 2) h0
      rw [map_mul, ψ_e2, map_zero] at this
      simpa using this
    have hd := two_dvd_ψ_two_mul_sub (a () j) (n := 2) (m := 1) rfl
    rw [h2, zero_sub, dvd_neg] at hd
    simp only [ρ, RingHom.comp_apply, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by exact_mod_cast hd)
  have h1 := congrArg ρ' (hx ())
  simp only [ρ', map_one, map_sum] at h1
  have : ∀ j, Ideal.Quotient.lift Jev ρ hρJ (a () j • y j) = 0 := fun j ↦ by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul, Ideal.Quotient.lift_mk,
      haj j, zero_mul]
  simp only [this, Finset.sum_const_zero] at h1
  exact one_ne_zero h1

/-- `Iod ≅ R ⧸ Jev`, via `r ↦ r t`. -/
noncomputable def iodEquiv : (R_220 ⧸ Jev) ≃ₗ[R_220] Iod := by
  let φ : R_220 →ₗ[R_220] Iod :=
    (LinearMap.mulRight R_220 (2 - e 2)).codRestrict Iod fun r ↦ mem_Iod.2 fun n hn ↦ by
      rw [LinearMap.mulRight_apply, map_mul, ψ_t, ite_pos' hn, mul_zero]
  have hsurj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
    obtain ⟨z, hz⟩ := exists_mul_t_eq hx
    exact ⟨z, Subtype.ext hz⟩
  have hker : LinearMap.ker φ = Jev := by
    ext r
    rw [LinearMap.mem_ker]
    constructor
    · intro h n hn
      have := congrArg (fun x : Iod ↦ ψ n (x : R_220)) h
      simp only [φ, LinearMap.codRestrict_apply, LinearMap.mulRight_apply, map_mul, ψ_t,
        ite_neg' hn, ZeroMemClass.coe_zero, map_zero] at this
      exact (mul_eq_zero.1 this).resolve_right two_ne_zero
    · intro h
      apply Subtype.ext
      refine eq_of_ψ_eq fun n ↦ ?_
      simp only [φ, LinearMap.codRestrict_apply, LinearMap.mulRight_apply, map_mul, ψ_t,
        ZeroMemClass.coe_zero, map_zero]
      by_cases hn : 2 ∣ (n : ℕ)
      · rw [ite_pos' hn, mul_zero]
      · rw [h n hn, zero_mul]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

/-- `Kev ≅ Iod × Jev`. -/
noncomputable def kevEquiv : (Iod × Jev) ≃ₗ[R_220] Kev := by
  let φ : (Iod × Jev) →ₗ[R_220] Kev :=
    (Iod.subtype.coprod Jev.subtype).codRestrict Kev fun uv ↦ by
      simp only [LinearMap.coprod_apply, Submodule.subtype_apply]
      exact Kev.add_mem (Iod_le_Kev uv.1.property) (Jev_le_Kev uv.2.property)
  refine LinearEquiv.ofBijective φ ⟨fun uv uv' h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have h' : (uv.1 : R_220) + uv.2 = uv'.1 + uv'.2 := congrArg Subtype.val h
    have h1 : (uv.1 : R_220) = uv'.1 := eq_of_ψ_eq fun n ↦ by
      have := congrArg (ψ n) h'
      rw [map_add, map_add] at this
      by_cases hn : 2 ∣ (n : ℕ)
      · rw [uv.1.property n hn, uv'.1.property n hn]
      · rwa [uv.2.property n hn, uv'.2.property n hn, add_zero, add_zero] at this
    have h2 : (uv.2 : R_220) = uv'.2 := by rw [h1] at h'; exact add_left_cancel h'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · obtain ⟨u, hu, hxu⟩ := exists_split hx
    refine ⟨(⟨u, hu⟩, ⟨x - u, hxu⟩), Subtype.ext ?_⟩
    simp [φ]

/-- `r ↦ r e₂`, into `Jev`. -/
noncomputable def mulE2 : R_220 →ₗ[R_220] Jev :=
  (LinearMap.mulRight R_220 (e 2)).codRestrict Jev fun r ↦ mem_Jev.2 fun n hn ↦ by
    rw [LinearMap.mulRight_apply, map_mul, ψ_e2, ite_neg' hn, mul_zero]

theorem ker_mulE2 : LinearMap.ker mulE2 = Iod := by
  ext r
  rw [LinearMap.mem_ker]
  constructor
  · intro h n hn
    have := congrArg (fun x : Jev ↦ ψ n (x : R_220)) h
    simp only [mulE2, LinearMap.codRestrict_apply, LinearMap.mulRight_apply, map_mul, ψ_e2,
      ite_pos' hn, ZeroMemClass.coe_zero, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right two_ne_zero
  · intro h
    apply Subtype.ext
    refine eq_of_ψ_eq fun n ↦ ?_
    simp only [mulE2, LinearMap.codRestrict_apply, LinearMap.mulRight_apply, map_mul, ψ_e2,
      ZeroMemClass.coe_zero, map_zero]
    by_cases hn : 2 ∣ (n : ℕ)
    · rw [h n hn, zero_mul]
    · rw [ite_neg' hn, mul_zero]

/-- The cokernel of `R ⧸ Iod ↪ Jev`. -/
abbrev Qmod : Type := Jev ⧸ LinearMap.range mulE2

/-- `Kev` kills `Qmod`. -/
theorem Kev_smul_Qmod (a : R_220) (ha : a ∈ Kev) (q : Qmod) : a • q = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  obtain ⟨z, hz⟩ := exists_mul_e2_eq ha y.property
  exact ⟨z, Subtype.ext (by simp [mulE2, hz])⟩

/-! ### The dimension count -/

open FlatChangeOfRings in
/-- **`R_220` has infinite weak global dimension.** -/
theorem weakGlobalDim_eq_top : weakGlobalDim R_220 = ⊤ := by
  by_contra hne
  obtain ⟨d, hd⟩ := exists_natCast_ge_of_ne_top hne
  have hall := (weakGlobalDim_le_natCast_iff R_220 d).mp hd
  obtain ⟨f, hf, hmin⟩ : ∃ f, HasFlatDimensionLT (f + 1) (ModuleCat.of R_220 Jev) ∧
      ∀ g < f, ¬ HasFlatDimensionLT (g + 1) (ModuleCat.of R_220 Jev) := by
    classical
    have hex : ∃ f, HasFlatDimensionLT (f + 1) (ModuleCat.of R_220 Jev) := ⟨d, hall _⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun g hg ↦ Nat.find_min hex hg⟩
  have hR : ∀ n, HasFlatDimensionLT (n + 1) (ModuleCat.of R_220 R_220) := fun n ↦
    hasFlatDimensionLT_of_isFlat ((isFlat_iff_flat R_220).mpr inferInstance) n
  -- `fd (R ⧸ Jev) < f + 2`, `fd Iod < f + 2`, `fd Jev < f + 2`.
  have h1 : HasFlatDimensionLT (f + 2) (ModuleCat.of R_220 (R_220 ⧸ Jev)) :=
    hasFlatDimensionLT_quotient Jev (f + 1) hf
  have h2 : HasFlatDimensionLT (f + 2) (ModuleCat.of R_220 Iod) :=
    hasFlatDimensionLT_of_iso _ iodEquiv.toModuleIso h1
  have hJ2 : HasFlatDimensionLT (f + 2) (ModuleCat.of R_220 Jev) :=
    hasFlatDimensionLT_of_ge _ (f + 1) (f + 2) (by omega) hf
  -- `fd Kev < f + 2`.
  have h3' : HasFlatDimensionLT (f + 1 + 1) (ModuleCat.of R_220 (Iod × Jev)) :=
    hasFlatDimensionLT_middle (LinearMap.inl R_220 Iod Jev) (LinearMap.snd R_220 Iod Jev)
      LinearMap.inl_injective (Function.Exact.inl_snd) LinearMap.snd_surjective (f + 1) h2 hJ2
  have h3 : HasFlatDimensionLT (f + 2) (ModuleCat.of R_220 Kev) :=
    hasFlatDimensionLT_of_iso _ kevEquiv.toModuleIso h3'
  -- `fd (R ⧸ Kev) < f + 3`, `fd Q < f + 3`.
  have h4 : HasFlatDimensionLT (f + 2 + 1) (ModuleCat.of R_220 (R_220 ⧸ Kev)) :=
    hasFlatDimensionLT_quotient Kev (f + 2) h3
  have h5 : HasFlatDimensionLT (f + 2 + 1) (ModuleCat.of R_220 Qmod) :=
    hasFlatDimensionLT_of_vonNeumannRegular_quotient Kev isVonNeumannRegular_quotient_Kev Qmod
      Kev_smul_Qmod (f + 2) h4
  -- `0 → R ⧸ Iod → Jev → Q → 0` gives `fd (R ⧸ Iod) < f + 2`.
  let ι : (R_220 ⧸ Iod) →ₗ[R_220] Jev := Iod.liftQ mulE2 ker_mulE2.ge
  have hι : Function.Injective ι :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ ker_mulE2.le)
  have hιex : Function.Exact ι (LinearMap.range mulE2).mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_liftQ]
  have h6 : HasFlatDimensionLT (f + 1 + 1) (ModuleCat.of R_220 (R_220 ⧸ Iod)) :=
    hasFlatDimensionLT_of_exact ι _ hι hιex (Submodule.mkQ_surjective _) (f + 1) hJ2 h5
  -- `0 → Iod → R → R ⧸ Iod → 0` gives `fd Iod < f + 1`, so `fd (R ⧸ Jev) < f + 1`.
  have h7 : HasFlatDimensionLT (f + 1) (ModuleCat.of R_220 Iod) :=
    hasFlatDimensionLT_of_exact Iod.subtype Iod.mkQ (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_mkQ Iod) (Submodule.mkQ_surjective _) f (hR f) h6
  have h8 : HasFlatDimensionLT (f + 1) (ModuleCat.of R_220 (R_220 ⧸ Jev)) :=
    hasFlatDimensionLT_of_iso _ iodEquiv.symm.toModuleIso h7
  rcases f with _ | g
  · exact not_flat_quotient_Jev ((hasFlatDimensionLT_one_iff _).mp h8)
  · exact hmin g (Nat.lt_succ_self g)
      (hasFlatDimensionLT_of_exact Jev.subtype Jev.mkQ (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_mkQ Jev) (Submodule.mkQ_surjective _) g (hR g) h8)

end R_220

end DartLean
