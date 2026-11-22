module

public import DartLean.Slop.Rings.R_127.Def
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section

namespace DartLean

universe u

/-! # The total-degree order on `K[[x, y]] = K⟦x⟧⟦y⟧`

`HasOrd N a` says that every monomial `xⁱyʲ` of `a` with `i + j < N` has coefficient `0`, i.e.
`a ∈ (x, y)ᴺ`.  Transporting along `MvPowerSeries.optionEquivLeft` identifies it with
`N ≤ order a` for the total order of `MvPowerSeries (Option Unit) K`, whose multiplicativity
(`MvPowerSeries.order_mul`) gives:

* `HasOrd m a → HasOrd n b → HasOrd (m + n) (a * b)`;
* `HasOrd (k·n) (aᵏ) → HasOrd n a` (`k ≥ 1`);
* `HasOrd (N + 1) (a * b) → HasOrd N a` when `b` has a nonzero coefficient in degree `≤ 1`. -/

namespace R_127.Ord

open R_127.Core

variable {k : Type u} [Field k]

/-- `K[[x, y]]` as `MvPowerSeries (Option Unit) K` (`none ↦ y`, `some () ↦ x`). -/
noncomputable def E (k : Type u) [Field k] : MvPowerSeries (Option Unit) k ≃+* A k :=
  (MvPowerSeries.optionEquivLeft Unit k).toRingEquiv

theorem coeff_E_symm (a : A k) (d : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff d ((E k).symm a) =
      PowerSeries.coeff (d (some ())) (PowerSeries.coeff (d none) a) := by
  have h := MvPowerSeries.coeff_coeff_optionEquivLeft ((E k).symm a) (d none)
    (Finsupp.single () (d (some ())))
  have he : (MvPowerSeries.optionEquivLeft Unit k) ((E k).symm a) = a := (E k).apply_symm_apply a
  rw [he] at h
  have hd : (Finsupp.single () (d (some ()))).optionElim (d none) = d := by
    ext t; rcases t with _ | ⟨⟩ <;> simp
  rw [hd] at h
  rw [← h]
  rfl

theorem degree_eq (d : Option Unit →₀ ℕ) : d.degree = d none + d (some ()) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]
  simp

/-- `a ∈ (x, y)ᴺ`: no monomial of total degree `< N`. -/
def HasOrd (N : ℕ) (a : A k) : Prop :=
  ∀ i j : ℕ, i + j < N → PowerSeries.coeff i (PowerSeries.coeff j a) = 0

/-- The total order of `a`. -/
noncomputable def ord (a : A k) : ℕ∞ := ((E k).symm a).order

theorem hasOrd_iff (N : ℕ) (a : A k) : HasOrd N a ↔ (N : ℕ∞) ≤ ord a := by
  constructor
  · intro h
    refine MvPowerSeries.le_order fun d hd => ?_
    rw [coeff_E_symm]
    rw [degree_eq] at hd
    exact h _ _ (by rw [add_comm]; exact_mod_cast hd)
  · intro h i j hij
    have hc := MvPowerSeries.coeff_of_lt_order (f := (E k).symm a)
      (d := Finsupp.single none j + Finsupp.single (some ()) i)
      (lt_of_lt_of_le (by
        rw [degree_eq]
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, reduceCtorEq,
          not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, zero_add]
        exact_mod_cast (by omega : j + i < N)) h)
    rw [coeff_E_symm] at hc
    simpa using hc

theorem ord_mul (a b : A k) : ord (a * b) = ord a + ord b := by
  simp only [ord, map_mul]
  exact MvPowerSeries.order_mul _ _

theorem HasOrd.mul {m n : ℕ} {a b : A k} (ha : HasOrd m a) (hb : HasOrd n b) :
    HasOrd (m + n) (a * b) := by
  rw [hasOrd_iff] at *
  rw [ord_mul, Nat.cast_add]
  exact add_le_add ha hb

theorem HasOrd.mul_left {n : ℕ} (c : A k) {a : A k} (ha : HasOrd n a) : HasOrd n (c * a) := by
  simpa using (show HasOrd 0 c from fun i j h => absurd h (by omega)).mul ha

theorem HasOrd.add {n : ℕ} {a b : A k} (ha : HasOrd n a) (hb : HasOrd n b) :
    HasOrd n (a + b) := fun i j h => by simp [ha i j h, hb i j h]

theorem HasOrd.neg {n : ℕ} {a : A k} (ha : HasOrd n a) : HasOrd n (-a) :=
  fun i j h => by simp [ha i j h]

theorem HasOrd.sub {n : ℕ} {a b : A k} (ha : HasOrd n a) (hb : HasOrd n b) :
    HasOrd n (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem HasOrd.mono {m n : ℕ} {a : A k} (ha : HasOrd n a) (h : m ≤ n) : HasOrd m a :=
  fun i j hij => ha i j (by omega)

theorem hasOrd_zero (n : ℕ) : HasOrd n (0 : A k) := fun i j _ => by simp

/-- The ideal `(x, y)ᴺ`, as `{a | HasOrd N a}`. -/
def JI (k : Type u) [Field k] (N : ℕ) : Ideal (A k) where
  carrier := {a | HasOrd N a}
  add_mem' ha hb := HasOrd.add ha hb
  zero_mem' := hasOrd_zero N
  smul_mem' c _ ha := HasOrd.mul_left c ha

theorem mem_JI {N : ℕ} {a : A k} : a ∈ JI k N ↔ HasOrd N a := Iff.rfl

theorem JI_mul_le (m n : ℕ) : JI k m * JI k n ≤ JI k (m + n) :=
  Ideal.mul_le.mpr fun _ ha _ hb => HasOrd.mul ha hb

theorem JI_pow_le (n : ℕ) : JI k 1 ^ n ≤ JI k n := by
  induction n with
  | zero => intro a _; exact fun i j h => absurd h (by omega)
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono_left ih).trans (JI_mul_le n 1)

/-- **Root extraction**: `aᵏ ∈ (x,y)^{kn}` forces `a ∈ (x,y)ⁿ`. -/
theorem ord_pow (a : A k) (m : ℕ) : ord (a ^ (m + 1)) = ((m + 1 : ℕ) : ℕ∞) * ord a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ord_mul, ih]; push_cast; ring

theorem HasOrd.of_pow {m n : ℕ} {a : A k} (h : HasOrd ((m + 1) * n) (a ^ (m + 1))) :
    HasOrd n a := by
  rw [hasOrd_iff] at *
  rw [ord_pow] at h
  rcases eq_or_ne (ord a) ⊤ with ht | ht
  · rw [ht]; exact le_top
  · lift ord a to ℕ using ht with o
    have h' : (m + 1) * n ≤ (m + 1) * o := by exact_mod_cast h
    exact_mod_cast Nat.le_of_mul_le_mul_left h' (by omega)

/-- **Cancelling a factor of order `≤ 1`.** -/
theorem HasOrd.of_mul_right {N : ℕ} {a b : A k} (h : HasOrd (N + 1) (a * b))
    (hb : ¬ HasOrd 2 b) : HasOrd N a := by
  rw [hasOrd_iff] at *
  rw [not_le] at hb
  rw [ord_mul] at h
  have hb' : ord b ≤ 1 := Order.le_of_lt_add_one (by exact_mod_cast hb)
  have : ((N : ℕ∞) + 1) ≤ ord a + 1 := h.trans (add_le_add_right hb' _)
  exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this

theorem coeff_coeff_xA (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (xA k)) = if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [xA, PowerSeries.coeff_C]
  split_ifs <;> simp_all [PowerSeries.coeff_X]

theorem coeff_coeff_yA (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (yA k)) = if i = 0 ∧ j = 1 then 1 else 0 := by
  rw [yA, PowerSeries.coeff_X]
  split_ifs <;> simp_all

theorem hasOrd_xA : HasOrd 1 (xA k) := fun i j h => by
  rw [coeff_coeff_xA, ite_eq_right_iff]; intro; omega

theorem hasOrd_yA : HasOrd 1 (yA k) := fun i j h => by
  rw [coeff_coeff_yA, ite_eq_right_iff]; intro; omega

theorem hasOrd_wA {w : PowerSeries k} (h0 : PowerSeries.coeff 0 w = 0) : HasOrd 1 (wA w) :=
  fun i j h => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    simpa [wA] using h0

theorem not_hasOrd_two_xA : ¬ HasOrd 2 (xA k) := fun h => by
  have := h 1 0 (by omega)
  rw [coeff_coeff_xA] at this
  simp at this

/-- `v = y + w` has order exactly `1`. -/
theorem not_hasOrd_two_yA_add_wA (w : PowerSeries k) : ¬ HasOrd 2 (yA k + wA w) := fun h => by
  have := h 0 1 (by omega)
  rw [map_add, map_add, coeff_coeff_yA] at this
  simp [wA] at this

theorem hasOrd_yA_add_wA {w : PowerSeries k} (h0 : PowerSeries.coeff 0 w = 0) :
    HasOrd 1 (yA k + wA w) := hasOrd_yA.add (hasOrd_wA h0)

/-- Degree-`< N` coefficients `x⁰yʲ`: what survives modulo `x`. -/
theorem HasOrd.coeff_zero {N : ℕ} {a : A k} (h : HasOrd N a) {j : ℕ} (hj : j < N) :
    PowerSeries.constantCoeff (PowerSeries.coeff j a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h 0 j (by omega)

end R_127.Ord

end DartLean
