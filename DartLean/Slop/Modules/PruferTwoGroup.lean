module

public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

/-! # The Prüfer `2`-group `ℤ(2^∞)`, as a divisible uniserial `ℤ`-module

`ℤ(2^∞)` is realized here as the quotient `ℚ ⧸ ℤ_(2)` of the rationals by the localization of `ℤ`
at the prime `2` (the rationals with **odd** denominator), taken as a `ℤ`-submodule
`Pru2.zloc` of `ℚ`.  Two features make this the cheapest presentation:

* every closure proof for `zloc` is pure algebra (`b * q = a` with `b` odd), with no `Rat.den`
  reasoning anywhere except the single lemma `exists_two_pow_mul_mem`;
* **divisibility is free**, since `ℚ` itself is divisible.

The two facts consumed downstream are

* `Pru2.divisible` — `ℤ(2^∞)` is a divisible `ℤ`-module;
* `Pru2.cyclic_comparable` — any two elements are comparable for divisibility, the elementwise
  form of **uniseriality**.  It is proved by normalizing every element to a multiple of
  `e k = 1/2^k`: `exists_e_span` shows every cyclic submodule is one of the `ℤ ∙ e k`, and those
  form a chain `0 = ℤ ∙ e 0 ⊆ ℤ ∙ e 1 ⊆ ⋯`.  The only arithmetic input is that an **odd** integer
  is invertible mod `2^k` (`exists_sub_mul_eq`, two Bézout steps).

`Pru2.PruferTwo.{u}` is the `ULift`ed copy living in `Type u`, together with the `Module ℤᵐᵒᵖ` /
`IsCentralScalar` instances that `TrivSqZeroExt ℤ _` needs; this is the module `M` of DART's
`RING_000063 = T(ℤ, ℤ(2^∞))`, see `DartLean/Slop/Rings/R_63/`. -/

namespace Pru2

/-- `ℤ_(2)`, the localization of `ℤ` at the prime `2` — the rationals with odd denominator —
as a `ℤ`-submodule of `ℚ`. -/
def zloc : Submodule ℤ ℚ where
  carrier := {q : ℚ | ∃ b : ℤ, Odd b ∧ ∃ a : ℤ, (b : ℚ) * q = a}
  add_mem' := by
    rintro x y ⟨b, hb, a, ha⟩ ⟨b', hb', a', ha'⟩
    refine ⟨b * b', hb.mul hb', b' * a + b * a', ?_⟩
    push_cast
    rw [mul_add, ← ha, ← ha']
    ring
  zero_mem' := ⟨1, odd_one, 0, by simp⟩
  smul_mem' := by
    rintro c x ⟨b, hb, a, ha⟩
    refine ⟨b, hb, c * a, ?_⟩
    push_cast
    rw [zsmul_eq_mul, ← ha]
    ring

theorem mem_zloc {q : ℚ} : q ∈ zloc ↔ ∃ b : ℤ, Odd b ∧ ∃ a : ℤ, (b : ℚ) * q = a := Iff.rfl

theorem one_mem_zloc : (1 : ℚ) ∈ zloc := ⟨1, odd_one, 1, by simp⟩

/-- `1/2 ∉ ℤ_(2)`: `b * (1/2) = a` forces `b` even. -/
theorem inv_two_notMem_zloc : ((2:ℚ)⁻¹) ∉ zloc := by
  rintro ⟨b, hb, a, ha⟩
  have h2 : (b : ℚ) = 2 * a := by
    field_simp at ha
    linarith [ha]
  have hb2 : b = 2 * a := by exact_mod_cast h2
  exact (Int.not_odd_iff_even.mpr ⟨a, by omega⟩) hb

/-- An odd integer is coprime to `2^k`. -/
theorem isCoprime_two_pow_of_odd {b : ℤ} (hb : Odd b) (k : ℕ) : IsCoprime b ((2:ℤ)^k) := by
  obtain ⟨c, rfl⟩ := hb
  exact IsCoprime.pow_right ⟨1, -c, by ring⟩

/-- **An odd integer is invertible mod `2^k`**: every `a` is congruent to a multiple of `b`. -/
theorem exists_sub_mul_eq {b : ℤ} (hb : Odd b) (k : ℕ) (a : ℤ) :
    ∃ m s : ℤ, a - m * b = 2^k * s := by
  obtain ⟨u, v, huv⟩ := isCoprime_two_pow_of_odd hb k
  exact ⟨a * u, a * v, by linear_combination -a * huv⟩

/-- Every rational becomes `2`-integral after multiplying by a suitable power of `2`: this is the
statement that `ℚ` is the union of the `2^{-k} ℤ_(2)`. -/
theorem exists_two_pow_mul_mem (q : ℚ) : ∃ k : ℕ, ((2:ℚ)^k * q) ∈ zloc := by
  obtain ⟨k, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (n := q.den) q.den_nz
  refine ⟨k, (d : ℤ), by exact_mod_cast hd, q.num, ?_⟩
  have h2 : ((d : ℤ) : ℚ) * ((2:ℚ)^k) = (q.den : ℚ) := by
    rw [hkd]; push_cast; ring
  calc ((d:ℤ):ℚ) * ((2:ℚ)^k * q) = (((d:ℤ):ℚ) * (2:ℚ)^k) * q := by ring
    _ = (q.den : ℚ) * q := by rw [h2]
    _ = q.num := Rat.den_mul_eq_num q

/-- **The Prüfer `2`-group** `ℤ(2^∞) = ℚ ⧸ ℤ_(2)`. -/
abbrev Pru : Type := ℚ ⧸ zloc

/-- `e k` is the class of `1/2^k`; `ℤ ∙ e k` is the `k`-th step of the chain of submodules. -/
def e (k : ℕ) : Pru := Submodule.Quotient.mk (((2:ℚ)^k)⁻¹)

theorem mk_smul (n : ℤ) (q : ℚ) :
    n • (Submodule.Quotient.mk q : Pru) = Submodule.Quotient.mk ((n : ℚ) * q) := by
  rw [← Submodule.Quotient.mk_smul, zsmul_eq_mul]

theorem e_zero : e 0 = 0 := by
  rw [e, Submodule.Quotient.mk_eq_zero]
  simpa using one_mem_zloc

theorem e_one_ne_zero : e 1 ≠ 0 := by
  rw [e, Ne, Submodule.Quotient.mk_eq_zero]
  simpa using inv_two_notMem_zloc

theorem two_pow_smul_e (j k : ℕ) : ((2:ℤ)^j) • e (j + k) = e k := by
  rw [e, e, mk_smul]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem two_pow_smul_e_self (k : ℕ) : ((2:ℤ)^k) • e k = 0 := by
  have := two_pow_smul_e k 0
  rwa [Nat.add_zero, e_zero] at this

theorem two_pow_smul_e_eq_zero {i k : ℕ} (h : k ≤ i) : ((2:ℤ)^i) • e k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, two_pow_smul_e_self, smul_zero]

/-- **Every element of `ℤ(2^∞)` is an integer multiple of some `e k`.**  Write `2^k q ∈ ℤ_(2)` as
`b * (2^k q) = a` with `b` odd, then replace `a/b` by an integer `m` with `m b ≡ a (mod 2^k)`. -/
theorem exists_smul_e (x : Pru) : ∃ (k : ℕ) (m : ℤ), m • e k = x := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    obtain ⟨k, b, hb, a, hab⟩ := exists_two_pow_mul_mem q
    obtain ⟨m, s, hms⟩ := exists_sub_mul_eq hb k a
    refine ⟨k, m, ?_⟩
    rw [e, mk_smul, Submodule.Quotient.eq]
    refine ⟨b, hb, -s, ?_⟩
    have h2 : ((2:ℚ)^k) ≠ 0 := by positivity
    have hbq : (b:ℚ) * q = (a : ℚ) / (2:ℚ)^k := by
      field_simp
      linarith [hab]
    have h3 : (b:ℚ) * ((m:ℚ) * ((2:ℚ)^k)⁻¹ - q) = ((m * b - a : ℤ) : ℚ) / (2:ℚ)^k := by
      push_cast
      field_simp
      linarith [hbq]
    rw [h3]
    have h4 : ((m * b - a : ℤ) : ℚ) = ((2:ℚ)^k) * (-s) := by
      have : m * b - a = 2^k * (-s) := by linarith [hms]
      rw [this]; push_cast; ring
    rw [h4]
    push_cast
    field_simp

/-- Every nonzero integer is `2^i` times an odd integer. -/
theorem exists_two_pow_mul_odd {m : ℤ} (hm : m ≠ 0) :
    ∃ (i : ℕ) (m' : ℤ), Odd m' ∧ m = 2^i * m' := by
  obtain ⟨i, d, hd, hid⟩ := Nat.exists_eq_two_pow_mul_odd (n := m.natAbs)
    (Int.natAbs_ne_zero.mpr hm)
  rcases m.natAbs_eq with h | h
  · exact ⟨i, (d : ℤ), by exact_mod_cast hd, by rw [h, hid]; push_cast; ring⟩
  · refine ⟨i, -(d : ℤ), ?_, by rw [h, hid]; push_cast; ring⟩
    exact Odd.neg (by exact_mod_cast hd)

/-- **Every cyclic submodule of `ℤ(2^∞)` is one of the `ℤ ∙ e k`.**  Splitting off the `2`-part of
the coefficient, `x = m • e k` with `m = 2^i m'`, `m'` odd, is either `0` (if `k ≤ i`) or
`m' • e (k - i)`, and an odd `m'` is invertible mod `2^(k-i)`, which kills `e (k-i)`. -/
theorem exists_e_span (x : Pru) :
    ∃ k : ℕ, (∃ n : ℤ, n • e k = x) ∧ (∃ n : ℤ, n • x = e k) := by
  obtain ⟨k, m, hm⟩ := exists_smul_e x
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨0, ⟨0, by simp [e_zero, ← hm]⟩, ⟨0, by simp [e_zero]⟩⟩
  obtain ⟨i, m', hm', rfl⟩ := exists_two_pow_mul_odd hm0
  rcases le_or_gt k i with hik | hik
  · have hx0 : x = 0 := by
      rw [← hm, mul_comm ((2:ℤ)^i) m', mul_smul, two_pow_smul_e_eq_zero hik, smul_zero]
    exact ⟨0, ⟨0, by simp [hx0, e_zero]⟩, ⟨0, by simp [hx0, e_zero]⟩⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hik
    have hk : k = i + (j + 1) := by omega
    have hx : m' • e (j+1) = x := by
      rw [← hm, hk, mul_comm ((2:ℤ)^i) m', mul_smul, two_pow_smul_e]
    refine ⟨j+1, ⟨m', hx⟩, ?_⟩
    obtain ⟨n, s, hns⟩ := exists_sub_mul_eq hm' (j+1) 1
    refine ⟨n, ?_⟩
    rw [← hx, smul_smul]
    have hnm : n * m' = 1 - 2^(j+1) * s := by linarith [hns]
    rw [hnm, sub_smul, one_smul, mul_comm ((2:ℤ)^(j+1)) s, mul_smul, two_pow_smul_e_self,
      smul_zero, sub_zero]

/-- The `ℤ ∙ e k` form a chain. -/
theorem e_mem_span {j k : ℕ} (h : j ≤ k) : ∃ n : ℤ, n • e k = e j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨2^i, by rw [add_comm]; exact two_pow_smul_e i j⟩

/-- **`ℤ(2^∞)` is uniserial**, in elementwise form: any two elements are comparable for
divisibility.  (`submodule_le_total_of_cyclic_comparable` upgrades this to the submodule
lattice.) -/
theorem cyclic_comparable (x y : Pru) :
    (∃ n : ℤ, n • x = y) ∨ (∃ n : ℤ, n • y = x) := by
  obtain ⟨kx, ⟨ax, hax⟩, ⟨bx, hbx⟩⟩ := exists_e_span x
  obtain ⟨ky, ⟨ay, hay⟩, ⟨by', hby⟩⟩ := exists_e_span y
  rcases le_total kx ky with h | h
  · right
    obtain ⟨c, hc⟩ := e_mem_span h
    refine ⟨ax * c * by', ?_⟩
    rw [← hax, ← hc, ← hby, smul_smul, smul_smul]
  · left
    obtain ⟨c, hc⟩ := e_mem_span h
    refine ⟨ay * c * bx, ?_⟩
    rw [← hay, ← hc, ← hbx, smul_smul, smul_smul]

/-- **`ℤ(2^∞)` is divisible** — inherited from `ℚ`. -/
theorem divisible (n : ℤ) (hn : n ≠ 0) (y : Pru) : ∃ z, n • z = y := by
  induction y using Submodule.Quotient.induction_on with
  | H q =>
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact ⟨Submodule.Quotient.mk (q / (n:ℚ)), by rw [mk_smul]; congr 1; field_simp⟩

instance : Nontrivial Pru := ⟨⟨e 1, 0, e_one_ne_zero⟩⟩

/-- **The Prüfer `2`-group in an arbitrary universe**, `ULift ℤ(2^∞)`.  The `Module ℤᵐᵒᵖ` and
`IsCentralScalar ℤ` instances below are what `TrivSqZeroExt ℤ _` needs for a bare
`AddCommGroup`; they are declared only for this concrete type, so nothing is
polluted. -/
def PruferTwo : Type u := ULift.{u} Pru

namespace PruferTwo

instance : AddCommGroup PruferTwo.{u} := inferInstanceAs (AddCommGroup (ULift Pru))

noncomputable instance : Module ℤᵐᵒᵖ PruferTwo.{u} :=
  Module.compHom _ ((RingEquiv.toOpposite ℤ).symm : ℤᵐᵒᵖ →+* ℤ)

instance : IsCentralScalar ℤ PruferTwo.{u} := ⟨fun _ _ => rfl⟩

instance : Nontrivial PruferTwo.{u} := inferInstanceAs (Nontrivial (ULift Pru))

/-- `ℤ(2^∞)` in universe `u` is additively `ℤ(2^∞)`. -/
def equivPru : PruferTwo.{u} ≃+ Pru where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem divisible (n : ℤ) (hn : n ≠ 0) (y : PruferTwo.{u}) : ∃ z, n • z = y := by
  obtain ⟨z, hz⟩ := Pru2.divisible n hn (equivPru y)
  exact ⟨equivPru.symm z, by
    rw [← map_zsmul equivPru.symm, hz, AddEquiv.symm_apply_apply]⟩

theorem cyclic_comparable (x y : PruferTwo.{u}) :
    (∃ n : ℤ, n • x = y) ∨ (∃ n : ℤ, n • y = x) := by
  rcases Pru2.cyclic_comparable (equivPru x) (equivPru y) with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact Or.inl ⟨n, equivPru.injective (by rw [map_zsmul]; exact hn)⟩
  · exact Or.inr ⟨n, equivPru.injective (by rw [map_zsmul]; exact hn)⟩

end PruferTwo

end Pru2
