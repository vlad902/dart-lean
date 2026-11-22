module

public import DartLean.Slop.Rings.R_79.Def

@[expose] public section

namespace DartLean

/-! # Integer multiples in `RING_000079`

`R_79 = V_{2,3}` over `ℤ` has the irreducible words as a `ℤ`-basis (`cohnPres_79.ev`,
`CohnPres.ev_eq_zero_iff`).  So the ideal `kR` of multiples of an integer `k` consists of the
elements all of whose normal-form coefficients are divisible by `k`; in particular an integer
`c` lies in `kR` only if `k ∣ c`.  This drives the integer-coefficient facts about `R_79`
(not fully semiprime, not subdirectly irreducible, not a max ring). -/

namespace R_79

open CohnPres

/-- The two-sided ideal `kR = Rk` of multiples of the central element `k : ℤ`. -/
def mult (k : ℤ) : TwoSidedIdeal R_79 :=
  TwoSidedIdeal.mk' {x | ∃ r : R_79, x = (k : R_79) * r} ⟨0, by simp⟩
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by rw [mul_add]⟩)
    (by rintro _ ⟨a, rfl⟩; exact ⟨-a, by simp⟩)
    (by rintro x _ ⟨a, rfl⟩; exact ⟨x * a, by rw [← mul_assoc, ← Int.cast_comm, mul_assoc]⟩)
    (by rintro _ y ⟨a, rfl⟩; exact ⟨a * y, by rw [mul_assoc]⟩)

theorem mem_mult {k : ℤ} {x : R_79} : x ∈ mult k ↔ ∃ r : R_79, x = (k : R_79) * r :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem intCast_mem_mult (k : ℤ) : (k : R_79) ∈ mult k := mem_mult.2 ⟨1, (mul_one _).symm⟩

/-- Every normal-form coefficient of a multiple of `k` is divisible by `k`. -/
theorem dvd_coeff {k : ℤ} {x : R_79} (h : x ∈ mult k) (l : List (CohnGen 2 3)) :
    k ∣ (cohnPres_79.ev x : CohnNF.Mod 2 3) l := by
  obtain ⟨r, rfl⟩ := mem_mult.1 h
  rw [← zsmul_eq_mul, cohnPres_79.ev_zsmul, Submodule.coe_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- The normal form of an integer `c` is `c · []`. -/
theorem ev_intCast_nil (c : ℤ) : (cohnPres_79.ev (c : R_79) : CohnNF.Mod 2 3) [] = c := by
  rw [← mul_one (c : R_79), ← zsmul_eq_mul, cohnPres_79.ev_zsmul, Submodule.coe_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have : (cohnPres_79.ev (1 : R_79) : CohnNF.Mod 2 3) = Finsupp.single [] 1 := by
    simp [CohnPres.ev]
  rw [this, Finsupp.single_eq_same, mul_one]

/-- An integer `c` is a multiple of `k` in `R_79` only if `k ∣ c` in `ℤ`. -/
theorem dvd_of_intCast_mem {k c : ℤ} (h : (c : R_79) ∈ mult k) : k ∣ c := by
  simpa [ev_intCast_nil] using dvd_coeff h []

theorem intCast_ne_zero {c : ℤ} (hc : c ≠ 0) : (c : R_79) ≠ 0 := by
  intro h
  have := ev_intCast_nil c
  rw [h] at this
  simp [CohnPres.ev_zero] at this
  exact hc this.symm

/-- `x` lies in `2ᵏ R` for every `k` only if `x = 0`. -/
theorem eq_zero_of_forall_mem {x : R_79} (h : ∀ k : ℕ, x ∈ mult (2 ^ k)) : x = 0 := by
  rw [← cohnPres_79.ev_eq_zero_iff (by norm_num) (by norm_num)]
  apply Subtype.ext
  ext l
  set c := (cohnPres_79.ev x : CohnNF.Mod 2 3) l
  have hd := dvd_coeff (h c.natAbs) l
  by_contra hc
  have hlt : c.natAbs < (2 ^ c.natAbs : ℤ).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)

/-- Conversely, if every normal-form coefficient of `x` is divisible by `k`, then `x ∈ kR`. -/
theorem mem_mult_of_dvd {k : ℤ} {x : R_79}
    (h : ∀ l, k ∣ (cohnPres_79.ev x : CohnNF.Mod 2 3) l) : x ∈ mult k := by
  choose d hd using h
  refine mem_mult.2 ⟨∑ l ∈ (cohnPres_79.ev x : CohnNF.Mod 2 3).support, d l • cohnPres_79.mon l, ?_⟩
  conv_lhs => rw [cohnPres_79.ev_eq_sum (by norm_num) (by norm_num) x]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd l, mul_smul, zsmul_eq_mul]

end R_79

end DartLean
