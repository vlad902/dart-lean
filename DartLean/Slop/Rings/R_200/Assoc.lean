module

public import DartLean.Slop.Rings.R_200.Product
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section

/-! # `RING_000200`: associativity of Makar-Limanov's product

Makar-Limanov (1985) p. 118–119 and Kolesnikov (2000) pp. 380–381: expanding both
`(x ∗ y) ∗ z` and `x ∗ (y ∗ z)` by the Leibniz rule for the (commuting) derivations
`X = ∂/∂q₁`, `Y = ∂/∂p₁`, and continuity, both become

  `∑_{α,β,γ} 1/(α! β! γ!) · X^{α+β} x · X^γ Y^α y · Y^{β+γ} z`.

We expand the left side once (`twN_twN_left`), for an arbitrary orientation `b`; the right side is
the left side for the swapped orientation `!b` read backwards (`twN_swap`), and the two triple sums
agree after the reindexing `(α, β, γ) ↦ (γ, β, α)`.
-/

namespace DartLean.R_200

open HahnSeries Finset SummableFamily
open scoped Pointwise

variable {F : Type*} [Field F] [CharZero F]

theorem DN_commute (b : Bool) (N : ℕ) : Commute (DN F b N) (DN F (!b) N) := by
  refine LinearMap.ext fun a => ?_
  simp only [mul_apply_eq_comp]
  cases b
  · exact (DN_comm N a).symm
  · exact DN_comm N a

/-- The general Leibniz rule for `DN b N`. -/
theorem DN_pow_mul (b : Bool) (N i : ℕ) (u v : F⟦Γ⟧) :
    (DN F b N ^ i) (u * v) = ∑ rs ∈ antidiagonal i,
      i.choose rs.1 • ((DN F b N ^ rs.1) u * (DN F b N ^ rs.2) v) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun r s => (DN F b N ^ r) u * (DN F b N ^ s) v), pow_succ', mul_apply_eq_comp, ih,
      map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rs hrs => ?_
    have hsym : i.choose rs.2 = i.choose rs.1 :=
      (Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hrs).symm).symm
    rw [hsym, map_nsmul, DN_mul, smul_add, add_comm]
    simp only [pow_succ', mul_apply_eq_comp]

variable (m : ℕ) (b : Bool) (x y z : F⟦Γ⟧)

/-- The double-sum term `(1/(i! j!)) X^i(X^j x · Y^j y) · Y^i z`. -/
def Vterm (ij : ℕ × ℕ) : F⟦Γ⟧ :=
  (((ij.1.factorial : F)⁻¹ * (ij.2.factorial : F)⁻¹)) •
    ((DN F b (2 * m) ^ ij.1) ((DN F b (2 * m) ^ ij.2) x * (DN F (!b) (2 * m) ^ ij.2) y) *
      (DN F (!b) (2 * m) ^ ij.1) z)

/-- The triple-sum term `1/(α!β!γ!) · X^{α+β} x · X^γ Y^α y · Y^{β+γ} z`. -/
def Tterm (t : ℕ × ℕ × ℕ) : F⟦Γ⟧ :=
  (((t.1.factorial : F)⁻¹ * (t.2.1.factorial : F)⁻¹ * (t.2.2.factorial : F)⁻¹)) •
    ((DN F b (2 * m) ^ (t.1 + t.2.1)) x *
      (DN F b (2 * m) ^ t.2.2) ((DN F (!b) (2 * m) ^ t.1) y) *
      (DN F (!b) (2 * m) ^ (t.2.1 + t.2.2)) z)

omit [CharZero F] in
theorem Bnd_Vterm (ij : ℕ × ℕ) :
    Bnd m (Vterm m b x y z ij) (x.support + y.support + z.support) (ij.1 + ij.2) := by
  have h1 := ((((Bnd_self m x).dn_pow b ij.2).mul ((Bnd_self m y).dn_pow (!b) ij.2)).dn_pow b
    ij.1).mul ((Bnd_self m z).dn_pow (!b) ij.1)
  refine (h1.smul _).deg ?_
  have := δ_add_δ_not b ij.1
  have := δ_add_δ_not b ij.2
  omega

omit [CharZero F] in
theorem Bnd_Tterm (t : ℕ × ℕ × ℕ) :
    Bnd m (Tterm m b x y z t) (x.support + y.support + z.support) (t.1 + t.2.1 + t.2.2) := by
  have h1 := (((Bnd_self m x).dn_pow b (t.1 + t.2.1)).mul
    (((Bnd_self m y).dn_pow (!b) t.1).dn_pow b t.2.2)).mul
    ((Bnd_self m z).dn_pow (!b) (t.2.1 + t.2.2))
  refine (h1.smul _).deg ?_
  simp only [δ_add]
  have := δ_add_δ_not b t.1
  have := δ_add_δ_not b t.2.1
  have := δ_add_δ_not b t.2.2
  omega

omit [CharZero F] in
theorem isPWO_supp3 : (x.support + y.support + z.support).IsPWO :=
  (x.isPWO_support.add y.isPWO_support).add z.isPWO_support

/-- The double-sum family. -/
def Vfam : SummableFamily Γ F (ℕ × ℕ) :=
  mkFam m (Vterm m b x y z) (fun ij => ij.1 + ij.2) finite_le_add _ (isPWO_supp3 x y z)
    (Bnd_Vterm m b x y z)

/-- The triple-sum family. -/
def Tfam : SummableFamily Γ F (ℕ × ℕ × ℕ) :=
  mkFam m (Tterm m b x y z) (fun t => t.1 + t.2.1 + t.2.2) finite_le_add3 _ (isPWO_supp3 x y z)
    (Bnd_Tterm m b x y z)

omit [CharZero F] in
theorem C_smul_eq (c : F) (a : F⟦Γ⟧) : c • a = C c * a := C_mul_eq_smul.symm

omit [CharZero F] in
/-- Step 1: `(x ∗ y) ∗ z` is the double sum. -/
theorem twN_twN_eq_Vfam : twN m b (twN m b x y) z = (Vfam m b x y z).hsum := by
  refine (hsum_row _ _ fun i => ?_)
  -- the `i`-th row of the double sum, built from generic families
  let s : SummableFamily Γ F ℕ :=
    (C ((i.factorial : F)⁻¹) : F⟦Γ⟧) • ((DN F (!b) (2 * m) ^ i) z • (DNfam b (2 * m))^[i] (twFam m b x y))
  have hs : (row (Vfam m b x y z) i).hsum = s.hsum := hsum_congr fun j => by
    simp only [s, row_apply, Vfam, mkFam_apply, Vterm, HahnSeries.SummableFamily.smul_apply,
      HahnSeries.of_symm_smul_of_eq_mul, DNfam_iterate_apply, twFam, twTerm, map_smul]
    simp only [C_smul_eq, map_mul]
    ring
  rw [hs]
  simp only [s, HahnSeries.SummableFamily.hsum_smul, hsum_DNfam_iterate, twTerm, C_smul_eq,
    twFam, mkFam_apply]
  rw [mul_comm ((DN F b (2 * m) ^ i) _)]
  rfl

/-- The embedding `(α, β, γ) ↦ ((β + γ, α), β)`. -/
def eTriple : ℕ × ℕ × ℕ ↪ (ℕ × ℕ) × ℕ where
  toFun t := ((t.2.1 + t.2.2, t.1), t.2.1)
  inj' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h
    simp only [Prod.mk.injEq, true_and]
    omega

theorem factorial_choose (r s : ℕ) :
    ((r + s).factorial : F)⁻¹ * ((r + s).choose r : F) =
      (r.factorial : F)⁻¹ * (s.factorial : F)⁻¹ := by
  have h := Nat.add_choose_mul_factorial_mul_factorial r s
  rw [← Nat.choose_symm_add] at h
  have h3 : ((r + s).choose r : F) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right r s)).ne'
  have h' : ((r + s).choose r : F) * r.factorial * s.factorial = (r + s).factorial := by
    exact_mod_cast h
  have h1 : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have h2 : (s.factorial : F) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
  rw [← h']
  field_simp

/-- Step 2: the double sum is the triple sum. -/
theorem Vfam_hsum_eq : (Vfam m b x y z).hsum = (Tfam m b x y z).hsum := by
  rw [← HahnSeries.SummableFamily.hsum_embDomain (Tfam m b x y z) eTriple]
  refine hsum_row _ _ fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [hsum_eq_sum _ (range (i + 1))]
  swap
  · intro r hr
    rw [row_apply, HahnSeries.SummableFamily.embDomain_of_notMem_range]
    rintro ⟨⟨α, β, γ⟩, h⟩
    simp only [eTriple, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h
    simp only [Finset.mem_range] at hr
    omega
  have hrow : ∀ r ∈ range (i + 1), row ((Tfam m b x y z).embDomain eTriple) (i, j) r =
      Tterm m b x y z (j, r, i - r) := by
    intro r hr
    have hr' : r ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    rw [row_apply, show ((i, j), r) = eTriple (j, r, i - r) by
      simp [eTriple]; omega, HahnSeries.SummableFamily.embDomain_image]
    rfl
  rw [Finset.sum_congr rfl hrow,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => Tterm m b x y z (j, r, s))]
  simp only [Vfam, mkFam_apply, Vterm, Tterm, DN_pow_mul, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun rs hrs => ?_
  obtain ⟨r, s⟩ := rs
  obtain rfl : r + s = i := mem_antidiagonal.1 hrs
  simp only
  rw [← mul_apply_eq_comp, ← pow_add, add_comm r j]
  rw [← Nat.cast_smul_eq_nsmul F, smul_mul_assoc, smul_smul]
  congr 1
  rw [mul_assoc, mul_comm ((j.factorial : F)⁻¹), ← mul_assoc, factorial_choose]
  ring

/-- `(x ∗ y) ∗ z` as the triple sum. -/
theorem twN_twN_left : twN m b (twN m b x y) z = (Tfam m b x y z).hsum := by
  rw [twN_twN_eq_Vfam, Vfam_hsum_eq]

/-- The reversal `(α, β, γ) ↦ (γ, β, α)`. -/
def revTriple : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ where
  toFun t := (t.2.2, t.2.1, t.1)
  invFun t := (t.2.2, t.2.1, t.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Associativity** of the twisted product (Makar-Limanov p. 119, Kolesnikov pp. 380–381). -/
theorem twN_assoc : twN m b (twN m b x y) z = twN m b x (twN m b y z) := by
  conv_rhs => rw [twN_swap m b x, twN_swap m b y z]
  rw [twN_twN_left, twN_twN_left, ← hsum_equiv revTriple (Tfam m (!b) z y x)]
  refine hsum_congr fun t => ?_
  obtain ⟨α, β, γ⟩ := t
  simp only [Tfam, mkFam_apply, Tterm, Bool.not_not, HahnSeries.SummableFamily.Equiv,
    HahnSeries.SummableFamily.coe_mk, revTriple, Equiv.coe_fn_symm_mk]
  have hc : (DN F b (2 * m) ^ γ) ((DN F (!b) (2 * m) ^ α) y) =
      (DN F (!b) (2 * m) ^ α) ((DN F b (2 * m) ^ γ) y) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ((DN_commute b _).pow_pow γ α).eq]
  rw [hc, add_comm γ β, add_comm β α]
  simp only [C_smul_eq]
  have : ((γ.factorial : F)⁻¹ * (β.factorial : F)⁻¹ * (α.factorial : F)⁻¹) =
      (α.factorial : F)⁻¹ * (β.factorial : F)⁻¹ * (γ.factorial : F)⁻¹ := by ring
  rw [this]
  ring

end DartLean.R_200
