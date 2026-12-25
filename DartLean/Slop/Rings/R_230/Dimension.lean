module

public import DartLean.Slop.Rings.R_230.Ultra
public import DartLean.Slop.Dimension.UltrafilterOrdChain
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.CardinalityTools
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-! # Krull dimension and cardinality of `R_230`

The coordinatewise `2`-adic orders along a non-principal ultrafilter on `ℕ` give an infinite chain
of primes (`UOrd`), with growth rates `i ↦ (i + 1)ᵏ`. -/

namespace DartLean

open Filter

namespace R_230

/-- The `2`-adic order of the `i`-th coordinate is at least `N`. -/
def S (i N : ℕ) : Set R_230 := {x | x.val i = 0 ∨ (N : ℤ) ≤ padicValRat 2 (x.val i)}

/-- The coordinatewise `2`-adic orders along the hyperfilter on `ℕ`. -/
noncomputable def data : UOrd.Data R_230 ℕ where
  𝒰 := PiIntJ1.Uf
  S := S
  zero_mem _ _ := Or.inl rfl
  add_mem i N x y hx hy := by
    by_cases h0 : x.val i + y.val i = 0
    · exact Or.inl h0
    by_cases hx0 : x.val i = 0
    · have h : (x + y).val i = y.val i := (congrArg (· + y.val i) hx0).trans (zero_add _)
      change (x + y).val i = 0 ∨ _
      rwa [h]
    by_cases hy0 : y.val i = 0
    · have h : (x + y).val i = x.val i := (congrArg (x.val i + ·) hy0).trans (add_zero _)
      change (x + y).val i = 0 ∨ _
      rwa [h]
    exact Or.inr ((le_min (hx.resolve_left hx0) (hy.resolve_left hy0)).trans
      (padicValRat.min_le_padicValRat_add h0))
  mul_mem i M N x y hx hy := by
    by_cases hx0 : x.val i = 0
    · exact Or.inl (mul_eq_zero_of_left hx0 _)
    by_cases hy0 : y.val i = 0
    · exact Or.inl (mul_eq_zero_of_right _ hy0)
    refine Or.inr ?_
    change _ ≤ padicValRat 2 (x.val i * y.val i)
    rw [padicValRat.mul hx0 hy0, Nat.cast_add]
    exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0)
  antitone i a b hab x hx := hx.imp_right (le_trans (by exact_mod_cast hab))
  cancel i a b x y hxy hx := by
    by_cases hy0 : y.val i = 0
    · exact Or.inl hy0
    obtain ⟨hx0, hxb⟩ := not_or.mp hx
    have h : ((a + b : ℕ) : ℤ) ≤ padicValRat 2 (x.val i * y.val i) :=
      hxy.resolve_left (mul_ne_zero hx0 hy0)
    rw [padicValRat.mul hx0 hy0, Nat.cast_add] at h
    exact Or.inr (by omega)
  one_notMem i h := by
    have h' : ((1 : ℕ) : ℤ) ≤ padicValRat 2 1 := h.resolve_left one_ne_zero
    simp at h'
  bdd r := mem_of_superset (integral_mem Uf_le r) fun i ⟨z, hz⟩ => Or.inr (by
    rw [← hz, eq_intCast, padicValRat.of_int]
    exact_mod_cast Nat.zero_le _)

/-- The sequence `i ↦ 2 ^ (i + 1)ᵏ⁺¹`, which separates the primes at levels `k` and `k + 1`. -/
def sep (k : ℕ) : R_230 := ofInt fun i => 2 ^ (i + 1) ^ (k + 1)

theorem sep_mem_S {k i N : ℕ} : sep k ∈ S i N ↔ N ≤ (i + 1) ^ (k + 1) := by
  have h : (sep k).val i = (2 : ℚ) ^ (i + 1) ^ (k + 1) := by simp [sep]
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
  change (sep k).val i = 0 ∨ (N : ℤ) ≤ padicValRat 2 ((sep k).val i) ↔ _
  rw [h, padicValRat.pow, h2, mul_one, Int.ofNat_le]
  exact or_iff_right (pow_ne_zero _ two_ne_zero)

end R_230

@[dart_ring_fact]
theorem R_230_krullDim_eq : ringClassicalKrullDim R_230 = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine UOrd.ringKrullDim_eq_top_of_ordChain R_230.data (fun k i => (i + 1) ^ k)
    (fun k i => Nat.one_le_pow _ _ i.succ_pos)
    (fun k i => Nat.pow_le_pow_right i.succ_pos k.le_succ) fun k => ⟨R_230.sep k, fun m => ?_, ?_⟩
  · refine mem_of_superset (PiIntJ1.tail_mem_Uf m) fun i (hi : m ≤ i) => R_230.sep_mem_S.mpr ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (hi.trans i.le_succ)
  · intro h
    obtain ⟨i, hi⟩ := Filter.nonempty_of_mem (h 2)
    have h1 : 2 * (i + 1) ^ (k + 1) ≤ (i + 1) ^ (k + 1) := R_230.sep_mem_S.mp hi
    have h2 := Nat.one_le_pow (k + 1) (i + 1) i.succ_pos
    omega

@[dart_ring_fact]
theorem R_230_card_eq : Cardinal.mk R_230 = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · rw [← mk_pi_eq_continuum (fun _ : ℕ => ℚ) fun _ =>
      Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum]
    exact Cardinal.mk_le_of_injective (f := fun x : R_230 => x.val) Subtype.val_injective
  · rw [← mk_pi_eq_continuum (fun _ : ℕ => ℤ) fun _ =>
      Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum]
    exact Cardinal.mk_le_of_injective R_230.ofInt_injective

end DartLean
