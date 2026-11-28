module

public import DartLean.Slop.PI.PIPrimeUniformDimension
public import DartLean.Slop.Socle.MarkovMaxPIPrime
public import DartLean.Slop.RingProperties.P_45.Def
public import DartLean.Slop.RingTheorems.T_29
public import DartLean.Slop.RingTheorems.T_100188
public import DartLean.Slop.RingTheorems.T_100029
public import DartLean.Slop.ChainConditions.UniformDimension
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

/-! # Semiprime principally injective PI rings are strongly π-regular

Hirano, *On nonsingular p-injective rings*, Proposition 1(1), obtains strong
π-regularity from stability of the left annihilators of powers. For PI rings,
a multilinear identity gives a uniform bound on the number of independent
left ideals in every prime factor. Those factors are nonsingular, so a
strict ascent of left annihilators yields independent nonzero left ideals.
Stability therefore holds at a uniform exponent in every prime factor, and
their intersection pulls it back to the semiprime ring.
-/

namespace DartLean

open P51

variable {R : Type*} [Ring R]

private theorem mul_pow_eq_zero_of_prime [Nontrivial R] (hp : P_9 R)
    (hns : IsLeftNonsingular R) {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ}
    (hc : c 1 = 1) (hid : ∀ V : Fin d → R, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    {a x : R} (hx : x * a ^ (d + 1) = 0) : x * a ^ d = 0 := by
  classical
  by_contra hnx
  let A (n : ℕ) := leftAnnihilator ({a ^ n} : Set R)
  have hstep (i : ℕ) : A i ≤ A (i + 1) := by
    intro y hy
    rw [mem_leftAnnihilator_singleton] at hy ⊢
    rw [pow_succ, ← mul_assoc, hy, zero_mul]
  have hmono : Monotone A := monotone_nat_of_le_succ hstep
  have hstrict (i : Fin d) : A i < A (i.val + 1) := by
    apply lt_of_le_of_ne (hstep i)
    intro he
    have hm : x * a ^ (d - i.val) ∈ A (i.val + 1) := by
      change _ ∈ leftAnnihilator _
      rw [mem_leftAnnihilator_singleton, mul_assoc, ← pow_add,
        show d - i.val + (i.val + 1) = d + 1 by omega]
      exact hx
    rw [← he] at hm
    change _ ∈ leftAnnihilator _ at hm
    rw [mem_leftAnnihilator_singleton, mul_assoc, ← pow_add,
      Nat.sub_add_cancel i.isLt.le] at hm
    exact hnx hm
  choose C hCle hC0 hCdisj using fun i : Fin d =>
    (isClosedSubmodule_leftAnnihilator hns {a ^ i.val}).exists_disjoint_of_lt (hstrict i)
  let B (n : ℕ) : Submodule R R := if h : n < d then C ⟨n, h⟩ else ⊥
  have hBle (n : ℕ) : B n ≤ A (n + 1) := by
    by_cases hn : n < d
    · simpa [B, hn] using hCle ⟨n, hn⟩
    · simp [B, hn]
  have hBdisj (n : ℕ) : Disjoint (B n) (A n) := by
    by_cases hn : n < d
    · simpa [B, hn] using (hCdisj ⟨n, hn⟩).symm
    · simp [B, hn]
  have hsup (n : ℕ) : (Finset.range n).sup B ≤ A n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (hBle n) (ih.trans (hmono (Nat.le_succ n)))
  have hind := iSupIndep_nat_of_disjoint_sup_range B fun n => (hBdisj n).mono_right (hsup n)
  have hBC : B ∘ (Fin.val : Fin d → ℕ) = C := by
    funext i
    change B i.val = C i
    simp only [B, dite_eq_left i.isLt]
  exact false_of_iSupIndep hp hc hid hC0 (hBC ▸ hind.comp Fin.val_injective)

private theorem annihilator_stabilizes (hsp : P_11 R) (hpi : P_51 R) :
    ∃ d : ℕ, 0 < d ∧ ∀ a x : R, x * a ^ (d + 1) = 0 → x * a ^ d = 0 := by
  obtain ⟨d, c, hc, hid⟩ := Regev.exists_perm_identity hpi
  refine ⟨d + 1, Nat.succ_pos _, fun a x hx => ?_⟩
  have hrad : x * a ^ (d + 1) ∈ primeRadical R := by
    refine mem_primeRadical.mpr fun P hP => ?_
    obtain ⟨hnt, hp⟩ := MarkovMaxPI.quotient_of_isPrimeIdeal hP
    let S := P.ringCon.Quotient
    let π : R →+* S := P.ringCon.mk'
    have hsurj : Function.Surjective π := P.ringCon.mk'_surjective
    have hns := T_100188 ⟨T_29 hp, P_51_of_surjective π hsurj hpi⟩
    have hid' (v : Fin d → S) : ∑ σ, c σ • (List.ofFn fun i => v (σ i)).prod = 0 := by
      choose w hw using fun i => hsurj (v i)
      have := congrArg π (hid w)
      simpa [map_sum, map_zsmul, map_list_prod, List.map_ofFn, hw, Function.comp_def] using this
    rw [← MarkovMaxPI.mk'_eq_zero_iff]
    simp only [map_mul, map_pow]
    have hz := mul_pow_eq_zero_of_prime hp hns hc hid'
      (a := π a) (x := π x * π a) (by
        simpa only [map_mul, map_pow, map_zero, pow_succ', mul_assoc] using congrArg π hx)
    simpa only [mul_assoc, ← pow_succ'] using hz
  rw [(primeRadical_eq_bot_iff_P_11).mpr hsp] at hrad
  exact hrad

/-- Semiprime PI left principally injective rings are strongly π-regular. -/
@[dart_ring_theorem]
theorem T_101435 : P_11 R ∧ P_51 R ∧ P_95.left R → P_45 R := by
  rintro ⟨hsp, hpi, hi⟩
  obtain ⟨d, hd, h⟩ := annihilator_stabilizes hsp hpi
  intro a
  obtain ⟨b, hb⟩ := (P_95_iff R).mp hi (a ^ (d + 1)) (a ^ d) (h a)
  exact ⟨d, b, hd, hb⟩

/-- Semiprime PI right principally injective rings are strongly π-regular. -/
theorem T_101435_right : P_11 R ∧ P_51 R ∧ P_95.right R → P_45 R := by
  rintro ⟨hsp, hpi, hi⟩
  exact (P_45.symmetric_iff R).mpr (T_101435 (R := Rᵐᵒᵖ)
    ⟨P_11.symmetric hsp, P_51.symmetric hpi, hi⟩)

end DartLean
