module

public import DartLean.Slop.OreExtension.SkewLaurent
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import DartLean.Attributes

/-! # `RING_000109`: Cozzens' simple V-domain

Cozzens' simple V-domain L = 𝔽̄₂[t, t⁻¹; ρ] where ρ is Frobenius.
-/

@[expose] public section

open Multiplicative Polynomial

namespace DartLean

universe u

/-- `𝔽̄₂`, an algebraic closure of the two-element field (in an arbitrary universe, via the
`ULift` of `ZMod 2`, so that it can be fed to the universe-polymorphic `RingMetaProperty`s). -/
abbrev CozzensField : Type u := AlgebraicClosure (ULift.{u} (ZMod 2))

/-- The action of `Multiplicative ℤ` on `𝔽̄₂` by powers of the Frobenius automorphism
`ρ : a ↦ a²`.  `ρ` is bijective because `𝔽̄₂` is perfect. -/
noncomputable instance cozzensAction : MulSemiringAction (Multiplicative ℤ) CozzensField :=
  MulSemiringAction.compHom _ (zpowersHom (RingAut CozzensField) (frobeniusEquiv CozzensField 2))

/-- **`RING_000109`, Cozzens' simple V-domain.**  The twisted Laurent polynomial ring
`L = 𝔽̄₂[t, t⁻¹; ρ]` where `ρ` is the Frobenius `a ↦ a²` — the twisted group ring of `⟨ρ⟩ ≅ ℤ`
over `𝔽̄₂`.  Cozzens–Faith, *Simple Noetherian Rings*, Cambridge Tracts 69, Example 5.22, p. 95. -/
def R_109 : Type u := SkewLaurent CozzensField.{u}

noncomputable instance : Ring R_109.{u} := inferInstanceAs (Ring (SkewLaurent CozzensField.{u}))
instance : IsDomain R_109.{u} := inferInstanceAs (IsDomain (SkewLaurent CozzensField.{u}))
instance : Nontrivial R_109.{u} := inferInstanceAs (Nontrivial (SkewLaurent CozzensField.{u}))

namespace R_109

/-- The twisting automorphism is the `j`-th Frobenius: `σ^j(a) = a^(2^j)`. -/
lemma sg_natCast (j : ℕ) (a : CozzensField) :
    SkewLaurent.sg (j : ℤ) a = a ^ (2 ^ j) := by
  change ((frobeniusEquiv CozzensField 2) ^ ((j : ℤ))) a = _
  rw [zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]
  simp [iterateFrobeniusEquiv, iterateFrobenius_def]

/-- Coefficient extraction from a sum of monomials with pairwise distinct exponents. -/
lemma coeff_sum_C_mul_X_pow {K : Type*} [Field K] (β : ℕ → K) (ex : ℕ → ℕ) (s : Finset ℕ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, ex i = ex j → i = j) (i : ℕ) (hi : i ∈ s) :
    (∑ j ∈ s, C (β j) * X ^ (ex j)).coeff (ex i) = β i := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    intro h
    exact hne (hinj i hi j hj h).symm
  · intro h; exact absurd hi h

lemma two_pow_injective : ∀ i j : ℕ, (2 : ℕ) ^ i = 2 ^ j → i = j :=
  fun _ _ h => Nat.pow_right_injective le_rfl h

lemma two_pow_sub_one_injective : ∀ i j : ℕ, (2 : ℕ) ^ i - 1 = 2 ^ j - 1 → i = j := by
  intro i j h
  refine two_pow_injective i j ?_
  have hi : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_two_pow
  have hj : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_two_pow
  omega

/-- **Every twisted additive polynomial `∑ βⱼ a^(2ʲ)` with a nonzero top coefficient is
surjective on `𝔽̄₂`.**  It is an ordinary polynomial of degree `2^d ≥ 1`, so `∑ βⱼ aʲ = b` has a
root in the algebraically closed field `𝔽̄₂`. -/
theorem additiveSurjective : SkewLaurent.AdditiveSurjective CozzensField := by
  intro β d hd b
  set P : Polynomial CozzensField :=
    (∑ j ∈ Finset.range (d + 1), C (β j) * X ^ (2 ^ j)) - C b with hP
  have h2d : (0 : ℕ) < 2 ^ d := Nat.two_pow_pos d
  have hcoeff : P.coeff (2 ^ d) = β d := by
    rw [hP, coeff_sub, coeff_C, ite_eq_right h2d.ne', sub_zero]
    exact coeff_sum_C_mul_X_pow β (fun j => 2 ^ j) _
      (fun i _ j _ h => two_pow_injective i j h) d (by simp)
  have hdeg : P.degree ≠ 0 := by
    intro h0
    have hle := Polynomial.le_degree_of_ne_zero (p := P) (n := 2 ^ d) (by rw [hcoeff]; exact hd)
    rw [h0] at hle
    have : ((2 ^ d : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by exact_mod_cast hle
    rw [Nat.cast_le] at this
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨a, ?_⟩
  have heval : P.eval a = (∑ j ∈ Finset.range (d + 1), β j * a ^ (2 ^ j)) - b := by
    rw [hP]
    simp [eval_finsetSum]
  rw [ha] at heval
  have : (∑ j ∈ Finset.range (d + 1), β j * SkewLaurent.sg (j : ℤ) a)
      = ∑ j ∈ Finset.range (d + 1), β j * a ^ (2 ^ j) :=
    Finset.sum_congr rfl fun j _ => by rw [sg_natCast]
  rw [this]
  exact sub_eq_zero.mp heval.symm

/-- The cocycle `γ` of `SkewLaurent` is `γⱼ = c^(2ʲ - 1)` for the Frobenius twist. -/
lemma gam_eq (c : CozzensField) : ∀ j : ℕ, SkewLaurent.gam c j = c ^ (2 ^ j - 1)
  | 0 => by simp [SkewLaurent.gam]
  | (j + 1) => by
      have h1 : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [SkewLaurent.gam, gam_eq c j,
        show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, sg_natCast, ← pow_mul, ← pow_succ]
      congr 1
      omega

/-- **A twisted additive polynomial with nonzero constant and leading coefficients has a nonzero
root.**  Dividing `∑ αⱼ X^(2ʲ)` by `X` gives `∑ αⱼ X^(2ʲ - 1)`, a polynomial of degree `2ⁿ - 1 ≥ 1`
with nonzero constant term `α₀`; its root `c` in `𝔽̄₂` is therefore nonzero. -/
theorem additiveRoot : SkewLaurent.AdditiveRoot CozzensField := by
  intro α n hn h0 hnn
  set Q : Polynomial CozzensField :=
    ∑ j ∈ Finset.range (n + 1), C (α j) * X ^ (2 ^ j - 1) with hQ
  have h1n : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
  have hbig : (2 : ℕ) ≤ 2 ^ n := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hcoeff : Q.coeff (2 ^ n - 1) = α n :=
    coeff_sum_C_mul_X_pow α (fun j => 2 ^ j - 1) _
      (fun i _ j _ h => two_pow_sub_one_injective i j h) n (by simp)
  have hdeg : Q.degree ≠ 0 := by
    intro hz
    have hle := Polynomial.le_degree_of_ne_zero (p := Q) (n := 2 ^ n - 1)
      (by rw [hcoeff]; exact hnn)
    rw [hz] at hle
    have : ((2 ^ n - 1 : ℕ) : WithBot ℕ) ≤ ((0 : ℕ) : WithBot ℕ) := by exact_mod_cast hle
    rw [Nat.cast_le] at this
    omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Q hdeg
  have hQ0 : Q.eval 0 = α 0 := by
    rw [hQ, eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hne
      have : (1 : ℕ) ≤ 2 ^ j - 1 := by
        have : (2 : ℕ) ≤ 2 ^ j := by
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
        omega
      simp [zero_pow (by omega : 2 ^ j - 1 ≠ 0)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hcne : c ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hQ0]; exact hc)
  refine ⟨c, hcne, ?_⟩
  have heval : Q.eval c = ∑ j ∈ Finset.range (n + 1), α j * SkewLaurent.gam c j := by
    rw [hQ, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => by rw [gam_eq]; simp
  rw [← heval]; exact hc

end R_109

attribute [dart_ring] R_109

end DartLean
