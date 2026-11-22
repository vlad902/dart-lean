module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.Data.Matrix.Basic

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-!
# Krempa: matrices over `N` nil ⟹ `N[X]` is Jacobson radical

J. Krempa, *Logical connections between some open problems concerning nil rings*, Fund. Math.
**76** (1972) 121–130, Theorem 1 (the implication used by Puczyłowski–Smoktunowicz, Israel J.
Math. **124** (2001), §0): if `N` is a two-sided ideal of a ring `S` and every square matrix with
entries in `N` is nilpotent, then `N[X] ⊆ J(S[X])` (`Krempa.mem_jacobson`).

Proof.  For `h ∈ N[X]` of degree `< d`, write `s ∈ S[X]` as `Φ(σ) = ∑_{i<d} X^i σ_i(X^d)`.  Then
`h · Φ(σ) = Φ(H σ)` for the `d × d` matrix `H = L + U X` (`L`, `U` with entries in `N`), so
`(1 - h) Φ(σ) = Φ((1 - H) σ)`; `1 - H = (1 - L)(1 - G X)` with `L`, `G = (1-L)⁻¹U ∈ M_d(N)`
nilpotent is a unit, whence `1 - h` has a right inverse.  An ideal all of whose elements `f` make
`1 - f` right invertible is quasi-regular.
-/

namespace DartLean

namespace Krempa

open Polynomial
open scoped Matrix

variable {S : Type*} [Ring S]

/-- `p(X) ↦ p(X^d)`. -/
noncomputable def E (d : ℕ) : S[X] →+* S[X] :=
  eval₂RingHom' C (X ^ d) fun a => (commute_X_pow (C a) d).symm

@[simp] theorem E_C (d : ℕ) (a : S) : E d (C a) = C a := by simp [E]

@[simp] theorem E_X (d : ℕ) : E d (X : S[X]) = X ^ d := by simp [E]

/-- `Φ(σ) = ∑ X^i σ_i(X^d)`. -/
noncomputable def Φ (d : ℕ) (σ : Fin d → S[X]) : S[X] := ∑ i : Fin d, X ^ (i : ℕ) * E d (σ i)

theorem Φ_sub (d : ℕ) (σ τ : Fin d → S[X]) : Φ d (σ - τ) = Φ d σ - Φ d τ := by
  simp [Φ, mul_sub, Finset.sum_sub_distrib]

/-- The matrix of multiplication by `h`. -/
noncomputable def Hmat (h : S[X]) (d : ℕ) : Matrix (Fin d) (Fin d) S[X] := fun j i =>
  if (i : ℕ) ≤ j then C (h.coeff (j - i)) else C (h.coeff (d + j - i)) * X

theorem Hmat_term (h : S[X]) {d : ℕ} (k i : Fin d) :
    X ^ ((k + i : Fin d) : ℕ) * E d (Hmat h d (k + i) i) = C (h.coeff k) * X ^ ((k : ℕ) + i) := by
  have hk := k.isLt
  have hi := i.isLt
  simp only [Hmat]
  by_cases hlt : (k : ℕ) + i < d
  · have hval : ((k + i : Fin d) : ℕ) = k + i := by rw [Fin.val_add, Nat.mod_eq_of_lt hlt]
    rw [hval]
    simp only [show (i : ℕ) ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel, E_C]
    exact (commute_X_pow _ _).eq
  · have hval : ((k + i : Fin d) : ℕ) = k + i - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    simp only [show ¬ (i : ℕ) ≤ k + i - d by omega, ↓reduceIte,
      show d + (k + i - d) - (i : ℕ) = k by omega, map_mul, E_C, E_X]
    rw [← mul_assoc, (commute_X_pow _ _).eq, mul_assoc, ← pow_add,
      show (k : ℕ) + i - d + d = k + i by omega]

/-- **`h · Φ(σ) = Φ(H σ)`.** -/
theorem mul_Φ (h : S[X]) {d : ℕ} (hd : h.natDegree < d) (σ : Fin d → S[X]) :
    h * Φ d σ = Φ d (Hmat h d *ᵥ σ) := by
  have : NeZero d := ⟨by omega⟩
  have hsum : h = ∑ k : Fin d, C (h.coeff k) * X ^ (k : ℕ) := by
    conv_lhs => rw [h.as_sum_range' d hd]
    rw [Fin.sum_univ_eq_sum_range (fun k => C (h.coeff k) * X ^ k)]
    exact Finset.sum_congr rfl fun i _ => (C_mul_X_pow_eq_monomial).symm
  simp only [Φ, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hsum]
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun k => ?_
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc (X ^ _), Hmat_term, pow_add, mul_assoc, mul_assoc, mul_assoc]

variable (N : TwoSidedIdeal S)

/-- Right invertibility of `1 - h` for `h ∈ N[X]`. -/
theorem exists_right_inv
    (hN : ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) S), (∀ a b, M a b ∈ N) → IsNilpotent M)
    (h : S[X]) (hh : ∀ k, h.coeff k ∈ N) : ∃ s, (1 - h) * s = 1 := by
  classical
  set d := h.natDegree + 1
  let L : Matrix (Fin d) (Fin d) S := fun j i => if (i : ℕ) ≤ j then h.coeff (j - i) else 0
  let U : Matrix (Fin d) (Fin d) S := fun j i => if (i : ℕ) ≤ j then 0 else h.coeff (d + j - i)
  have hLN : ∀ a b, L a b ∈ N := fun a b => by
    simp only [L]; split_ifs
    · exact hh _
    · exact N.zero_mem
  have hUN : ∀ a b, U a b ∈ N := fun a b => by
    simp only [U]; split_ifs
    · exact N.zero_mem
    · exact hh _
  set Xm : Matrix (Fin d) (Fin d) S[X] := Matrix.diagonal fun _ => X
  have hXm : ∀ M : Matrix (Fin d) (Fin d) S[X], Commute Xm M := fun M =>
    Matrix.scalar_commute (n := Fin d) X (fun r => commute_X r) M
  have hH : Hmat h d = L.map C + U.map C * Xm := by
    ext j i : 1
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.mul_diagonal, Matrix.map_apply]
    simp only [Hmat, L, U]
    split_ifs <;> simp
  obtain ⟨u, hu⟩ := (hN d L hLN).isUnit_one_sub
  set G : Matrix (Fin d) (Fin d) S := (↑(u⁻¹) : Matrix (Fin d) (Fin d) S) * U
  have hGN : ∀ a b, G a b ∈ N := fun a b => by
    simp only [G, Matrix.mul_apply]
    exact Finset.sum_induction _ (· ∈ N) (fun _ _ => N.add_mem) N.zero_mem
      fun c _ => N.mul_mem_left _ _ (hUN c b)
  have hGnil : IsNilpotent (G.map C * Xm) := by
    obtain ⟨n, hn⟩ := hN d G hGN
    refine ⟨n, ?_⟩
    rw [(hXm _).symm.mul_pow, ← RingHom.mapMatrix_apply, ← map_pow, hn, map_zero, zero_mul]
  have hfac : 1 - Hmat h d = (1 - L.map C) * (1 - G.map C * Xm) := by
    have hLG : (1 - L.map C) * G.map C = U.map C := by
      have : (1 - L) * G = U := by rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]
      rw [← this]
      simp only [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one]
    rw [hH, mul_sub, mul_one, ← mul_assoc, hLG]; abel
  have hunit : IsUnit (1 - Hmat h d) := by
    rw [hfac]
    refine IsUnit.mul ?_ hGnil.isUnit_one_sub
    have : (1 - L.map C : Matrix (Fin d) (Fin d) S[X]) = (C : S →+* S[X]).mapMatrix (1 - L) := by
      simp [RingHom.mapMatrix_apply, map_sub, map_one]
    rw [this, ← hu]
    exact (Units.map _ u).isUnit
  obtain ⟨v, hv⟩ := hunit
  let e : Fin d → S[X] := Pi.single ⟨0, by omega⟩ 1
  set σ := (↑v⁻¹ : Matrix (Fin d) (Fin d) S[X]) *ᵥ e
  refine ⟨Φ d σ, ?_⟩
  have hdeg : h.natDegree < d := by omega
  have h1 : (1 - Hmat h d) *ᵥ σ = e := by
    rw [Matrix.mulVec_mulVec, ← hv, Units.mul_inv, Matrix.one_mulVec]
  have h2 : σ - Hmat h d *ᵥ σ = (1 - Hmat h d) *ᵥ σ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have h3 : Φ d e = 1 := by
    simp only [Φ, e]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero, mul_zero]
    · simp
  rw [sub_mul, one_mul, mul_Φ h hdeg σ, ← Φ_sub, h2, h1, h3]

/-- Membership in `N[X]`. -/
def InN (f : S[X]) : Prop := ∀ k, f.coeff k ∈ N

theorem InN.mul_left {f : S[X]} (hf : InN N f) (y : S[X]) : InN N (y * f) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_induction _ (· ∈ N) (fun _ _ => N.add_mem) N.zero_mem
    fun p _ => N.mul_mem_left _ _ (hf p.2)

theorem InN.mul_right {f : S[X]} (hf : InN N f) (y : S[X]) : InN N (f * y) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_induction _ (· ∈ N) (fun _ _ => N.add_mem) N.zero_mem
    fun p _ => N.mul_mem_right _ _ (hf p.1)

theorem InN.neg {f : S[X]} (hf : InN N f) : InN N (-f) := fun k => by
  rw [coeff_neg]; exact N.neg_mem (hf k)

/-- **Krempa, Theorem 1 (⟸).** -/
theorem mem_jacobson
    (hN : ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) S), (∀ a b, M a b ∈ N) → IsNilpotent M)
    {f : S[X]} (hf : ∀ k, f.coeff k ∈ N) : f ∈ Ring.jacobson S[X] := by
  have hunit : ∀ g : S[X], InN N g → IsUnit (1 - g) := by
    intro g hg
    obtain ⟨s, hs⟩ := exists_right_inv N hN g hg
    have hs' : s = 1 - -(g * s) := by
      rw [sub_neg_eq_add, add_comm, ← hs]; noncomm_ring
    obtain ⟨c, hc⟩ := exists_right_inv N hN _ ((hg.mul_right N s).neg N)
    rw [← hs'] at hc
    have hcg : c = 1 - g := by
      calc c = (1 - g) * s * c := by rw [hs, one_mul]
        _ = 1 - g := by rw [mul_assoc, hc, mul_one]
    exact ⟨⟨1 - g, s, hs, by rw [← hcg]; exact hc⟩, rfl⟩
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  have := hunit (-(y * f)) ((InN.mul_left N hf y).neg N)
  rwa [sub_neg_eq_add] at this

end Krempa

end DartLean
