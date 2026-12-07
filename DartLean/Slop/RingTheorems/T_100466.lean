module

public import Mathlib.Algebra.Ring.GeomSum

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Radicals.NITwoPrimal
public import DartLean.Slop.RingTheorems.T_147

@[expose] public section

universe u

namespace DartLean

/-! # `T_100466` — for Armendariz rings, NI ⟺ 2-primal

**Citation** (`T_100466/CITE.yaml`): Jineon Baek, Wooyoung Chin, Jiwoong Choi, Taehyun Eom,
Young Cheol Jeon and Yang Lee, *Insertion-of-factors-property on nilpotent elements*, Bulletin of
the Korean Mathematical Society 49 (2012), Proposition 2.8 ((2) ⟺ (3)), which rests on N. K. Kim,
K. H. Lee and Y. Lee, *Power series rings satisfying a zero divisor property*, Comm. Algebra 34
(2006), Lemma 2.3(5).  Same statement as the entry.

Proof.  2-primal ⟹ NI is `T_147`.  Conversely, in an Armendariz ring `a b = 0` and `s`
nilpotent give `a s b = 0` (`mul_mul_eq_zero_of_P_155`: `(a - a s x)(∑ sⁱ b xⁱ) = a b - a sⁿ b xⁿ
= 0`, read off the coefficient `-(a s) · b`).  Hence every "word" `x s₁ x s₂ ⋯ x` with `k`
copies of `x` and nilpotent `sᵢ` vanishes once `xᵏ = 0` (`Word.mul_mul_eq_zero`).  In an NI ring
`c r c r' c = c (r c r') c` doubles the number of copies of `x` in a word `c`, so by downward
induction and primeness every word lies in every prime ideal; in particular every nilpotent `x`
does, and `NITwoPrimal.P_34_of_P_33` finishes. -/

namespace ArmendarizTwoPrimal

open Polynomial

variable {R : Type u} [Ring R]

/-- **Armendariz insertion**: `a b = 0` and `s` nilpotent ⟹ `a s b = 0`. -/
theorem mul_mul_eq_zero_of_P_155 (h : P_155 R) {a b s : R} (hab : a * b = 0)
    (hs : IsNilpotent s) : a * s * b = 0 := by
  obtain ⟨n, hn⟩ := hs
  have hn' : s ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  set f : R[X] := C a * (1 - C s * X) with hf
  set g : R[X] := (∑ i ∈ Finset.range (n + 1), (C s * X) ^ i) * C b with hg
  have hfg : f * g = 0 := by
    have hpow : (C s * X) ^ (n + 1) = 0 := by
      rw [((Polynomial.commute_X (C s)).symm).mul_pow, ← C_pow, hn', C_0, zero_mul]
    calc f * g = C a * ((1 - C s * X) * ∑ i ∈ Finset.range (n + 1), (C s * X) ^ i) * C b := by
          simp only [hf, hg, mul_assoc]
      _ = C (a * b) := by rw [mul_neg_geom_sum, hpow, sub_zero, mul_one, C_mul]
      _ = 0 := by rw [hab, C_0]
  have h10 := h f g hfg 1 0
  have hf1 : f.coeff 1 = -(a * s) := by
    rw [hf, mul_sub, mul_one, ← mul_assoc, ← C_mul, coeff_sub, coeff_C_mul_X, coeff_C]
    simp
  have hp : ∀ i : ℕ, (C s * X) ^ i = C (s ^ i) * X ^ i := fun i => by
    rw [((Polynomial.commute_X (C s)).symm).mul_pow, C_pow]
  have hg0 : g.coeff 0 = b := by
    rw [hg, coeff_mul_C, finsetSum_coeff]
    simp only [hp, coeff_C_mul_X_pow]
    simp
  rw [hf1, hg0, neg_mul, neg_eq_zero] at h10
  exact h10

/-- Words `x s₁ x s₂ ⋯ x` in `x` with nilpotent separators, indexed by the number of copies of
`x`. -/
inductive Word (x : R) : ℕ → R → Prop
  | base : Word x 1 x
  | cat {k l : ℕ} {c d s : R} : Word x k c → Word x l d → IsNilpotent s →
      Word x (k + l) (c * s * d)

namespace Word

variable {x : R}

theorem one_le {k : ℕ} {c : R} (hw : Word x k c) : 1 ≤ k := by
  induction hw with
  | base => exact le_rfl
  | cat _ _ _ ih _ => omega

theorem isNilpotent (hNI : P_33 R) (hx : IsNilpotent x) {k : ℕ} {c : R} (hw : Word x k c) :
    IsNilpotent c := by
  induction hw with
  | base => exact hx
  | @cat k l c d s _ _ _ ihc _ => exact hNI.2.2 _ d (hNI.2.2 c s ihc)

/-- In an Armendariz ring, replacing a block `xᵏ` of a zero product by a word with `k` copies of
`x` keeps it zero. -/
theorem mul_mul_eq_zero (h : P_155 R) {k : ℕ} {c : R} (hw : Word x k c) :
    ∀ u v : R, u * x ^ k * v = 0 → u * c * v = 0 := by
  induction hw with
  | base => intro u v huv; simpa using huv
  | @cat k l c d s _ _ hs ihc ihd =>
    intro u v huv
    have h1 : u * c * (x ^ l * v) = 0 :=
      ihc u _ (by rw [← huv, pow_add]; simp only [mul_assoc])
    have h2 : u * c * s * (x ^ l * v) = 0 := mul_mul_eq_zero_of_P_155 h h1 hs
    have h3 := ihd (u * c * s) v (by rw [← h2]; simp only [mul_assoc])
    rw [← h3]; simp only [mul_assoc]

end Word

/-- **Armendariz ∧ NI**: every nilpotent element lies in every prime ideal. -/
theorem mem_of_isNilpotent (h : P_155 R) (hNI : P_33 R) (P : TwoSidedIdeal R)
    (hP : IsPrimeIdeal P) (x : R) (hx : IsNilpotent x) : x ∈ P := by
  obtain ⟨m, hm⟩ := hx
  have key : ∀ d : ℕ, ∀ k : ℕ, ∀ c : R, Word x k c → m ≤ k + d → c ∈ P := by
    intro d
    induction d with
    | zero =>
      intro k c hw hk
      have hxk : x ^ k = 0 := pow_eq_zero_of_le (by omega) hm
      have := hw.mul_mul_eq_zero h 1 1 (by rw [hxk, mul_zero, zero_mul])
      rw [one_mul, mul_one] at this
      rw [this]; exact P.zero_mem
    | succ d ih =>
      intro k c hw hk
      have hk1 := hw.one_le
      have hcn := hw.isNilpotent hNI ⟨m, hm⟩
      have hcrc : ∀ r : R, c * r * c ∈ P := by
        intro r
        have hall : ∀ r' : R, c * r * c * r' * c ∈ P := by
          intro r'
          have hs : IsNilpotent (r * c * r') := hNI.2.2 _ r' (hNI.2.1 c r hcn)
          have := ih (k + k) _ (Word.cat hw hw hs) (by omega)
          have heq : c * (r * c * r') * c = c * r * c * r' * c := by simp only [mul_assoc]
          rwa [heq] at this
        rcases hP.2 _ _ hall with h1 | h1
        · exact h1
        · exact P.mul_mem_left _ _ h1
      rcases hP.2 c c hcrc with h1 | h1 <;> exact h1
  exact key m 1 x Word.base (by omega)

/-- **Armendariz ∧ NI ⟹ 2-primal.** -/
theorem P_34_of_P_155_of_P_33 (h : P_155 R) (hNI : P_33 R) : P_34 R :=
  NITwoPrimal.P_34_of_P_33 hNI (mem_of_isNilpotent h hNI)

end ArmendarizTwoPrimal

/-- **T_100466**: an Armendariz ring is NI iff it is 2-primal. -/
@[dart_ring_theorem]
theorem T_100466 {R : Type u} [Ring R] :
    P_155 R ∧ P_33 R ↔ P_155 R ∧ P_34 R :=
  and_congr_right_iff.mpr fun h => ⟨ArmendarizTwoPrimal.P_34_of_P_155_of_P_33 h, T_147⟩

end DartLean
