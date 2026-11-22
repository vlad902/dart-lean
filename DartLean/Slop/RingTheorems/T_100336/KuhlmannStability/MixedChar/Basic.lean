module

public import Mathlib.Data.Nat.Choose.Dvd
public import DartLean.Slop.RingTheorems.T_100336.KuhlmannStability.EqualChar.ArtinSchreier
public import DartLean.Slop.Valuation.RankOneComplete

@[expose] public section

/-!
# Algebra of `p`-th roots of `1`-units (Kuhlmann 2010 §2.2)

Generic helpers for the mixed-characteristic normal form.  Throughout `C` is an element with
`C ^ (p - 1) = -p`, so that the substitution
`X = 1 + t θ` transforms `X ^ p = 1 + b` into a monic equation for `θ` (Kuhlmann 2010, (2.2)–(2.5)):

* `add_pow_eq_sum_Ico`, `one_add_pow_eq` — the binomial expansion with the outer terms split off.
* `kummerCoeff`, `kummer_identity` — `t ^ p (θ ^ p + Σ cᵢ θⁱ) = (1 + t θ) ^ p - 1` for
  `cᵢ = -(binom p i / p) C ^ (i-1) r ^ (p-i)`, `r t = C`.
* `valuation_add_pow_sub_le`, `valuation_sum_pow_sub_le` — `(Σ xᵢ) ^ p ≡ Σ xᵢ ^ p mod p`.
* `valuation_step_le` — the error term of one replacement step of the normal form.
* `exists_kummer_root` — Hensel's lemma for the transformed polynomial; in particular
  `exists_pow_eq_one_add` (Kuhlmann 2010, Lemma 2.10: `1`-units of level `> p/(p-1) v(p)` are
  `p`-th powers) and `exists_eq_mul_pow` (Corollary 2.11 a)).
* `natDegree_minpoly_residue_of_artinSchreier'` — the residue `Artin–Schreier` criterion with
  only the residue field of characteristic `p`.
-/

universe u

namespace DartLean

open IsLocalRing Polynomial

section Binomial

variable {R : Type*} [CommRing R]

theorem add_pow_eq_sum_Ico (p : ℕ) (hp : 1 ≤ p) (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p + ∑ i ∈ Finset.Ico 1 p, (p.choose i : R) * a ^ i * b ^ (p - i) := by
  rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  rw [show (0 : ℕ) + 1 = 1 from rfl]
  have : ∑ i ∈ Finset.Ico 1 p, a ^ i * b ^ (p - i) * (p.choose i : R) =
      ∑ i ∈ Finset.Ico 1 p, (p.choose i : R) * a ^ i * b ^ (p - i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  ring

theorem one_add_pow_eq (p : ℕ) (hp : 1 ≤ p) (y : R) :
    (1 + y) ^ p = 1 + y ^ p + ∑ i ∈ Finset.Ico 1 p, (p.choose i : R) * y ^ i := by
  rw [add_comm (1 : R) y, add_pow_eq_sum_Ico p hp]
  simp only [one_pow, mul_one]
  ring

/-- The coefficients of the transformed Kummer polynomial (Kuhlmann 2010, (2.5)). -/
def kummerCoeff (p : ℕ) (C r : R) (i : ℕ) : R :=
  -((p.choose i / p : ℕ) : R) * C ^ (i - 1) * r ^ (p - i)

/-- **The substitution `X = 1 + t θ`** (Kuhlmann 2010, (2.3)–(2.4)). -/
theorem kummer_identity (p : ℕ) [hp : Fact p.Prime] {C r t : R} (hC : C ^ (p - 1) = -(p : R))
    (hrt : r * t = C) (θ : R) :
    t ^ p * (θ ^ p + ∑ i ∈ Finset.Ico 1 p, kummerCoeff p C r i * θ ^ i) =
      (1 + t * θ) ^ p - 1 := by
  rw [one_add_pow_eq p hp.out.one_lt.le, mul_add, Finset.mul_sum, mul_pow]
  have key : ∀ i ∈ Finset.Ico 1 p, t ^ p * (kummerCoeff p C r i * θ ^ i) =
      (p.choose i : R) * (t * θ) ^ i := by
    intro i hi
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.1 hi
    have hdvd : p ∣ p.choose i := Nat.Prime.dvd_choose_self hp.out (by omega) hip
    have hq : ((p.choose i / p : ℕ) : R) * p = p.choose i := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    have ht : t ^ p = t ^ (p - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hip.le]
    have hCC : C ^ (i - 1) * C ^ (p - i) = -(p : R) := by
      rw [← pow_add, ← hC]; congr 1; omega
    calc t ^ p * (kummerCoeff p C r i * θ ^ i)
        = -((p.choose i / p : ℕ) : R) * (C ^ (i - 1) * (r * t) ^ (p - i)) * (t * θ) ^ i := by
          rw [ht]; unfold kummerCoeff; ring
      _ = _ := by rw [hrt, hCC, ← hq]; ring
  rw [Finset.sum_congr rfl key]
  ring

theorem kummerCoeff_one (p : ℕ) [hp : Fact p.Prime] (C : R) : kummerCoeff p C 1 1 = -1 := by
  unfold kummerCoeff
  rw [Nat.choose_one_right, Nat.div_self hp.out.pos]
  simp

end Binomial

section Valuation

variable {N : Type*} [Field N] (O : ValuationSubring N)

theorem valuation_natCast_le_one (n : ℕ) : O.valuation (n : N) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (_root_.natCast_mem O.toSubring n)

theorem valuation_intCast_le_one (n : ℤ) : O.valuation (n : N) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (_root_.intCast_mem O.toSubring n)

variable (p : ℕ) [hp : Fact p.Prime]

theorem valuation_choose_le {i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    O.valuation (p.choose i : N) ≤ O.valuation (p : N) := by
  have hdvd : p ∣ p.choose i := Nat.Prime.dvd_choose_self hp.out (by omega) hip
  rw [← Nat.div_mul_cancel hdvd, Nat.cast_mul, map_mul]
  calc _ ≤ 1 * O.valuation (p : N) := mul_le_mul_left (valuation_natCast_le_one O _) _
    _ = _ := one_mul _

variable {O}

/-- `(a + b) ^ p ≡ a ^ p + b ^ p` modulo `p · m ^ p`. -/
theorem valuation_add_pow_sub_le {a b : N} {m : O.ValueGroup} (ha : O.valuation a ≤ m)
    (hb : O.valuation b ≤ m) :
    O.valuation ((a + b) ^ p - a ^ p - b ^ p) ≤ O.valuation (p : N) * m ^ p := by
  rw [add_pow_eq_sum_Ico p hp.out.one_lt.le, show ∀ x y z : N, x + y + z - x - y = z from
    fun _ _ _ => by ring]
  refine Valuation.map_sum_le _ fun i hi => ?_
  obtain ⟨hi1, hip⟩ := Finset.mem_Ico.1 hi
  rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
  refine mul_le_mul' (valuation_choose_le O p hi1 hip) ?_
  calc O.valuation a ^ i * O.valuation b ^ (p - i) ≤ m ^ i * m ^ (p - i) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le ha i) (pow_le_pow_left₀ zero_le hb _)
    _ = m ^ p := by rw [← pow_add, Nat.add_sub_cancel' hip.le]

/-- `(Σ xᵢ) ^ p ≡ Σ xᵢ ^ p` modulo `p · m ^ p`. -/
theorem valuation_sum_pow_sub_le {ι : Type*} (s : Finset ι) (x : ι → N) {m : O.ValueGroup}
    (hx : ∀ i ∈ s, O.valuation (x i) ≤ m) :
    O.valuation ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) ≤ O.valuation (p : N) * m ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs : O.valuation (∑ i ∈ s, x i) ≤ m :=
      Valuation.map_sum_le _ fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have h1 := valuation_add_pow_sub_le p (hx a (Finset.mem_insert_self a s)) hs
    have h2 := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have : (x a + ∑ i ∈ s, x i) ^ p - (x a ^ p + ∑ i ∈ s, x i ^ p) =
        ((x a + ∑ i ∈ s, x i) ^ p - x a ^ p - (∑ i ∈ s, x i) ^ p) +
          ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) := by ring
    rw [this]
    exact Valuation.map_add_le _ h1 h2

/-- **One replacement step** (Kuhlmann 2010, proof of Prop 4.6/4.13).  If `σ ^ p ≡ L` modulo
`p m ^ p` with `v σ ≤ m < 1`, and `v R ≤ m ^ p`, then dividing `1 + L + R` by `(1 + σ) ^ p`
gives `1 + R - p σ` up to an error of value `≤ max (v(p) m ²) (m ^ p) ²`. -/
theorem valuation_step_le {σ L R : N} {m : O.ValueGroup} (hm : m < 1)
    (hσ : O.valuation σ ≤ m) (hL : O.valuation (σ ^ p - L) ≤ O.valuation (p : N) * m ^ p)
    (hR : O.valuation R ≤ m ^ p) :
    (1 + σ) ^ p ≠ 0 ∧ O.valuation ((1 + L + R) / (1 + σ) ^ p - 1 - R + p * σ) ≤
      max (O.valuation (p : N) * m ^ 2) (m ^ p * m ^ p) := by
  have hp1 := hp.out.one_lt
  set vp := O.valuation (p : N)
  have hvp : vp ≤ 1 := valuation_natCast_le_one O p
  have hm1 : m ≤ 1 := hm.le
  set S := (1 + σ) ^ p with hS
  -- the expansion of `S - 1`
  have hS1 : S - 1 = σ ^ p + ∑ i ∈ Finset.Ico 1 p, (p.choose i : N) * σ ^ i := by
    rw [hS, one_add_pow_eq p hp1.le]; ring
  have hσi : ∀ i, 1 ≤ i → O.valuation (σ ^ i) ≤ m := fun i hi => by
    rw [map_pow]
    calc O.valuation σ ^ i ≤ m ^ i := pow_le_pow_left₀ zero_le hσ i
      _ ≤ m ^ 1 := pow_le_pow_right_of_le_one' hm1 hi
      _ = m := pow_one m
  have hmid : O.valuation (∑ i ∈ Finset.Ico 1 p, (p.choose i : N) * σ ^ i) ≤ vp * m := by
    refine Valuation.map_sum_le _ fun i hi => ?_
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.1 hi
    rw [map_mul]
    exact mul_le_mul' (valuation_choose_le O p hi1 hip) (hσi i hi1)
  have hσp : O.valuation (σ ^ p) ≤ m ^ p := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hσ p
  have hS1v : O.valuation (S - 1) ≤ max (m ^ p) (vp * m) := by
    rw [hS1]; exact Valuation.map_add_le_max' _ _ _ |>.trans (max_le_max hσp hmid)
  have hmaxm : max (m ^ p) (vp * m) ≤ m :=
    max_le (by simpa using pow_le_pow_right_of_le_one' hm1 hp1.le)
      (by simpa using mul_le_mul_left hvp m)
  have hSv : O.valuation S = 1 := by
    have h1 : O.valuation (S - 1) < 1 := lt_of_le_of_lt (hS1v.trans hmaxm) hm
    have : S = 1 + (S - 1) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h1), map_one]
  have hS0 : S ≠ 0 := by intro h; rw [h, map_zero] at hSv; exact zero_ne_one hSv
  refine ⟨hS0, ?_⟩
  set M := max (vp * m ^ 2) (m ^ p * m ^ p)
  -- the numerator
  have hnum : (1 + L + R) / S - 1 - R + p * σ =
      (-(∑ i ∈ Finset.Ico 2 p, (p.choose i : N) * σ ^ i) - (σ ^ p - L) - R * (S - 1) +
        p * σ * (S - 1)) / S := by
    have hsplit : ∑ i ∈ Finset.Ico 1 p, (p.choose i : N) * σ ^ i =
        p * σ + ∑ i ∈ Finset.Ico 2 p, (p.choose i : N) * σ ^ i := by
      rw [Finset.sum_eq_sum_Ico_succ_bot hp1]; simp
    field_simp
    rw [show S = 1 + (S - 1) by ring, hS1, hsplit]
    ring
  rw [hnum, map_div₀, hSv, div_one]
  have hm2 : m ^ p ≤ m ^ 2 := pow_le_pow_right_of_le_one' hm1 hp.out.two_le
  have hA : O.valuation (∑ i ∈ Finset.Ico 2 p, (p.choose i : N) * σ ^ i) ≤ M := by
    refine le_max_of_le_left (Valuation.map_sum_le _ fun i hi => ?_)
    obtain ⟨hi2, hip⟩ := Finset.mem_Ico.1 hi
    rw [map_mul, map_pow]
    refine mul_le_mul' (valuation_choose_le O p (by omega) hip) ?_
    calc O.valuation σ ^ i ≤ m ^ i := pow_le_pow_left₀ zero_le hσ i
      _ ≤ m ^ 2 := pow_le_pow_right_of_le_one' hm1 hi2
  have hB : O.valuation (σ ^ p - L) ≤ M :=
    le_max_of_le_left (hL.trans (mul_le_mul_right hm2 _))
  have hC : O.valuation (R * (S - 1)) ≤ M := by
    rw [map_mul]
    refine (mul_le_mul' hR hS1v).trans ?_
    rcases le_total (m ^ p) (vp * m) with h | h
    · rw [max_eq_right h]
      refine le_max_of_le_left ?_
      calc m ^ p * (vp * m) = vp * (m ^ p * m) := mul_left_comm _ _ _
        _ ≤ vp * (m * m) := mul_le_mul_right (mul_le_mul_left
            (by simpa using pow_le_pow_right_of_le_one' hm1 hp1.le) _) _
        _ = vp * m ^ 2 := by rw [sq]
    · rw [max_eq_left h]; exact le_max_right _ _
  have hD : O.valuation (p * σ * (S - 1)) ≤ M := by
    rw [map_mul, map_mul]
    refine le_max_of_le_left ((mul_le_mul' (mul_le_mul_right hσ _) (hS1v.trans hmaxm)).trans ?_)
    rw [mul_assoc, ← sq]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hB) hC) hD
  rwa [Valuation.map_neg]

end Valuation

section Integral

variable {F : Type*} [Field F] (W : ValuationSubring F)

/-- A root of a monic polynomial with integral coefficients is integral (valuation form). -/
theorem valuation_le_one_of_pow_add_sum_eq {p : ℕ} (hp : 0 < p) {θ A : F} {c : ℕ → F}
    (hc : ∀ i ∈ Finset.Ico 1 p, W.valuation (c i) ≤ 1) (hA : W.valuation A ≤ 1)
    (h : θ ^ p + ∑ i ∈ Finset.Ico 1 p, c i * θ ^ i = A) : W.valuation θ ≤ 1 := by
  by_contra hθ
  rw [not_le] at hθ
  have hsum : W.valuation (∑ i ∈ Finset.Ico 1 p, c i * θ ^ i) < W.valuation (θ ^ p) := by
    rcases (Finset.Ico 1 p).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, map_zero, map_pow]
      exact pow_pos (lt_trans zero_lt_one hθ) p
    refine Valuation.map_sum_lt _ (by
      rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hθ).ne') fun i hi => ?_
    obtain ⟨-, hip⟩ := Finset.mem_Ico.1 hi
    rw [map_mul, map_pow, map_pow]
    calc W.valuation (c i) * W.valuation θ ^ i ≤ 1 * W.valuation θ ^ i :=
          mul_le_mul_left (hc i hi) _
      _ = W.valuation θ ^ i := one_mul _
      _ < W.valuation θ ^ p := pow_lt_pow_right₀ hθ hip
  have : W.valuation A = W.valuation (θ ^ p) := by
    rw [← h, Valuation.map_add_eq_of_lt_left _ hsum]
  rw [this, map_pow] at hA
  exact absurd hA (not_le.2 (one_lt_pow₀ hθ hp.ne'))

end Integral

section Hensel

variable {N : Type*} [Field N] (O : ValuationSubring N) (p : ℕ) [hp : Fact p.Prime]

/-- **Hensel's lemma for the transformed Kummer polynomial** (Kuhlmann 2010, proof of
Lemmas 2.9–2.10): if `A ∈ O` is residually in `℘`, then `1 + C ^ p A` is a `p`-th power. -/
theorem exists_kummer_root (hO : IsRankOneComplete O) [CharP (ResidueField O) p] {C : N}
    (hC : C ^ (p - 1) = -(p : N)) (hCv : O.valuation C < 1) {A z : N} (hA : A ∈ O)
    (hz : z ∈ O) (h : O.valuation (z ^ p - z - A) < 1) :
    ∃ η ∈ O, (1 + C * η) ^ p = 1 + C ^ p * A := by
  classical
  have hp1 := hp.out.one_lt
  have := henselianLocalRing_of_isRankOneComplete O hO
  have hCO : C ∈ O := (O.valuation_le_one_iff C).1 hCv.le
  set Cc : O := ⟨C, hCO⟩
  set kO : ℕ → O := fun i => kummerCoeff p Cc 1 i with hkO
  have hkO1 : kO 1 = -1 := kummerCoeff_one p Cc
  have hkOv : ∀ i ∈ Finset.Ico 2 p, O.valuation ((kO i : O) : N) < 1 := by
    intro i hi
    obtain ⟨hi2, -⟩ := Finset.mem_Ico.1 hi
    simp only [hkO, kummerCoeff, one_pow, mul_one]
    push_cast
    rw [neg_mul, Valuation.map_neg, map_mul, map_pow]
    calc O.valuation ((p.choose i / p : ℕ) : N) * O.valuation C ^ (i - 1) ≤
          1 * O.valuation C ^ (i - 1) := mul_le_mul_left (valuation_natCast_le_one O _) _
      _ = O.valuation C ^ (i - 1) := one_mul _
      _ < 1 := pow_lt_one₀ zero_le hCv (by omega)
  set A' : O := ⟨A, hA⟩
  set f : O[X] := X ^ p + ∑ i ∈ Finset.Ico 1 p, Polynomial.C (kO i) * X ^ i - Polynomial.C A'
    with hf
  have hfm : f.Monic := by
    rw [hf, add_sub_assoc]
    refine (monic_X_pow p).add_of_left ?_
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
      refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
      exact_mod_cast (Finset.mem_Ico.1 hi).2
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)
  -- the residue of `f` is `X ^ p - X - Ā`
  have hfres : f.map (residue O) = X ^ p - X - Polynomial.C (residue O A') := by
    have hterm : ∀ i ∈ Finset.Ico 2 p, (Polynomial.C (residue O (kO i)) * X ^ i :
        (ResidueField O)[X]) = 0 := by
      intro i hi
      rw [(residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 (hkOv i hi)), map_zero,
        zero_mul]
    simp only [hf, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X,
      Polynomial.map_sum, Polynomial.map_mul, map_C]
    rw [Finset.sum_eq_sum_Ico_succ_bot hp1, Finset.sum_eq_zero hterm, hkO1]
    simp [sub_eq_add_neg]
  have hreseval : ∀ (P : O[X]) (a : O), residue O (P.eval a) = (P.map (residue O)).eval
      (residue O a) := fun P a => by rw [eval_map, eval₂_hom]
  set z' : O := ⟨z, hz⟩
  have h1 : f.eval z' ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, hreseval, hfres]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    rw [← map_pow, ← map_sub, ← map_sub, residue_eq_zero_iff, O.valuation_lt_one_iff]
    exact h
  have h2 : IsUnit (f.derivative.eval z') := by
    rw [← residue_ne_zero_iff_isUnit, hreseval, ← derivative_map, hfres]
    simp only [derivative_sub, derivative_X_pow, derivative_X, derivative_C, sub_zero,
      eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one]
    rw [CharP.cast_eq_zero, zero_mul, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  obtain ⟨η, hη, -⟩ := HenselianLocalRing.is_henselian f hfm z' h1 h2
  refine ⟨η, η.property, ?_⟩
  have hroot := congrArg Subtype.val hη.eq_zero
  simp only [hf, eval_sub, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hroot
  push_cast at hroot
  have hroot' : (η : N) ^ p + ∑ i ∈ Finset.Ico 1 p, kummerCoeff p C 1 i * (η : N) ^ i = A := by
    rw [← sub_eq_zero, ← hroot]
    congr 2
  have := kummer_identity p hC (one_mul C) (η : N)
  rw [hroot'] at this
  linear_combination -this

variable {O p}

theorem valuation_C_lt_one [CharP (ResidueField O) p] {C : N} (hC : C ^ (p - 1) = -(p : N)) :
    O.valuation C < 1 := by
  have hp1 := hp.out.one_lt
  have hpv : O.valuation (p : N) < 1 := by
    have hpO : ((p : O) : N) = (p : N) := by push_cast; rfl
    rw [← hpO, ← O.valuation_lt_one_iff, ← residue_eq_zero_iff, map_natCast,
      CharP.cast_eq_zero]
  by_contra hcon
  rw [not_lt] at hcon
  have : 1 ≤ O.valuation C ^ (p - 1) := one_le_pow₀ hcon
  rw [← map_pow, hC, Valuation.map_neg] at this
  exact absurd hpv (not_lt.2 this)

/-- **Kuhlmann 2010, Lemma 2.10**: `1`-units of level `> p/(p-1) · v(p)` are `p`-th powers. -/
theorem exists_pow_eq_one_add (hO : IsRankOneComplete O) [CharP (ResidueField O) p] {C : N}
    (hC : C ^ (p - 1) = -(p : N)) {b : N} (hb : O.valuation b < O.valuation C ^ p) :
    ∃ w : N, w ^ p = 1 + b := by
  have hC0 : C ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.out.ne_zero] at hb
    exact absurd hb (not_lt.2 zero_le)
  have hCp : O.valuation (C ^ p) ≠ 0 := (_root_.map_ne_zero _).2 (pow_ne_zero _ hC0)
  have hAv : O.valuation (b / C ^ p) < 1 := by
    rw [map_div₀, div_lt_one₀ (pos_iff_ne_zero.2 hCp), map_pow]; exact hb
  obtain ⟨η, -, hη⟩ := exists_kummer_root O p hO hC (valuation_C_lt_one hC)
    ((O.valuation_le_one_iff _).1 hAv.le) O.zero_mem (by simpa [zero_pow hp.out.ne_zero] using hAv)
  exact ⟨1 + C * η, by rw [hη, mul_div_cancel₀ _ (pow_ne_zero _ hC0)]⟩

/-- **Kuhlmann 2010, Corollary 2.11 a)**: changing a unit by less than `p/(p-1) · v(p)` does not
change its class modulo `p`-th powers. -/
theorem exists_eq_mul_pow (hO : IsRankOneComplete O) [CharP (ResidueField O) p] {C : N}
    (hC : C ^ (p - 1) = -(p : N)) {u₁ u₂ : N} (hu₂ : O.valuation u₂ = 1)
    (h : O.valuation (u₁ - u₂) < O.valuation C ^ p) : ∃ w : N, u₁ = u₂ * w ^ p := by
  have hu₂0 : u₂ ≠ 0 := by intro h0; rw [h0, map_zero] at hu₂; exact zero_ne_one hu₂
  obtain ⟨w, hw⟩ := exists_pow_eq_one_add hO hC (b := (u₁ - u₂) / u₂)
    (by rw [map_div₀, hu₂, div_one]; exact h)
  exact ⟨w, by rw [hw]; field_simp; ring⟩

end Hensel

section Residue

variable {N E : Type u} [Field N] [Field E] [Algebra N E] {O : ValuationSubring N}
  {W : ValuationSubring E} [Algebra O W]
  (hOW : ∀ r : O, ((algebraMap O W r : W) : E) = algebraMap N E r) [IsLocalHom (algebraMap O W)]
  (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField O) p]
include hOW

/-- If `θ ^ p - θ ≡ A` and `A` is residually not in `℘`, the residue of `θ` has degree `p`
(only the residue field is assumed of characteristic `p`). -/
theorem natDegree_minpoly_residue_of_artinSchreier' {θ : E} (hθ : θ ∈ W) {A : N}
    (hA : A ∈ O) (hres : W.valuation (θ ^ p - θ - algebraMap N E A) < 1)
    (hnot : ∀ z ∈ O, ¬ O.valuation (z ^ p - z - A) < 1) :
    (minpoly (ResidueField O) (residue W ⟨θ, hθ⟩)).natDegree = p := by
  set Ab := residue O ⟨A, hA⟩
  refine natDegree_minpoly_of_artinSchreier p (a := Ab) ?_ ?_
  · rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow, ← sub_eq_zero, ← map_sub,
      ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
    push_cast
    rw [hOW]
    exact hres
  · intro b hb
    obtain ⟨z, rfl⟩ := residue_surjective b
    rw [← map_pow, ← map_sub, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      O.valuation_lt_one_iff] at hb
    exact hnot z z.property hb

end Residue

end DartLean
