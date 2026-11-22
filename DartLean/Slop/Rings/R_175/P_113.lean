module

public import DartLean.RingProperties.P_113.Def
public import DartLean.Slop.Rings.R_175.Def

@[expose] public section

/-! Unlike `R_184` (`PowerSeries ℚ`, a DVR, whose Euclidean structure comes from
`IsDiscreteValuationRing.toEuclideanDomain`), `ℚ[T;T⁻¹]` is *not* local (infinitely many maximal
ideals `(T - a)`). This section builds a Euclidean structure
by hand: every `f : ℚ[T;T⁻¹]` is `p * T ^ n` for an ordinary polynomial `p`, and the Euclidean
size `deg f` is the least `d` admitting such a representative with `p.degree < d`. Division is
inherited from `ℚ[X]` after clearing denominators by a power of `T`. -/
namespace R_175

open Polynomial LaurentPolynomial

private lemma mul_T_cancel {x y : ℚ[T;T⁻¹]} {n : ℤ} (h : x * T n = y * T n) : x = y := by
  have h2 : x * T n * T (-n) = y * T n * T (-n) := by rw [h]
  rwa [mul_assoc, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, mul_one] at h2

private lemma toLaurent_shift (p : ℚ[X]) (m : ℕ) (n : ℤ) :
    Polynomial.toLaurent (p * X ^ m) * T n = Polynomial.toLaurent p * T (n + m) := by
  rw [map_mul, Polynomial.toLaurent_X_pow, T_add]; ring

private lemma toLaurent_shift' (p : ℚ[X]) (m : ℕ) :
    Polynomial.toLaurent (p * X ^ m) = Polynomial.toLaurent p * T m := by
  have := toLaurent_shift p m 0
  rwa [T_zero, mul_one, zero_add] at this

/-- The Euclidean size of a Laurent polynomial: the least `d` such that `f = p * T ^ n` for some
ordinary polynomial `p` of degree `< d`. So `deg 0 = 0`, `deg (unit) = 1`, and in general
`deg f = 1 + (top degree of `f`) - (bottom degree of `f`)`. -/
private noncomputable def deg (f : ℚ[T;T⁻¹]) : ℕ :=
  sInf {d : ℕ | ∃ (n : ℤ) (p : ℚ[X]),
    Polynomial.toLaurent p = f * T n ∧ p.degree < (d : WithBot ℕ)}

private lemma degSet_nonempty (f : ℚ[T;T⁻¹]) :
    {d : ℕ | ∃ (n : ℤ) (p : ℚ[X]),
      Polynomial.toLaurent p = f * T n ∧ p.degree < (d : WithBot ℕ)}.Nonempty := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  refine ⟨p.natDegree + 1, n, p, hp, lt_of_le_of_lt Polynomial.degree_le_natDegree ?_⟩
  exact_mod_cast Nat.lt_succ_self _

private lemma deg_le {f : ℚ[T;T⁻¹]} {d : ℕ} {n : ℤ} {p : ℚ[X]}
    (h : Polynomial.toLaurent p = f * T n) (hd : p.degree < (d : WithBot ℕ)) : deg f ≤ d :=
  Nat.sInf_le ⟨n, p, h, hd⟩

private lemma deg_spec (f : ℚ[T;T⁻¹]) :
    ∃ (n : ℤ) (p : ℚ[X]), Polynomial.toLaurent p = f * T n ∧ p.degree < (deg f : WithBot ℕ) :=
  Nat.sInf_mem (degSet_nonempty f)

/-- Every nonzero Laurent polynomial has a *reduced* representative: `f = p * T ^ n` with
`p.coeff 0 ≠ 0`. -/
private lemma exists_reduced (f : ℚ[T;T⁻¹]) (hf : f ≠ 0) :
    ∃ (n : ℤ) (p : ℚ[X]), Polynomial.toLaurent p = f * T n ∧ p.coeff 0 ≠ 0 := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hf (mul_T_cancel (n := (n : ℤ)) (by simpa using hp.symm))
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 0
  obtain ⟨k, hq'⟩ : ∃ k : ℕ, p = q * X ^ k := by
    refine ⟨p.rootMultiplicity 0, ?_⟩
    nth_rewrite 1 [hq]
    rw [Polynomial.C_0, sub_zero]; ring
  refine ⟨(n : ℤ) - (k : ℤ), q, ?_, ?_⟩
  · apply mul_T_cancel (n := (k : ℤ))
    rw [mul_assoc, ← T_add, sub_add_cancel, ← hp, hq', toLaurent_shift']
  · simpa [Polynomial.X_dvd_iff] using hnd

/-- A reduced representative has the least degree among all representatives. -/
private lemma deg_reduced_le {f : ℚ[T;T⁻¹]} {n₀ n : ℤ} {p₀ p : ℚ[X]}
    (h₀ : Polynomial.toLaurent p₀ = f * T n₀) (hc : p₀.coeff 0 ≠ 0)
    (h : Polynomial.toLaurent p = f * T n) : p₀.degree ≤ p.degree := by
  have key : Polynomial.toLaurent p * T n₀ = Polynomial.toLaurent p₀ * T n := by
    rw [h, h₀, mul_assoc, mul_assoc, ← T_add, ← T_add, add_comm]
  rcases le_or_gt n₀ n with hle | hlt
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = n₀ + m := ⟨(n - n₀).toNat, by omega⟩
    have hpe : p = p₀ * X ^ m := Polynomial.toLaurent_injective <| by
      apply mul_T_cancel (n := n₀)
      rw [key, toLaurent_shift]
    rw [hpe]
    exact Polynomial.degree_le_mul_left _ (pow_ne_zero _ Polynomial.X_ne_zero)
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n₀ = n + (m + 1) := ⟨(n₀ - n - 1).toNat, by omega⟩
    have hpe : p₀ = p * X ^ (m + 1) := Polynomial.toLaurent_injective <| by
      apply mul_T_cancel (n := n)
      rw [← key, toLaurent_shift]
      push_cast
      ring_nf
    exact hc (Polynomial.X_dvd_iff.mp ⟨p * X ^ m, by rw [hpe]; ring⟩)

private lemma deg_lt_of_reduced {b : ℚ[T;T⁻¹]} {k : ℤ} {b₀ : ℚ[X]}
    (hb₀ : Polynomial.toLaurent b₀ = b * T k) (hbc : b₀.coeff 0 ≠ 0) :
    b₀.natDegree < deg b := by
  have hb₀0 : b₀ ≠ 0 := fun h => hbc (by simp [h])
  obtain ⟨n, p, hp, hplt⟩ := deg_spec b
  have h1 : b₀.degree ≤ p.degree := deg_reduced_le hb₀ hbc hp
  have h2 : (b₀.natDegree : WithBot ℕ) < (deg b : WithBot ℕ) := by
    rw [← Polynomial.degree_eq_natDegree hb₀0]
    exact lt_of_le_of_lt h1 hplt
  exact_mod_cast h2

/-- Euclidean division: reduce `b` to a polynomial `b₀` with `b₀.coeff 0 ≠ 0`, divide a
polynomial representative of `a` by `b₀` in `ℚ[X]`, then shift back by a power of `T`. -/
private lemma euclid_div (a b : ℚ[T;T⁻¹]) :
    ∃ Q R : ℚ[T;T⁻¹], b * Q + R = a ∧ (b = 0 → Q = 0) ∧ (b ≠ 0 → deg R < deg b) := by
  by_cases hb : b = 0
  · exact ⟨0, a, by simp [hb], fun _ => rfl, fun h => absurd hb h⟩
  obtain ⟨k, b₀, hb₀, hbc⟩ := exists_reduced b hb
  obtain ⟨j, a₀, ha₀⟩ := a.exists_T_pow
  have hb₀0 : b₀ ≠ 0 := fun h => hbc (by simp [h])
  have hu : (T (-(j : ℤ)) : ℚ[T;T⁻¹]) * T (j : ℤ) = 1 := by rw [← T_add, neg_add_cancel, T_zero]
  have hdiv : b₀ * (a₀ / b₀) + a₀ % b₀ = a₀ := EuclideanDomain.div_add_mod a₀ b₀
  have hrlt : (a₀ % b₀).degree < b₀.degree := EuclideanDomain.mod_lt a₀ hb₀0
  have hL : b * T k * Polynomial.toLaurent (a₀ / b₀) + Polynomial.toLaurent (a₀ % b₀)
      = a * T (j : ℤ) := by
    rw [← hb₀, ← ha₀, ← map_mul, ← map_add, hdiv]
  refine ⟨T k * T (-(j : ℤ)) * Polynomial.toLaurent (a₀ / b₀),
          Polynomial.toLaurent (a₀ % b₀) * T (-(j : ℤ)), ?_, fun h => absurd h hb, fun _ => ?_⟩
  · apply mul_T_cancel (n := (j : ℤ))
    linear_combination hL + (b * T k * Polynomial.toLaurent (a₀ / b₀)
      + Polynomial.toLaurent (a₀ % b₀)) * hu
  · have hrep : Polynomial.toLaurent (a₀ % b₀)
        = Polynomial.toLaurent (a₀ % b₀) * T (-(j : ℤ)) * T (j : ℤ) := by
      linear_combination (-Polynomial.toLaurent (a₀ % b₀)) * hu
    have h1 : deg (Polynomial.toLaurent (a₀ % b₀) * T (-(j : ℤ))) ≤ b₀.natDegree := by
      refine deg_le hrep ?_
      rwa [← Polynomial.degree_eq_natDegree hb₀0]
    exact lt_of_le_of_lt h1 (deg_lt_of_reduced hb₀ hbc)

/-- Multiplying by a nonzero element never decreases the Euclidean size. -/
private lemma deg_le_mul (a b : ℚ[T;T⁻¹]) (hb : b ≠ 0) : deg a ≤ deg (a * b) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul]
  obtain ⟨j, a₀, ha₀, hac⟩ := exists_reduced a ha
  obtain ⟨k, b₀, hb₀, hbc⟩ := exists_reduced b hb
  obtain ⟨n, p, hp, hplt⟩ := deg_spec (a * b)
  have hb₀0 : b₀ ≠ 0 := fun h => hbc (by simp [h])
  have h1 : Polynomial.toLaurent (a₀ * b₀) = a * b * T (j + k) := by
    rw [map_mul, ha₀, hb₀, T_add]; ring
  have hc : (a₀ * b₀).coeff 0 ≠ 0 := by
    rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hac hbc
  have h2 : (a₀ * b₀).degree ≤ p.degree := deg_reduced_le h1 hc hp
  have h3 : a₀.degree ≤ (a₀ * b₀).degree := Polynomial.degree_le_mul_left _ hb₀0
  exact deg_le ha₀ (lt_of_le_of_lt (h3.trans h2) hplt)

end R_175

namespace DartLean

@[dart_ring_property]
theorem P_113_R_175 : P_113 R_175 := by
  dsimp [P_113, R_175]
  choose Q R hQR hQ0 hlt using R_175.euclid_div
  refine ⟨⟨⟨mul_comm⟩⟩, ?_, R_175.deg, ?_⟩
  · exact { nontrivial := inferInstance
            quotient := Q
            remainder := R
            quotient_zero := fun a => hQ0 a 0 rfl
            quotient_mul_add_remainder_eq := fun a b => hQR a b
            r := fun x y => R_175.deg x < R_175.deg y
            r_wellFounded := InvImage.wf R_175.deg Nat.lt_wfRel.wf
            remainder_lt := fun a {b} hb => hlt a b hb
            mul_left_not_lt := fun a {b} hb => not_lt.mpr (R_175.deg_le_mul a b hb) }
  · exact fun _ _ h => h

end DartLean
