module

public import DartLean.RingProperties.P_20.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.RingTheorems.T_23
public import DartLean.Slop.RingTheorems.T_45
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Annihilators.PIRNilDomain

@[expose] public section

universe u

namespace DartLean

/-! # `T_100065` — a semiprimary Abelian ring is McCoy

**Citation** (`T_100065/CITE.yaml`): P. Danchev, M. Zahiri and S. Zahiri, *Skew generalized power
series rings with the McCoy property*, arXiv:2504.19241 (2025), Theorem 2.9 (take `S = ℕ` with
trivial `ω`; semiprimary rings are semiregular). The local case is Theorem 2.11 of M. Zahiri,
R. Mohammadi, A. Alhevaz and E. Hashemi, *Skew generalized power series rings and the McCoy
property*, Taiwanese J. Math. 23 (2019) 63–85.

Informally: an Abelian semiprimary ring is a finite product of local rings with nilpotent radical,
and those are McCoy.  The proof below avoids the product decomposition and works with central
idempotents directly.  Write `J = J(R)` (nilpotent) and fix `f g = 0` with `f, g ≠ 0`.

* **Splitting** (`exists_split`): for every `b` there is a central idempotent `e` and a `y` with
  `e b y ≡ e` and `(1 - e) b ≡ 0` modulo `J`.  (`R ⧸ J` is semisimple, hence von Neumann
  regular by `T_23`/`T_45`: `b̄ = b̄ x̄ b̄`; lift the idempotent `b̄ x̄`; it is central because `R`
  is Abelian.)
* **Killing** (`mul_coeff_eq_zero_of_unit`): if `ε` is a central idempotent with `ε b_d` a unit of
  `εR` modulo `J`, and `ε b_j ∈ J` for all `j > d`, then `ε f = 0`.  Otherwise take `k` maximal
  with `ε f ∈ J^k[x]`, then the largest `i₀` with `ε a_{i₀} ∉ J^{k+1}`; the coefficient of
  `x^{i₀+d}` in `ε f g = 0` forces `ε a_{i₀} b_d ∈ J^{k+1}`, hence `ε a_{i₀} ∈ J^{k+1}`.
* **Peeling** (`exists_central_of_peel`): split the coefficients of `g` from the top down.  Each
  piece kills `f`, so what is left is a central idempotent `u` with `u f ≠ 0` and `u g ∈ J[x]`.
* **Annihilator**: take `m` maximal with `u J^m ≠ 0` and `0 ≠ c ∈ u J^m`; then `c J = 0`, so
  `c g = c u g = 0`.

The Abelian hypothesis is necessary: `UT₂(k)` is semiprimary but not McCoy
(`not_P_156_left_UT`).
-/

namespace SemiprimaryMcCoy

open Polynomial

variable {R : Type u} [Ring R]

/-- **Splitting.**  In a semiprimary Abelian ring, every `b` has a central idempotent `e` with `e b`
right-invertible in `eR` modulo `J`, and `(1 - e) b ∈ J`. -/
theorem exists_split [IsSemiprimaryRing R] (hab : P_40 R) (b : R) :
    ∃ e y : R, IsIdempotentElem e ∧ (∀ z, e * z = z * e) ∧
      e * b * y - e ∈ Ring.jacobson R ∧ (1 - e) * b ∈ Ring.jacobson R := by
  set J := Ring.jacobson R
  let π := Ideal.Quotient.mk J
  have : IsSemisimpleRing (R ⧸ J) := IsSemiprimaryRing.isSemisimpleRing
  -- `R ⧸ J` is semisimple, hence von Neumann regular (`T_23`, `T_45`)
  obtain ⟨x', hx'⟩ := (T_45 (T_23 this) : IsVonNeumannRegular (R ⧸ J)) (π b)
  replace hx' := hx'.symm
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
  have hidem : IsIdempotentElem (π (b * x)) := by
    change π (b * x) * π (b * x) = π (b * x)
    rw [map_mul, ← mul_assoc, hx']
  obtain ⟨e, he, hee⟩ :=
    (idempotentsLiftModJacobson_iff.mp IsSemiprimaryRing.isSemiperfectRing.2) _ hidem
  refine ⟨e, x, he, fun z => hab e he z, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (e * b * x - e) = 0
    rw [map_sub, map_mul, map_mul, hee, map_mul, hx', sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π ((1 - e) * b) = 0
    rw [map_mul, map_sub, map_one, hee, map_mul, sub_mul, one_mul, hx', sub_self]

/-- `ε a ε b = ε a b` for a central idempotent `ε`. -/
theorem central_mul_mul {ε : R} (hε : IsIdempotentElem ε) (hc : ∀ z, ε * z = z * ε) (a b : R) :
    (ε * a) * (ε * b) = ε * (a * b) := by
  calc (ε * a) * (ε * b) = ε * (a * ε) * b := by simp only [mul_assoc]
    _ = ε * (ε * a) * b := by rw [hc a]
    _ = ε * (a * b) := by rw [← mul_assoc, hε.eq, mul_assoc]

/-- **Killing.**  If `ε` is a central idempotent, `ε b_d` is right-invertible in `εR` modulo `J`,
and `ε b_j ∈ J` for `j > d`, then `ε` kills every coefficient of `f` whenever `f g = 0`. -/
theorem mul_coeff_eq_zero_of_unit {N : ℕ} (hN : Ring.jacobson R ^ N = ⊥) {ε y : R}
    (hε : IsIdempotentElem ε) (hc : ∀ z, ε * z = z * ε) {f g : R[X]} (hfg : f * g = 0) (d : ℕ)
    (hd : ε * g.coeff d * y - ε ∈ Ring.jacobson R)
    (hgt : ∀ j, d < j → ε * g.coeff j ∈ Ring.jacobson R) (i : ℕ) : ε * f.coeff i = 0 := by
  classical
  set J := Ring.jacobson R
  by_contra hne
  let P : ℕ → Prop := fun k => ∀ i, ε * f.coeff i ∈ J ^ k
  have hPN : ¬ P N := fun h => hne (by simpa [hN] using h i)
  have hex : ∃ m, ¬ P m := ⟨N, hPN⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    exact this fun i => DartLean.PIRNilDomain.mem_pow_zero J _
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hPk : P k := by
    by_contra h
    exact absurd (Nat.find_min' hex h) (by omega)
  have hPk1 : ¬ P (k + 1) := by have := Nat.find_spec hex; rwa [hk] at this
  -- the largest index whose `ε`-coefficient escapes `J ^ (k+1)`
  let S := (Finset.range (f.natDegree + 1)).filter fun i => ε * f.coeff i ∉ J ^ (k + 1)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.mp hPk1
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi⟩⟩
    by_contra hlt
    exact hi (by rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact zero_mem _)
  set i₀ := S.max' hS
  have hi₀ : ε * f.coeff i₀ ∉ J ^ (k + 1) := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have habove : ∀ i, i₀ < i → ε * f.coeff i ∈ J ^ (k + 1) := by
    intro i hi
    by_contra hin
    have hdeg : i ≤ f.natDegree := by
      by_contra hlt
      exact hin (by rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact zero_mem _)
    exact absurd (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hin⟩))
      (by omega)
  -- the coefficient of `x ^ (i₀ + d)` in `ε f g = 0`
  have hsum : ∑ x ∈ Finset.antidiagonal (i₀ + d), ε * (f.coeff x.1 * g.coeff x.2) = 0 := by
    have := congrArg (fun p : R[X] => ε * p.coeff (i₀ + d)) hfg
    simpa [coeff_mul, Finset.mul_sum] using this
  have hmemx : (i₀, d) ∈ Finset.antidiagonal (i₀ + d) := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmemx] at hsum
  have hrest : ∑ x ∈ (Finset.antidiagonal (i₀ + d)).erase (i₀, d),
      ε * (f.coeff x.1 * g.coeff x.2) ∈ J ^ (k + 1) := by
    refine Ideal.sum_mem _ fun x hx => ?_
    obtain ⟨hxne, hx⟩ := Finset.mem_erase.mp hx
    have hxs := Finset.mem_antidiagonal.mp hx
    rcases lt_trichotomy x.1 i₀ with hlt | heq | hgt'
    · rw [← central_mul_mul hε hc]
      exact DartLean.mul_mem_pow_succ (hPk _) (hgt _ (by omega))
    · exact absurd (Prod.ext heq (by simp only; omega)) hxne
    · rw [← mul_assoc]
      exact Ideal.mul_mem_right _ _ (habove _ hgt')
  have hterm : ε * (f.coeff i₀ * g.coeff d) ∈ J ^ (k + 1) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem hrest
  apply hi₀
  -- `ε a = (ε a)(ε b y) - (ε a)(ε b y - ε)`
  have h2 : (ε * f.coeff i₀) * ε = ε * f.coeff i₀ := by
    rw [mul_assoc, ← hc (f.coeff i₀), ← mul_assoc, hε.eq]
  have h1 : (ε * f.coeff i₀) * (ε * g.coeff d * y - ε) =
      ε * (f.coeff i₀ * g.coeff d) * y - ε * f.coeff i₀ := by
    rw [mul_sub, ← mul_assoc, central_mul_mul hε hc, h2]
  have hsplit : ε * f.coeff i₀ =
      ε * (f.coeff i₀ * g.coeff d) * y - (ε * f.coeff i₀) * (ε * g.coeff d * y - ε) := by
    rw [h1, sub_sub_cancel]
  rw [hsplit]
  exact sub_mem (Ideal.mul_mem_right _ _ hterm) (DartLean.mul_mem_pow_succ (hPk _) hd)

/-- **Peeling.**  Starting from a central idempotent `ρ` with `ρ b_j ∈ J` for `j ≥ m` and
`ρ f ≠ 0`, split off the coefficients `b_{m-1}, …, b_0` one at a time. -/
theorem exists_central_of_peel [IsSemiprimaryRing R] (hab : P_40 R) {N : ℕ}
    (hN : Ring.jacobson R ^ N = ⊥) {f g : R[X]} (hfg : f * g = 0) :
    ∀ m : ℕ, ∀ ρ : R, IsIdempotentElem ρ → (∀ z, ρ * z = z * ρ) →
      (∀ j, m ≤ j → ρ * g.coeff j ∈ Ring.jacobson R) → (∃ i, ρ * f.coeff i ≠ 0) →
      ∃ u : R, IsIdempotentElem u ∧ (∀ z, u * z = z * u) ∧ (∃ i, u * f.coeff i ≠ 0) ∧
        ∀ j, u * g.coeff j ∈ Ring.jacobson R := by
  intro m
  induction m with
  | zero => exact fun ρ hρ hρc hg hf => ⟨ρ, hρ, hρc, hf, fun j => hg j (Nat.zero_le j)⟩
  | succ m ih =>
    intro ρ hρ hρc hg hf
    obtain ⟨e, y, he, hec, hey, he1⟩ := exists_split hab (g.coeff m)
    -- the piece `ε = ρ e` kills `f`
    have hρe : Commute ρ e := (hec ρ).symm
    have h1ec : ∀ z, (1 - e) * z = z * (1 - e) := fun z => by
      rw [sub_mul, mul_sub, one_mul, mul_one, hec]
    have hε : IsIdempotentElem (ρ * e) := hρ.mul_of_commute hρe he
    have hεc : ∀ z, ρ * e * z = z * (ρ * e) := fun z => by
      rw [mul_assoc, hec, ← mul_assoc, hρc, mul_assoc]
    have hkill := mul_coeff_eq_zero_of_unit hN hε hεc hfg m (y := y)
      (by
        have : ρ * e * g.coeff m * y - ρ * e = ρ * (e * g.coeff m * y - e) := by
          simp only [mul_sub, mul_assoc]
        rw [this]; exact Ideal.mul_mem_left _ _ hey)
      (fun j hj => by
        rw [mul_assoc, hec, ← mul_assoc]
        exact Ideal.mul_mem_right _ _ (hg j hj))
    -- the rest `ρ' = ρ (1 - e)`
    refine ih (ρ * (1 - e)) (hρ.mul_of_commute ((Commute.one_right ρ).sub_right hρe) he.one_sub)
      ?_ ?_ ?_
    · intro z
      rw [mul_assoc, h1ec, ← mul_assoc, hρc, mul_assoc]
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ he1
      · rw [mul_assoc, h1ec, ← mul_assoc]
        exact Ideal.mul_mem_right _ _ (hg j hlt)
    · obtain ⟨i, hi⟩ := hf
      refine ⟨i, ?_⟩
      rw [mul_sub, mul_one, sub_mul, hkill i, sub_zero]
      exact hi

/-- **Left-handed core of `T_100065`**: a semiprimary Abelian ring is (left) McCoy. -/
theorem P_156_left [IsSemiprimaryRing R] (hab : P_40 R) : P_156.left R := by
  intro f g hf hg hfg
  classical
  obtain ⟨N, hN⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson R))
  rw [Submodule.zero_eq_bot] at hN
  obtain ⟨u, hu, huc, ⟨i, hi⟩, hug⟩ := exists_central_of_peel hab hN hfg (g.natDegree + 1) 1
    IsIdempotentElem.one (fun z => by rw [one_mul, mul_one])
    (fun j hj => by rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]; exact zero_mem _)
    (by
      by_contra h
      push Not at h
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i => by simpa using h i))
  -- the largest power of `J` not killed by `u`
  let Q : ℕ → Prop := fun m => ∀ z ∈ Ring.jacobson R ^ m, u * z = 0
  have hQN : Q N := fun z hz => by rw [hN, Submodule.mem_bot] at hz; rw [hz, mul_zero]
  have hex : ∃ m, Q m := ⟨N, hQN⟩
  have hu0 : u ≠ 0 := fun h => hi (by rw [h, zero_mul])
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    exact hu0 (by simpa using this 1 (DartLean.PIRNilDomain.mem_pow_zero _ 1))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hQk : ¬ Q k := fun h => absurd (Nat.find_min' hex h) (by omega)
  have hQk1 : Q (k + 1) := by have := Nat.find_spec hex; rwa [hk] at this
  obtain ⟨z, hz, huz⟩ : ∃ z ∈ Ring.jacobson R ^ k, u * z ≠ 0 := by
    by_contra h
    push Not at h
    exact hQk h
  refine ⟨u * z, huz, AddMonoidAlgebra.ext <| Finsupp.ext fun j => ?_⟩
  rw [coeff_C_mul, coeff_zero]
  -- `u z b = u (z (u b))` and `z (u b) ∈ J ^ (k+1)`
  have : u * z * g.coeff j = u * (z * (u * g.coeff j)) := by
    rw [← mul_assoc z, ← huc z, ← mul_assoc, ← mul_assoc, hu.eq, mul_assoc]
  rw [this]
  exact hQk1 _ (DartLean.mul_mem_pow_succ hz (hug j))

end SemiprimaryMcCoy

variable {R : Type u} [Ring R]

/-- **T_100065** (DaRT side codes `0 ⟹ 1`): *semiprimary ∧ Abelian ⟹ McCoy on both sides*. -/
@[dart_ring_theorem]
theorem T_100065 : P_20 R ∧ P_40 R → P_156.left R ∧ P_156.right R := by
  rintro ⟨hsp, hab⟩
  have : IsSemiprimaryRing R := hsp
  refine ⟨SemiprimaryMcCoy.P_156_left hab, ?_⟩
  have : IsSemiprimaryRing Rᵐᵒᵖ := P_20.symmetric hsp
  exact SemiprimaryMcCoy.P_156_left (P_40.symmetric hab)

end DartLean
