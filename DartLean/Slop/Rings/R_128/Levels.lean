module

public import DartLean.Slop.Rings.R_128.Ambient

@[expose] public section

namespace DartLean

open Polynomial

namespace R_128

/-! # The level decomposition `C = ⋃_r ℤ[2^{n_r+1}(z_r − 1), (z_r − 1)²]`

Reid's geometric description of Akizuki's ring (*Akizuki's counterexample*,
arXiv:alg-geom/9503017, "Geometric interpretation of `C`") is

> the ring `C ⊂ B` is the union over `r` of subrings `A[t^{n_r+1} z_r, (z_r − a_r)²] ⊂ A[z_r]`.
> In other words, the monomials that are missing are `t^i z_r` for `i = 1, …, n_r`.

Writing `Y_r = z_r − a_r = z_r − 1`, the `r`-th level ring is `C_r = ℤ[2^{n_r+1} Y_r, Y_r²]`
(adding the integer constant `2^{n_r+1}` to the first generator does not change the ring), and
since `Y_r` is transcendental this is *exactly*

  `C_r = { ∑_m α_m Y_r^m : α_m ∈ ℤ, 2^{n_r+1} ∣ α_m for every odd m }`   (`oddDiv`).

The levels are nested (`level_le_succ`, which is where DaRT's growth condition
`n_{r+1} ≥ 2n_r + 2` is used — only `n_{r+1} ≥ 2n_r` is needed), and `C` is their union.

The payoff is **Reid's Exercise 2**: `t^{n_r}(z_r − a_r) ∉ C`; here at `r = 0`, giving
`z₀ − 1 ∉ C` (`sub_one_not_mem`).  In level `r` the element `z₀ − 1` reads
`2^{n_r} Y_r + (∑_{j≤r} 2^{n_j} − 1)`, whose odd coefficient `2^{n_r}` misses the required
divisibility by `2^{n_r+1}` by exactly one factor of `2`. -/

variable (prm : R_128.Param)

/-- `Y_r = z_r − 1` (Reid's `z_r − a_r`, with `a_r = 1`). -/
noncomputable def Y (prm : R_128.Param) (r : ℕ) : ℤ_[2] := z prm r - 1

theorem intCast_two_padic : (((2 : ℤ) : ℤ_[2])) = 2 := by norm_num

theorem two_pow_mem (S : Subring ℤ_[2]) (k : ℕ) : (2 : ℤ_[2]) ^ k ∈ S := by
  have h2 : (2 : ℤ_[2]) ∈ S := by
    have h : (1 : ℤ_[2]) + 1 ∈ S := S.add_mem S.one_mem S.one_mem
    rwa [one_add_one_eq_two] at h
  exact Subring.pow_mem _ h2 k

/-- `Y_r = 2^{n_{r+1} − n_r} (Y_{r+1} + 1)`. -/
theorem Y_eq_succ (r : ℕ) :
    Y prm r = 2 ^ (n prm (r + 1) - n prm r) * (Y prm (r + 1) + 1) := by
  have h := z_sub_one prm r
  simp only [Y]
  rw [h]
  ring

/-- The `r`-th level ring `C_r = ℤ[2^{n_r+1} Y_r, Y_r²]`. -/
noncomputable def level (prm : R_128.Param) (r : ℕ) : Subring ℤ_[2] :=
  Subring.closure {(2 : ℤ_[2]) ^ (n prm r + 1) * Y prm r, (Y prm r) ^ 2}

theorem mul_Y_mem_level (r : ℕ) : (2 : ℤ_[2]) ^ (n prm r + 1) * Y prm r ∈ level prm r :=
  Subring.subset_closure (by simp)

theorem Y_sq_mem_level (r : ℕ) : (Y prm r) ^ 2 ∈ level prm r :=
  Subring.subset_closure (by simp)

/-- **The levels are nested.**  This is the only place DaRT's growth condition is used, and only
through `n_{r+1} ≥ 2 n_r`: it is what makes `2^{2(n_{r+1} − n_r) + 1} Y_{r+1}`, the cross term of
`Y_r² = 2^{2m}(Y_{r+1} + 1)²`, a multiple of the level-`(r+1)` generator `2^{n_{r+1}+1} Y_{r+1}`. -/
theorem level_le_succ (r : ℕ) : level prm r ≤ level prm (r + 1) := by
  have hlt : n prm r < n prm (r + 1) := n_lt_succ prm r
  have hgrow : 2 * n prm r + 2 ≤ n prm (r + 1) := prm.n_succ r
  set m : ℕ := n prm (r + 1) - n prm r with hm
  have hY := Y_eq_succ prm r
  refine Subring.closure_le.mpr ?_
  rintro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · -- `2^{n_r+1} Y_r = 2^{n_{r+1}+1} Y_{r+1} + 2^{n_{r+1}+1}`
    have hexp : n prm r + 1 + m = n prm (r + 1) + 1 := by omega
    have : (2 : ℤ_[2]) ^ (n prm r + 1) * Y prm r
        = 2 ^ (n prm (r + 1) + 1) * Y prm (r + 1) + 2 ^ (n prm (r + 1) + 1) := by
      rw [hY, ← mul_assoc, ← pow_add, hexp]
      ring
    rw [this]
    exact Subring.add_mem _ (mul_Y_mem_level prm (r + 1)) (two_pow_mem _ _)
  · -- `Y_r² = 2^{2m} Y_{r+1}² + 2^{2m − n_{r+1}} · (2^{n_{r+1}+1} Y_{r+1}) + 2^{2m}`
    have hge : n prm (r + 1) ≤ 2 * m := by omega
    set e : ℕ := 2 * m - n prm (r + 1) with he
    have hexp : e + (n prm (r + 1) + 1) = 2 * m + 1 := by omega
    have hid : (Y prm r) ^ 2
        = 2 ^ (2 * m) * (Y prm (r + 1)) ^ 2
          + 2 ^ e * (2 ^ (n prm (r + 1) + 1) * Y prm (r + 1))
          + 2 ^ (2 * m) := by
      rw [hY]
      have h1 : (2 : ℤ_[2]) ^ e * 2 ^ (n prm (r + 1) + 1) = 2 ^ (2 * m + 1) := by
        rw [← pow_add, hexp]
      calc ((2 : ℤ_[2]) ^ m * (Y prm (r + 1) + 1)) ^ 2
          = 2 ^ (2 * m) * (Y prm (r + 1)) ^ 2 + 2 ^ (2 * m + 1) * Y prm (r + 1)
            + 2 ^ (2 * m) := by
            rw [two_mul, pow_add, pow_succ]
            ring
        _ = 2 ^ (2 * m) * (Y prm (r + 1)) ^ 2
            + 2 ^ e * (2 ^ (n prm (r + 1) + 1) * Y prm (r + 1)) + 2 ^ (2 * m) := by
            rw [← mul_assoc, h1]
    rw [hid]
    refine Subring.add_mem _ (Subring.add_mem _ ?_ ?_) (two_pow_mem _ _)
    · exact Subring.mul_mem _ (two_pow_mem _ _) (Y_sq_mem_level prm (r + 1))
    · exact Subring.mul_mem _ (two_pow_mem _ _) (mul_Y_mem_level prm (r + 1))

theorem level_mono : Monotone (level prm) :=
  monotone_nat_of_le_succ (level_le_succ prm)

/-- **`C` is contained in the union of its levels.** -/
theorem le_iSup_level : subringC prm ≤ ⨆ r, level prm r := by
  rw [subringC, Subring.closure_le]
  rintro y (hy | ⟨i, rfl⟩)
  · simp only [Set.mem_singleton_iff] at hy
    subst hy
    refine le_iSup (level prm) 0 ?_
    have hn0 : n prm 0 = 0 := prm.n_zero
    have h0 : (2 : ℤ_[2]) * (z prm 0 - 1) = 2 ^ (n prm 0 + 1) * Y prm 0 := by
      rw [hn0]
      simp [Y]
    rw [h0]
    exact mul_Y_mem_level prm 0
  · exact le_iSup (level prm) i (Y_sq_mem_level prm i)

theorem exists_mem_level {x : ℤ_[2]} (hx : x ∈ subringC prm) : ∃ r, x ∈ level prm r := by
  have hdir : Directed (· ≤ ·) (level prm) := (level_mono prm).directed_le
  exact (Subring.mem_iSup_of_directed hdir).mp (le_iSup_level prm hx)

/-! ## The coefficient invariant -/

/-- Integer polynomials all of whose **odd** coefficients are divisible by `2^k`.  This is a
subring: in a product, every index of an odd coefficient splits as `i + j` with `i` or `j` odd. -/
def oddDiv (k : ℕ) : Subring ℤ[X] where
  carrier := {p : ℤ[X] | ∀ m, Odd m → (2 ^ k : ℤ) ∣ p.coeff m}
  zero_mem' := by intro m _; simp
  one_mem' := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp [Nat.odd_iff] at hm
    simp [Polynomial.coeff_one, hm0]
  add_mem' := by
    intro p q hp hq m hm
    rw [Polynomial.coeff_add]
    exact dvd_add (hp m hm) (hq m hm)
  neg_mem' := by
    intro p hp m hm
    rw [Polynomial.coeff_neg]
    exact (hp m hm).neg_right
  mul_mem' := by
    intro p q hp hq m hm
    rw [Polynomial.coeff_mul]
    refine Finset.dvd_sum ?_
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.even_or_odd i with hi | hi
    · have hj : Odd j := by
        rw [Nat.odd_iff] at hm ⊢
        rw [Nat.even_iff] at hi
        omega
      exact Dvd.dvd.mul_left (hq j hj) _
    · exact Dvd.dvd.mul_right (hp i hi) _

theorem mem_oddDiv {k : ℕ} {p : ℤ[X]} :
    p ∈ oddDiv k ↔ ∀ m, Odd m → (2 ^ k : ℤ) ∣ p.coeff m := Iff.rfl

/-- `Y_r` is transcendental over `ℚ` (in `ℚ_[2]`), because `z₀` is and `z₀` is an affine
function of `z_r` with rational coefficients. -/
theorem transcendental_Y (r : ℕ) : Transcendental ℚ ((Y prm r : ℤ_[2]) : ℚ_[2]) := by
  intro halg
  refine prm.transcendental ?_
  -- `z₀ = partialSum r + 2^{n_r} · (Y_r + 1)`
  have hz : ((z prm 0 : ℤ_[2]) : ℚ_[2])
      = (partialSum prm r : ℚ_[2]) + 2 ^ n prm r * (((Y prm r : ℤ_[2]) : ℚ_[2]) + 1) := by
    have h := congrArg (fun x : ℤ_[2] => ((x : ℚ_[2]))) (z_eq_partialSum prm r)
    simp only [Y] at *
    push_cast [coe_two_padic] at h ⊢
    rw [h]
    ring
  have hmem : ((Y prm r : ℤ_[2]) : ℚ_[2]) ∈ Subalgebra.algebraicClosure ℚ ℚ_[2] := halg
  have h2 : ((2 : ℚ_[2])) ∈ Subalgebra.algebraicClosure ℚ ℚ_[2] := by simp
  have hps : ((partialSum prm r : ℚ_[2])) ∈ Subalgebra.algebraicClosure ℚ ℚ_[2] := by simp
  have : ((z prm 0 : ℤ_[2]) : ℚ_[2]) ∈ Subalgebra.algebraicClosure ℚ ℚ_[2] := by
    rw [hz]
    exact Subalgebra.add_mem _ hps
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h2 _)
        (Subalgebra.add_mem _ hmem (one_mem _)))
  exact this

/-- `aeval Y_r : ℤ[X] → ℤ_[2]` is injective. -/
theorem aeval_Y_injective (r : ℕ) :
    Function.Injective (aeval (Y prm r) : ℤ[X] →ₐ[ℤ] ℤ_[2]) := by
  intro p q hpq
  have hQ : Function.Injective (aeval (((Y prm r : ℤ_[2]) : ℚ_[2])) : ℚ[X] →ₐ[ℚ] ℚ_[2]) :=
    transcendental_iff_injective.mp (transcendental_Y prm r)
  have hmap : ∀ s : ℤ[X],
      ((aeval (Y prm r) s : ℤ_[2]) : ℚ_[2])
        = aeval (((Y prm r : ℤ_[2]) : ℚ_[2])) (s.map (Int.castRingHom ℚ)) := by
    intro s
    induction s using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial k a => simp [Polynomial.aeval_monomial]
  have h : ((aeval (Y prm r) p : ℤ_[2]) : ℚ_[2]) = ((aeval (Y prm r) q : ℤ_[2]) : ℚ_[2]) := by
    rw [hpq]
  rw [hmap p, hmap q] at h
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hQ h)

/-- The level ring sits inside the polynomials with `2^{n_r+1} ∣` every odd coefficient. -/
theorem level_le_map (r : ℕ) :
    level prm r ≤ Subring.map (aeval (Y prm r) : ℤ[X] →ₐ[ℤ] ℤ_[2]).toRingHom
      (oddDiv (n prm r + 1)) := by
  refine Subring.closure_le.mpr ?_
  rintro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · refine ⟨Polynomial.monomial 1 ((2 : ℤ) ^ (n prm r + 1)), ?_, ?_⟩
    · intro m _
      rcases eq_or_ne m 1 with rfl | hm
      · simp
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (Ne.symm hm)]
        exact dvd_zero _
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial, pow_one,
        map_pow, map_ofNat]
  · refine ⟨X ^ 2, ?_, ?_⟩
    · intro m hm
      have hm2 : m ≠ 2 := by rintro rfl; simp [Nat.odd_iff] at hm
      simp [Polynomial.coeff_X_pow, hm2]
    · simp

/-! ## Reid's Exercise 2 at `r = 0`: `z₀ − 1 ∉ C` -/

/-- `Y₀ = z₀ − 1` reads `2^{n_r} Y_r + (∑_{j ≤ r} 2^{n_j} − 1)` at level `r`. -/
theorem Y_zero_eq_level (r : ℕ) :
    Y prm 0 = 2 ^ n prm r * Y prm r + ((partialSum prm (r + 1) : ℤ) - 1 : ℤ) := by
  have h := z_eq_partialSum prm r
  have hps : partialSum prm (r + 1) = partialSum prm r + 2 ^ n prm r := by
    simp only [partialSum, Finset.sum_range_succ]
  simp only [Y]
  rw [h]
  push_cast [hps, intCast_two_padic]
  ring

/-- **`z₀ − 1 ∉ C_r` for every level `r`** — Reid's Exercise 2: the odd coefficient of `z₀ − 1`
in the variable `Y_r` is `2^{n_r}`, one factor of `2` short of the required `2^{n_r+1}`. -/
theorem Y_zero_not_mem_level (r : ℕ) : Y prm 0 ∉ level prm r := by
  intro hmem
  obtain ⟨p, hp, hpe⟩ := level_le_map prm r hmem
  set p₀ : ℤ[X] := Polynomial.monomial 1 ((2 : ℤ) ^ n prm r)
      + Polynomial.C ((partialSum prm (r + 1) : ℤ) - 1) with hp₀
  have he : (aeval (Y prm r) : ℤ[X] →ₐ[ℤ] ℤ_[2]) p₀ = Y prm 0 := by
    rw [hp₀]
    simp only [map_add, Polynomial.aeval_monomial, aeval_C, pow_one, map_pow, map_ofNat]
    rw [Y_zero_eq_level prm r]
    push_cast
    ring
  have hpp : p = p₀ := aeval_Y_injective prm r (hpe.trans he.symm)
  have hdvd : ((2 : ℤ) ^ (n prm r + 1)) ∣ p₀.coeff 1 := by
    rw [← hpp]; exact hp 1 odd_one
  have hc : p₀.coeff 1 = (2 : ℤ) ^ n prm r := by
    rw [hp₀, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_C]
    norm_num
  rw [hc] at hdvd
  have hpos : (0 : ℤ) < 2 ^ n prm r := by positivity
  have hle : (2 : ℤ) ^ (n prm r + 1) ≤ 2 ^ n prm r := Int.le_of_dvd hpos hdvd
  rw [pow_succ] at hle
  nlinarith [hle, hpos]

/-- **`z₀ − 1 ∉ R_128`** (Reid, Exercise 2 at `r = 0`). -/
theorem sub_one_not_mem : Y prm 0 ∉ subringC prm := by
  intro hmem
  obtain ⟨r, hr⟩ := exists_mem_level prm hmem
  exact Y_zero_not_mem_level prm r hr

end R_128

end DartLean
