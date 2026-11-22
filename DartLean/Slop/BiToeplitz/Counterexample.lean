module

public import DartLean.Slop.BiToeplitz.Germ
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # The bi-Toeplitz model, part 6: the bad element and the refutation of `MP_5 P_46`

Final part of the concrete model behind the counterexample to `MP_5 P_46`: a finite product of
π-regular rings need not be π-regular, answering the question of P. V. Danchev and J. Šter,
*Generalizing π-regular rings*, Taiwanese J. Math. **19**(6) (2015) 1577–1592, Example 3.3(2).
Sources: `mp5_p46_pass2/decisive/NOTES.txt` §1, §3; `mp5_p46_pass2/ref_final/NOTES.txt` items 3, 5.

* `ChiData.hbad` — `y* = !![N, x; 0, N]` is bad at exponent `k` in every block `k ≥ 1`: there
  `N^k = 0`, while `D_k = ∑_{i<k} Nⁱ x N^(k-1-i) = 1 ⊗ μ_1 ≠ 0` (`ChiData.offDiag_N_x_N`; only
  the term `i = ⌊k/2⌋` survives);
* `ChiData.hyp` — the hypotheses `PiRegularDiagonal.Hyp C.T good` of the abstract engine, given
  that `Q` is von Neumann regular;
* `ChiData.not_MP_5_P_46_of_regular` and `not_MP_5_P_46_of_regular` (over `ZMod 2`) — `MP_5 P_46`
  is false, conditional on the von Neumann regularity of `Q`.
-/

open Polynomial Filter

universe u

namespace DartLean

namespace BiToeplitz

open PiRegularDiagonal

variable {K : Type*} [Field K]

theorem div_X_pow_natDegree_of_monic {p : K[X]} (hp : p.Monic) : p / X ^ p.natDegree = 1 := by
  refine div_eq_of_eq_mul_add (pow_ne_zero _ X_ne_zero) (q := 1) (r := p - X ^ p.natDegree)
    (by ring) ?_
  have hd : p.degree = (X ^ p.natDegree : K[X]).degree := by
    rw [degree_X_pow, degree_eq_natDegree hp.ne_zero]
  rw [← hd]
  exact degree_sub_lt_left hd hp.ne_zero (by rw [hp.leadingCoeff, leadingCoeff_X_pow])

theorem N_apply_pow (k i : ℕ) : (N : B K) k ^ i = D k (X ^ i) := by
  rw [← Pi.pow_apply, N_pow, DFam_apply]

namespace ChiData

variable (C : ChiData K)

theorem ξ_div_X_pow (k : ℕ) : C.ξ k / X ^ (k / 2) = 1 := by
  have := div_X_pow_natDegree_of_monic (C.monic_ξ k); rwa [C.natDegree_ξ] at this

theorem ψ_div_X_pow (k : ℕ) : C.ψ k / X ^ (k - 1 - k / 2) = 1 := by
  have := div_X_pow_natDegree_of_monic (C.monic_ψ k); rwa [C.natDegree_ψ] at this

/-- **The off-diagonal entry of `!![N, x; 0, N] ^ k` in block `k`** is `1 ⊗ μ_1`. -/
theorem offDiag_N_x_N {k : ℕ} (hk : 0 < k) :
    Tri.offDiag ((N : B K) k) (C.xFam k) ((N : B K) k) k = rankOne (C.toV k 1) (C.μ k 1) := by
  have hterm : ∀ i ∈ Finset.range k,
      (N : B K) k ^ i * C.xFam k * (N : B K) k ^ (k - 1 - i) =
        if i = k / 2 then rankOne (C.toV k 1) (C.μ k 1) else 0 := by
    intro i _
    rw [N_apply_pow, N_apply_pow, xFam_apply, mul_rankOne, rankOne_mul,
      C.D_toV_of_degree_lt _ (C.degree_ξ_lt hk), C.μ_comp_D (C.degree_ψ_lt hk)]
    split_ifs with h
    · subst h
      rw [ξ_div_X_pow, ψ_div_X_pow]
    · rcases lt_or_gt_of_ne h with h | h
      · rw [(Polynomial.div_eq_zero_iff (p := C.ψ k) (pow_ne_zero _ X_ne_zero)).2, μ_zero,
          rankOne_zero_right]
        rw [degree_X_pow, degree_eq_natDegree (C.monic_ψ k).ne_zero, natDegree_ψ]
        exact_mod_cast (by omega : k - 1 - k / 2 < k - 1 - i)
      · rw [(Polynomial.div_eq_zero_iff (p := C.ξ k) (pow_ne_zero _ X_ne_zero)).2, map_zero,
          rankOne_zero_left]
        rw [degree_X_pow, degree_eq_natDegree (C.monic_ξ k).ne_zero, natDegree_ξ]
        exact_mod_cast h
  rw [Tri.offDiag, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range k) (k / 2)]
  simp only [Finset.mem_range, Nat.div_lt_self hk (by norm_num : 1 < 2), ↓reduceIte]

/-- The bad element `y* = !![N, x; 0, N]` lies in `T`. -/
theorem tri_N_x_N_mem : tri (N : B K) C.xFam N ∈ C.T :=
  C.tri_mem_T C.N_mem_Q C.xFam_mem_M C.N_mem_Q

/-- **`hbad`.** `y* = !![N, x; 0, N]` is bad at exponent `k` in every block `k ≥ 1`. -/
theorem hbad : ∃ y ∈ C.T, ∀ k, 1 ≤ k → ¬ good y k k := by
  refine ⟨_, C.tri_N_x_N_mem, fun k hk hgood => ?_⟩
  rw [good_tri] at hgood
  have hNk : (N : B K) k ^ k = 0 := by rw [N_apply_pow, D_X_pow_eq_zero le_rfl]
  obtain ⟨w, hw⟩ := hgood (C.toV k (X ^ (k - 1))) (by rw [hNk, LinearMap.zero_apply])
  rw [hNk, LinearMap.zero_apply, C.offDiag_N_x_N hk, rankOne_apply, μ_toV, one_mul,
    C.res_of_degree_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : k - 1 < k)),
    coeff_X_pow_self, one_smul] at hw
  have h1 : toPoly (C.toV k 1) = 1 :=
    C.toPoly_toV_of_degree_lt (by rw [degree_one]; exact_mod_cast hk)
  rw [← hw, map_zero] at h1
  exact zero_ne_one h1

/-- **The engine hypotheses for the bi-Toeplitz model**, given that `Q` is von Neumann
regular. -/
theorem hyp [Countable K] (hQ : IsVonNeumannRegular C.Q) : Hyp C.T (good (K := K)) where
  hcount := C.countable_T
  hcrit S y hy n _ hg := C.hcrit hQ S y hy n hg
  hnec S y hy n _ h := C.hnec S y hy n h
  hlarge y _ _ _ _ hk := good_of_two_mul_le y hk
  hgerm _ hy _ hn := eventually_atTop.1 (C.eventually_good hy hn)
  hbad := C.hbad

/-- **`MP_5 P_46` is false**, given that `Q` is von Neumann regular, for any countable field `K`
and any choice of `χ` data. -/
theorem not_MP_5_P_46_of_regular {K : Type} [Field K] [Countable K] (C : ChiData K)
    (hQ : IsVonNeumannRegular C.Q) : ¬ MP_5.{u} P_46 :=
  not_MP_5_P_46_of_engine (C.hyp hQ)

end ChiData

/-- **`MP_5 P_46` is false**, over `𝔽₂`, given that `Q` is von Neumann regular. -/
theorem not_MP_5_P_46_of_regular
    (hQ : IsVonNeumannRegular (ChiData.ofCountable (ZMod 2)).Q) : ¬ MP_5.{u} P_46 :=
  ChiData.not_MP_5_P_46_of_regular _ hQ

end BiToeplitz

end DartLean
