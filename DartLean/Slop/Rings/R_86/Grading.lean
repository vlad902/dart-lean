module

public import DartLean.Slop.Rings.R_86.Coefficients

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # The `t`-grading of `RING_000086` and the colon ideal `L = {g : τ g ∈ R}`

In the model `Θ : R_86 ↪ M₂(ℚ[t,x])`, `R = A₀ ⊕ ⊕_{j ≥ 1} tʲ ω`: every `Θ r` is
`∑ tʲ p_j` with `p_0 ∈ A₀` and `p_j ∈ ω` for `j ≥ 1` (`Gr_Theta`; the `p_j` are packaged as a
polynomial `p ∈ M₂[X]` evaluated at the central `t`), and conversely `tʲ ω ⊆ Θ(R)`
(`exists_Theta_tv_smul`, using `E = E²`).

Since `θ(p_j)` involves only `u₀₀, v₀₀`, the `t`-coefficients of `θ(Θ r)` are the `θ(p_j)`
(`ab_coeff_eq_zero`).  With `A₀ ∩ ker θ = C` (`mem_Cid_of_ab_eq_zero`) this identifies
`L = {g ∈ R : τ g ∈ R}` with `R ∩ ker θ = C ⊕ ⊕_{j ≥ 1} tʲ (C ∩ ω)`:

* `τ g ∈ R` forces `θ g = 0` (`ab_eq_zero_of_tau`: `θ(τ g) = (v₀₀ + v₁₁) θ(g)` is free of `v₁₁`);
* `θ (Θ r) = 0` gives a graded decomposition with coefficients in `C` (`LGr_of_ab_eq_zero`);
* such a decomposition gives `τ g ∈ Θ(R)`, as `τ C ⊆ A₀` and `τ (C ∩ ω) ⊆ ω`
  (`exists_Theta_tau_of_LGr`).
-/

namespace R_86.SS

open Polynomial in
/-- Evaluation of `M₂[X]` at the central element `t`. -/
noncomputable def evT : M2P[X] →+* M2P :=
  Polynomial.eval₂RingHom' (RingHom.id M2P) (tv • (1 : M2P))
    (fun a ↦ (Commute.one_right a).smul_right tv)

theorem evT_apply (p : Polynomial M2P) : evT p = p.eval₂ (RingHom.id M2P) (tv • (1 : M2P)) := rfl

theorem evT_eq_sum (p : Polynomial M2P) :
    evT p = ∑ n ∈ p.support, tv ^ n • p.coeff n := by
  rw [evT_apply, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RingHom.id_apply, smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one]

/-- The degree-`n` coefficient spaces: `A₀` in degree `0`, `ω` above. -/
noncomputable def Wd : ℕ → Submodule ℚ M2P
  | 0 => Subalgebra.toSubmodule A0
  | _ + 1 => om

theorem Wd_le {n : ℕ} {z : M2P} (hz : z ∈ Wd n) : z ∈ A0 := by
  cases n with
  | zero => exact hz
  | succ n => exact om_le hz

theorem Wd_mul {i j : ℕ} {y z : M2P} (hy : y ∈ Wd i) (hz : z ∈ Wd j) : y * z ∈ Wd (i + j) := by
  cases i with
  | zero =>
      cases j with
      | zero => exact A0.mul_mem hy hz
      | succ j => rw [zero_add]; exact om_mul_left hy hz
  | succ i =>
      rw [show i + 1 + j = (i + j) + 1 by omega]
      exact om_mul_right (Wd_le hz) hy

/-- `g = ∑ tⁿ p_n` with `p_n ∈ Wd n`. -/
def Gr (g : M2P) : Prop := ∃ p : Polynomial M2P, evT p = g ∧ ∀ n, p.coeff n ∈ Wd n

theorem Gr_Theta (r : R_86) : Gr (Theta r) := by
  induction r using induction86 with
  | gen p q =>
      refine ⟨Polynomial.C (gU p q), by rw [evT_apply,
        Polynomial.eval₂_C, RingHom.id_apply, Theta_eE], fun n ↦ ?_⟩
      rw [Polynomial.coeff_C]
      split_ifs with h
      · subst h; exact gU_mem0 p q
      · exact Submodule.zero_mem _
  | tgen p q =>
      refine ⟨Polynomial.C (gU p q) * Polynomial.X, ?_, fun n ↦ ?_⟩
      · rw [map_mul, evT_apply, evT_apply, Polynomial.eval₂_C, Polynomial.eval₂_X,
          RingHom.id_apply, Theta_tE, Matrix.mul_smul, Matrix.mul_one]
      · rw [Polynomial.coeff_C_mul_X]
        split_ifs with h
        · subst h; exact gU_mem_om p q
        · exact Submodule.zero_mem _
  | alg r =>
      refine ⟨Polynomial.C (algebraMap ℚ M2P r), by rw [evT_apply,
        Polynomial.eval₂_C, RingHom.id_apply, Theta_ratR], fun n ↦ ?_⟩
      rw [Polynomial.coeff_C]
      split_ifs with h
      · subst h; exact A0.algebraMap_mem r
      · exact Submodule.zero_mem _
  | add x y hx hy =>
      obtain ⟨p, hp, hpc⟩ := hx
      obtain ⟨q, hq, hqc⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq, map_add], fun n ↦ by
        rw [Polynomial.coeff_add]; exact Submodule.add_mem _ (hpc n) (hqc n)⟩
  | mul x y hx hy =>
      obtain ⟨p, hp, hpc⟩ := hx
      obtain ⟨q, hq, hqc⟩ := hy
      refine ⟨p * q, by rw [map_mul, hp, hq, map_mul], fun n ↦ ?_⟩
      rw [Polynomial.coeff_mul]
      refine Submodule.sum_mem _ fun ij hij ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hij]
      exact Wd_mul (hpc ij.1) (hqc ij.2)

theorem A0_le_range {g : M2P} (hg : g ∈ A0) : g ∈ Theta.range := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨⟨p, q⟩, rfl⟩ := hx; exact ⟨eE p q, Theta_eE p q⟩
  | algebraMap r => exact ⟨ratR r, Theta_ratR r⟩
  | add x y _ _ hx hy => exact Theta.range.add_mem hx hy
  | mul x y _ _ hx hy => exact Theta.range.mul_mem hx hy

theorem tv_pow_gU_mem (i : ℕ) (p q : Fin 2) : tv ^ (i + 1) • gU p q ∈ Theta.range := by
  induction i generalizing p q with
  | zero => exact ⟨tE p q, by rw [Theta_tE, zero_add, pow_one]⟩
  | succ i ih =>
      have e : tv ^ (i + 1 + 1) • gU p q =
          (tv • gU p 0) * (tv ^ (i + 1) • gU 0 q) + (tv • gU p 1) * (tv ^ (i + 1) • gU 1 q) := by
        rw [← gU_idem p q]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, pow_succ]
      rw [e]
      exact Theta.range.add_mem
        (Theta.range.mul_mem ⟨tE p 0, Theta_tE p 0⟩ (ih 0 q))
        (Theta.range.mul_mem ⟨tE p 1, Theta_tE p 1⟩ (ih 1 q))

/-- **`tⁿ Wd n ⊆ Θ(R)`.** -/
theorem tv_smul_mem_range {n : ℕ} {y : M2P} (hy : y ∈ Wd n) : tv ^ n • y ∈ Theta.range := by
  cases n with
  | zero => rw [pow_zero, one_smul]; exact A0_le_range hy
  | succ n =>
      change y ∈ om at hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨a, ha, b, hb, p, q, rfl⟩ := hx
          have e : tv ^ (n + 1) • (a * gU p q * b) = a * (tv ^ (n + 1) • gU p q) * b := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
          rw [e]
          exact Theta.range.mul_mem (Theta.range.mul_mem (A0_le_range ha) (tv_pow_gU_mem n p q))
            (A0_le_range hb)
      | zero => rw [smul_zero]; exact Theta.range.zero_mem
      | add x y _ _ hx hy => rw [smul_add]; exact Theta.range.add_mem hx hy
      | smul r x _ hx =>
          rw [smul_comm]
          obtain ⟨s, hs⟩ := hx
          exact ⟨ratR r * s, by
            rw [map_mul, hs, Theta_ratR, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
              Matrix.one_mul]⟩

/-! ### Separation of `t`-coefficients -/

theorem dlt_tv : dlt tv = tv := by simp [dlt, tv]

/-- The constant-in-`t` part, through `ℚ[t,x] ≃ (ℚ[x])[t]`. -/
noncomputable def oel : Poly_86 ≃ₐ[ℚ] Polynomial (MvPolynomial ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ) :=
  optionEquivLeft ℚ _

theorem oel_S2 {q : Poly_86} (hq : q ∈ S2) : oel q = Polynomial.C ((oel q).coeff 0) := by
  have : ∃ c, oel q = Polynomial.C c := by
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨MvPolynomial.X (Sum.inl 0, Sum.inl 0), by simp [oel, u00]⟩
        · exact ⟨MvPolynomial.X (Sum.inl 0, Sum.inr 0), by simp [oel, v00]⟩
    | algebraMap r => exact ⟨MvPolynomial.C r, by simp [oel, MvPolynomial.algebraMap_eq]⟩
    | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
    | mul x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
        exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩
  obtain ⟨c, hc⟩ := this
  rw [hc, Polynomial.coeff_C_zero]

/-- **The `t`-coefficients of `θ(∑ tⁿ p_n)` are the `θ(p_n)`.** -/
theorem ab_coeff_eq_zero (p : Polynomial M2P) (hp : ∀ n, p.coeff n ∈ A0) (h : ab (evT p) = 0)
    (n : ℕ) : ab (p.coeff n) = 0 := by
  classical
  set c : ℕ → MvPolynomial _ ℚ := fun n ↦ (oel (ab (p.coeff n))).coeff 0 with hc
  have hsum : oel (ab (evT p)) = ∑ m ∈ p.support, Polynomial.C (c m) * Polynomial.X ^ m := by
    rw [evT_eq_sum, ← abL_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [abL_apply, ab_smul, map_pow, dlt_tv, map_mul, map_pow, oel_S2 (ab_mem_S2 (hp m)),
      show oel tv = Polynomial.X by simp [oel, tv], mul_comm]
  rw [h, map_zero] at hsum
  have hcoeff := congrArg (fun P : Polynomial (MvPolynomial _ ℚ) ↦ P.coeff n) hsum
  simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Polynomial.mem_support_iff] at hcoeff
  by_cases hn : p.coeff n = 0
  · rw [hn]; simp [ab]
  · simp only [ne_eq, hn, not_false_eq_true, ite_true] at hcoeff
    have h2 := oel_S2 (ab_mem_S2 (hp n))
    rw [show (oel (ab (p.coeff n))).coeff 0 = c n from rfl, ← hcoeff, map_zero] at h2
    exact oel.injective (by rw [h2, map_zero])

/-! ### The colon ideal -/

/-- **`τ g ∈ R` forces `θ g = 0`.** -/
theorem ab_eq_zero_of_tau {b : M2P} (hb : b ∈ A) {b' : M2P} (hb' : b' ∈ A) (h : tau • b = b') :
    ab b = 0 := by
  have hab : (X v00 + X v11) * ab b = ab b' := by
    rw [← h]
    simp [ab, tau, dlt, vM]
  have h1 := congrArg shift hab
  rw [map_mul, shift_S3 (ab_mem hb), shift_S3 (ab_mem hb')] at h1
  have h2 : shift (X v00 + X v11) = X v00 + X v11 + 1 := by simp [shift, add_assoc]
  rw [h2, ← hab, add_mul, add_eq_left, one_mul] at h1
  exact h1

/-- `g = ∑ tⁿ p_n` with `p_n ∈ Wd n ∩ C`. -/
def LGr (g : M2P) : Prop :=
  ∃ p : Polynomial M2P, evT p = g ∧ ∀ n, p.coeff n ∈ Wd n ∧ p.coeff n ∈ Cid

theorem LGr_of_ab_eq_zero {r : R_86} (h : ab (Theta r) = 0) : LGr (Theta r) := by
  obtain ⟨p, hp, hpc⟩ := Gr_Theta r
  refine ⟨p, hp, fun n ↦ ⟨hpc n, mem_Cid_of_ab_eq_zero (Wd_le (hpc n)) ?_⟩⟩
  exact ab_coeff_eq_zero p (fun n ↦ Wd_le (hpc n)) (by rw [hp, h]) n

theorem tau_smul_Cid {z : M2P} (hz : z ∈ Cid) : tau • z ∈ A0 := by
  have htc : tau • cM ∈ A0 := by
    rw [← vM_cM_add]
    exact A0.add_mem (A0.mul_mem (gU_mem0 0 1) cM_mem0) (A0.mul_mem cM_mem0 (gU_mem0 0 1))
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have e : tau • (a * cM * b) = a * (tau • cM) * b := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [e]; exact A0.mul_mem (A0.mul_mem ha htc) hb
  | zero => rw [smul_zero]; exact A0.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact A0.add_mem hx hy
  | smul r x _ hx => rw [smul_comm]; exact A0.smul_mem hx r

theorem tau_smul_Wd {n : ℕ} {z : M2P} (hz : z ∈ Cid) (hzw : z ∈ Wd n) : tau • z ∈ Wd n := by
  cases n with
  | zero => exact tau_smul_Cid hz
  | succ n =>
      change tau • z ∈ om
      refine mem_om_of_mul_cM (tau_smul_Cid hz) ?_
      have htc : tau • cM ∈ A0 := by
        simpa using tau_smul_Cid cM_mem_Cid
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      exact om_mul_right htc hzw

/-- **`L`-decompositions give `τ g ∈ Θ(R)`.** -/
theorem exists_Theta_tau_of_LGr {g : M2P} (hg : LGr g) : ∃ r, Theta r = tau • g := by
  obtain ⟨p, rfl, hp⟩ := hg
  rw [evT_eq_sum, Finset.smul_sum]
  refine Theta.range.sum_mem fun n _ ↦ ?_
  rw [smul_comm]
  exact tv_smul_mem_range (tau_smul_Wd (hp n).2 (hp n).1)

end R_86.SS

end DartLean
