module

public import DartLean.Slop.Rings.R_100231.RoitmanCore
public import DartLean.Slop.Rings.R_100231.RoitmanMori
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-! # A Mori domain `A` with `A[X]` and `A⟦X⟧` not Mori

M. Roitman, *On polynomial extensions of Mori domains over countable fields*, J. Pure Appl.
Algebra **64** (1990) 315–328, §7 (Proposition 7.3, `K = 𝔽₂`), built with the lifting theorem
(Thm 0.1 there = §§1–2 of M. Roitman, *On Mori domains and commutative rings with CC¹ II*,
J. Pure Appl. Algebra **61** (1989) 53–77).

* `I ⊆ B = 𝔽₂[U_{m i}, V_{n j}]` is the ideal of `R_100231` (membership `Good` of the
  degree-2 coefficient matrix `Q2`, all coefficients of degree `< 2` zero);
* `D : LiftData` packages `B_{≥3} ⊆ I ⊆ B_{≥2}`, and `cc1_QZero` is `CC¹` for `(B/I)[z]/(z²)`
  (reduction `R_100231` + core `R_100231.cc1_QZL`);
* `P_122_A`: `A = R_100231.A D` is a Mori domain (`R_100231.wellFoundedGT_A`);
* `not_P_122_polynomial`, `not_P_122_powerSeries`: with `F_n = U_{n0} + U_{n1} X` and
  `G_m = Σ_{j<6} V_{mj} Xʲ`, `Z ∣ G_m F_n` in `A[X]` (and `A⟦X⟧`) iff `m ≠ n` (Lemma 2.4 plus the
  definition of `I`), so `A[X]/(Z)` fails `CC¹` and `A[X]` is not Mori.  The same polynomials work
  in `A⟦X⟧`, so one witness settles both metaproperties.
-/

namespace DartLean

namespace R_100231

open MvPolynomial R_100231 R_100231 R_100231 R_100231 R_100231 MoriCC1

/-- `B = 𝔽₂[U, V]`. -/
abbrev B := MvPolynomial Var K

/-- The exponent of `X_s X_t`. -/
noncomputable def e2 (s t : Var) : Var →₀ ℕ := Finsupp.single s 1 + Finsupp.single t 1

theorem degree_e2 (s t : Var) : (e2 s t).degree = 2 := by
  simp [e2, map_add]

/-- The degree-2 coefficient matrix. -/
noncomputable def Q2 (p : B) : Var → Var → K := fun s t => p.coeff (e2 s t)

/-- The coordinates of a linear form. -/
noncomputable def co (f : B) : Var → K := fun s => f.coeff (Finsupp.single s 1)

theorem Q2_add (p q : B) : Q2 (p + q) = Q2 p + Q2 q := by
  funext s t; simp [Q2]

theorem coeff_mul_of_low (c p : B) (hp : ∀ ν : Var →₀ ℕ, ν.degree < 2 → p.coeff ν = 0)
    (μ : Var →₀ ℕ) (hμ : μ.degree ≤ 2) : (c * p).coeff μ = c.coeff 0 * p.coeff μ := by
  classical
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, μ)]
  · rintro ⟨ν₁, ν₂⟩ hmem hne
    rw [Finset.mem_antidiagonal] at hmem
    have h1 : ν₁ ≠ 0 := fun h => hne (by subst h; simp at hmem; simp [hmem])
    have hd : ν₁.degree + ν₂.degree = μ.degree := by rw [← hmem, map_add]
    have hpos : 0 < ν₁.degree := by
      rcases Nat.eq_zero_or_pos ν₁.degree with h | h
      · exact (h1 ((Finsupp.degree_eq_zero_iff _).mp h)).elim
      · exact h
    simp [hp ν₂ (by omega)]
  · intro h; exact (h (by simp)).elim

theorem exists_single_of_degree_one {ν : Var →₀ ℕ} (h : ν.degree = 1) :
    ∃ u, ν = Finsupp.single u 1 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, ν u ≠ 0 := by
    by_contra hne; push Not at hne
    have : ν = 0 := Finsupp.ext hne
    simp [this] at h
  have hle : Finsupp.single u 1 ≤ ν := by
    intro w
    by_cases hw : u = w
    · subst hw; simp only [Finsupp.single_eq_same]; omega
    · simp [hw]
  refine ⟨u, ?_⟩
  have hsplit : ν = Finsupp.single u 1 + (ν - Finsupp.single u 1) := by
    rw [add_tsub_cancel_of_le hle]
  have hd : (ν - Finsupp.single u 1).degree = 0 := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this; omega
  rw [(Finsupp.degree_eq_zero_iff _).mp hd, add_zero] at hsplit
  exact hsplit

theorem mem_Hd_one_coeff {f : B} (hf : f ∈ Hd 1) {ν : Var →₀ ℕ} (h : f.coeff ν ≠ 0) :
    ∃ u, ν = Finsupp.single u 1 :=
  exists_single_of_degree_one (by have := mem_Hd.mp hf ν h; omega)

/-- The coefficient of `X_s X_t` in a product of linear forms. -/
theorem Q2_mul (f a : B) (hf : f ∈ Hd 1) (ha : a ∈ Hd 1) : Q2 (f * a) = π (co f) (co a) := by
  classical
  funext s t
  simp only [Q2, co, π]
  rw [MvPolynomial.coeff_mul]
  set S : Finset ((Var →₀ ℕ) × (Var →₀ ℕ)) :=
    {(Finsupp.single s 1, Finsupp.single t 1), (Finsupp.single t 1, Finsupp.single s 1)}
  rw [← Finset.sum_subset (s₁ := S)]
  · by_cases hst : s = t
    · subst hst; simp [S]
    · have hne : (Finsupp.single s 1, Finsupp.single t 1) ≠
          ((Finsupp.single t 1 : Var →₀ ℕ), Finsupp.single s 1) := by
        intro h; simp only [Prod.mk.injEq] at h
        exact hst (Finsupp.single_left_injective one_ne_zero h.1)
      rw [ite_eq_right hst, Finset.sum_pair hne]
  · intro x hx
    rw [Finset.mem_antidiagonal]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [e2, add_comm]
  · rintro ⟨ν₁, ν₂⟩ hmem hnot
    rw [Finset.mem_antidiagonal] at hmem
    by_contra hne
    obtain ⟨u, rfl⟩ := mem_Hd_one_coeff hf (left_ne_zero_of_mul hne)
    obtain ⟨v, rfl⟩ := mem_Hd_one_coeff ha (right_ne_zero_of_mul hne)
    apply hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hu : u = s ∨ u = t := by
      have := congrArg (fun ν : Var →₀ ℕ => ν u) hmem
      simp only [e2, Finsupp.add_apply, Finsupp.single_apply] at this
      by_contra h; push Not at h
      simp [Ne.symm h.1, Ne.symm h.2] at this
    rcases hu with rfl | rfl
    · left
      have h' : Finsupp.single u 1 + Finsupp.single v 1 =
          Finsupp.single u 1 + Finsupp.single t 1 := hmem
      exact ⟨rfl, add_left_cancel h'⟩
    · right
      have h' : Finsupp.single u 1 + Finsupp.single v 1 =
          Finsupp.single u 1 + Finsupp.single s 1 := by
        rw [hmem, e2, add_comm]
      exact ⟨rfl, add_left_cancel h'⟩

/-! ### The ideal -/

/-- Roitman's ideal `I`. -/
def I : Ideal B where
  carrier := {p | (∀ μ : Var →₀ ℕ, μ.degree < 2 → p.coeff μ = 0) ∧ Good (Q2 p)}
  zero_mem' := ⟨fun μ _ => by simp, by
    have : Q2 (0 : B) = 0 := by funext s t; simp [Q2]
    rw [this]; exact good_zero⟩
  add_mem' := fun {p q} hp hq => ⟨fun μ hμ => by
    simp [hp.1 μ hμ, hq.1 μ hμ], by rw [Q2_add]; exact hp.2.add hq.2⟩
  smul_mem' := fun c p hp => by
    refine ⟨fun μ hμ => ?_, ?_⟩
    · rw [smul_eq_mul, coeff_mul_of_low c p hp.1 μ (by omega), hp.1 μ hμ, mul_zero]
    · have : Q2 (c • p) = c.coeff 0 • Q2 p := by
        funext s t
        simp only [Q2, smul_eq_mul, Pi.smul_apply]
        rw [coeff_mul_of_low c p hp.1 _ (by rw [degree_e2])]
      rw [this]; exact hp.2.smul _

theorem mem_I {p : B} : p ∈ I ↔ (∀ μ : Var →₀ ℕ, μ.degree < 2 → p.coeff μ = 0) ∧ Good (Q2 p) :=
  Iff.rfl

theorem I_ge3 : ∀ f ∈ Bge (σ := Var) (K := K) 3, f ∈ I := by
  intro f hf
  have hz : ∀ μ : Var →₀ ℕ, μ.degree < 3 → f.coeff μ = 0 := fun μ hμ => by
    by_contra h; have := mem_Bge.mp hf μ h; omega
  refine ⟨fun μ hμ => hz μ (by omega), ?_⟩
  have : Q2 f = 0 := by funext s t; exact hz _ (by rw [degree_e2]; omega)
  rw [this]; exact good_zero

theorem I_le2 : ∀ f ∈ I, f ∈ Bge (σ := Var) (K := K) 2 := fun f hf =>
  mem_Bge.mpr fun μ hμ => by by_contra h; exact hμ (hf.1 μ (by omega))

/-- The lifting data. -/
def D : LiftData Var K := ⟨I, I_ge3, I_le2⟩

theorem mem_I_lin {f a g b : B} (hf : f ∈ Hd 1) (ha : a ∈ Hd 1) (hg : g ∈ Hd 1)
    (hb : b ∈ Hd 1) : f * a + g * b ∈ I ↔ Good (π (co f) (co a) + π (co g) (co b)) := by
  rw [mem_I, Q2_add, Q2_mul f a hf ha, Q2_mul g b hg hb]
  have h2 : f * a + g * b ∈ Hd 2 := add_mem (mul_mem_Hd hf ha) (mul_mem_Hd hg hb)
  simp only [and_iff_right_iff_imp]
  intro _ μ hμ
  by_contra h
  have := mem_Hd.mp h2 μ h
  omega

theorem mem_I_lin1 {f a : B} (hf : f ∈ Hd 1) (ha : a ∈ Hd 1) :
    f * a ∈ I ↔ Good (π (co f) (co a)) := by
  have := mem_I_lin hf ha (zero_mem (Hd 1)) (zero_mem (Hd 1))
  have h0 : co (0 : B) = 0 := by funext s; simp [co]
  simpa [h0] using this

theorem QZero_iff_QZL {y x : B × B} (hy1 : y.1 ∈ Hd 1) (hy2 : y.2 ∈ Hd 1) (hx1 : x.1 ∈ Hd 1)
    (hx2 : x.2 ∈ Hd 1) : QZero I y x ↔ QZL (co y.1, co y.2) (co x.1, co x.2) := by
  unfold QZero QZL
  rw [mem_I_lin1 hy1 hx1, mem_I_lin hy1 hx2 hy2 hx1]

/-- `CC¹` for `(B/I)[z]/(z²)`. -/
theorem cc1_QZero : CC1 (QZero D.I) :=
  cc1_QZero_of_linear I_ge3 fun x y hlin hv => cc1_QZL
    (fun i => (co (x i).1, co (x i).2)) (fun n => (co (y n).1, co (y n).2))
    ⟨fun n i hin => (QZero_iff_QZL (hlin n).2.2.1 (hlin n).2.2.2 (hlin i).1 (hlin i).2.1).mp
      (hv.1 n i hin),
     fun n h => hv.2 n ((QZero_iff_QZL (hlin n).2.2.1 (hlin n).2.2.2 (hlin n).1
      (hlin n).2.1).mpr h)⟩

/-- **Roitman's `A` is a Mori domain.** -/
theorem P_122_A : P_122 (A D) :=
  ⟨inferInstance, inferInstance, wellFoundedGT_A cc1_QZero⟩

/-! ### `A[X]` and `A⟦X⟧` are not Mori -/

/-- `F_n = U_{n0} + U_{n1} X`. -/
noncomputable def Fp (n : ℕ) : Polynomial B :=
  Polynomial.C (X (.inl (n, 0))) + Polynomial.C (X (.inl (n, 1))) * Polynomial.X

/-- `G_m = Σ_{j<6} V_{mj} Xʲ`. -/
noncomputable def Gp (m : ℕ) : Polynomial B :=
  ∑ j : Fin 6, Polynomial.C (X (.inr (m, j))) * Polynomial.X ^ (j : ℕ)

/-- `V_{m r}` (zero for `r ≥ 6`). -/
noncomputable def Vv (m r : ℕ) : B := if h : r < 6 then X (.inr (m, ⟨r, h⟩)) else 0

theorem coeff_Gp (m r : ℕ) : (Gp m).coeff r = Vv m r := by
  classical
  simp only [Gp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Vv]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro hr; exact hj (Fin.ext hr.symm)
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]; intro hr; have := j.isLt; omega

/-- `V_{m, r-1}` (zero for `r = 0`). -/
noncomputable def Vv' (m r : ℕ) : B := if r = 0 then 0 else Vv m (r - 1)

theorem coeff_GF (m n r : ℕ) :
    (Gp m * Fp n).coeff r = Vv m r * X (.inl (n, 0)) + Vv' m r * X (.inl (n, 1)) := by
  rw [Fp, mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C, coeff_Gp, Vv']
  rcases r with _ | r
  · simp
  · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_Gp]; simp

theorem Vv_mem (m r : ℕ) : Vv m r ∈ Hd (σ := Var) (K := K) 1 := by
  unfold Vv; split_ifs
  · exact mem_Hd.mpr fun μ hμ => by
      rw [MvPolynomial.coeff_X] at hμ; split_ifs at hμ with h
      · subst h; simp
      · simp at hμ
  · exact zero_mem _

theorem Vv'_mem (m r : ℕ) : Vv' m r ∈ Hd (σ := Var) (K := K) 1 := by
  unfold Vv'; split_ifs
  · exact zero_mem _
  · exact Vv_mem _ _

theorem X_mem (s : Var) : (X s : B) ∈ Hd 1 := mem_Hd.mpr fun μ hμ => by
  rw [MvPolynomial.coeff_X] at hμ; split_ifs at hμ with h
  · subst h; simp
  · simp at hμ

theorem co_X (s u : Var) : co (X s : B) u = if u = s then 1 else 0 := by
  simp only [co, MvPolynomial.coeff_X]
  by_cases h : u = s
  · subst h; simp
  · rw [ite_eq_right, ite_eq_right h]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm

theorem co_Vv (m r : ℕ) (u : Var) :
    co (Vv m r) u = match u with
      | .inl _ => 0
      | .inr q => if q.1 = m ∧ (q.2 : ℕ) = r then 1 else 0 := by
  unfold Vv
  split_ifs with h
  · rw [co_X]
    rcases u with p | ⟨m', j⟩
    · simp
    · simp only [Sum.inr.injEq, Prod.mk.injEq]
      by_cases hm : m' = m
      · by_cases hj : (j : ℕ) = r
        · simp [hm, hj, Fin.ext_iff]
        · simp [hm, hj, Fin.ext_iff]
      · simp [hm]
  · have hc : co (0 : B) u = 0 := by simp [co]
    rw [hc]
    rcases u with p | ⟨m', j⟩
    · rfl
    · simp only
      rw [ite_eq_right]; rintro ⟨-, hj⟩; have := j.isLt; omega

/-- The coefficient matrix of `coeff_r (G_m F_n)` at `(U_{m' i}, V_{n' j})`. -/
theorem M_eval (m n r : ℕ) (p : ℕ × Fin 2) (q : ℕ × Fin 6) :
    (π (co (Vv m r)) (co (X (.inl (n, 0)))) + π (co (Vv' m r)) (co (X (.inl (n, 1)))))
      (.inl p) (.inr q) =
    (if q.1 = m ∧ (q.2 : ℕ) = r ∧ p = (n, 0) then 1 else 0) +
      (if r ≠ 0 ∧ q.1 = m ∧ (q.2 : ℕ) = r - 1 ∧ p = (n, 1) then 1 else 0) := by
  simp only [Pi.add_apply, π_inl_inr, co_X]
  have hVl : co (Vv m r) (.inl p) = 0 := by rw [co_Vv]
  have hV'l : co (Vv' m r) (.inl p) = 0 := by
    unfold Vv'; split_ifs
    · simp [co]
    · rw [co_Vv]
  have hV'r : co (Vv' m r) (.inr q) =
      if r ≠ 0 ∧ q.1 = m ∧ (q.2 : ℕ) = r - 1 then 1 else 0 := by
    unfold Vv'
    by_cases h0 : r = 0
    · simp [co, h0]
    · rw [ite_eq_right h0, co_Vv]
      simp only
      by_cases h : q.1 = m ∧ (q.2 : ℕ) = r - 1 <;> simp [h, h0]
  rw [hVl, hV'l, hV'r, co_Vv]
  simp only [Sum.inr_ne_inl, ite_false, mul_zero, zero_add, Sum.inl.injEq]
  congr 1
  · by_cases h1 : q.1 = m ∧ (q.2 : ℕ) = r <;> by_cases h2 : p = (n, 0) <;> simp [h1, h2]
  · by_cases h1 : r ≠ 0 ∧ q.1 = m ∧ (q.2 : ℕ) = r - 1 <;> by_cases h2 : p = (n, 1) <;>
      simp [h1, h2]

theorem sameSide_zero (m n r : ℕ) (s t : Var) (hst : SameSide s t) :
    (π (co (Vv m r)) (co (X (.inl (n, 0)))) + π (co (Vv' m r)) (co (X (.inl (n, 1))))) s t = 0 := by
  have hVl : ∀ p, co (Vv m r) (.inl p) = 0 := fun p => by rw [co_Vv]
  have hV'l : ∀ p, co (Vv' m r) (.inl p) = 0 := fun p => by
    unfold Vv'; split_ifs
    · simp [co]
    · rw [co_Vv]
  have hXr : ∀ i q, co (X (.inl (n, i)) : B) (.inr q) = 0 := fun i q => by rw [co_X]; simp
  rcases s with p | q <;> rcases t with p' | q' <;> simp [SameSide] at hst <;>
    simp [π, hVl, hV'l, hXr]

theorem coeff_GF_mem_iff (m n r : ℕ) :
    (Gp m * Fp n).coeff r ∈ I ↔
      Good (π (co (Vv m r)) (co (X (.inl (n, 0)))) +
        π (co (Vv' m r)) (co (X (.inl (n, 1))))) := by
  rw [coeff_GF]
  exact mem_I_lin (Vv_mem m r) (X_mem _) (Vv'_mem m r) (X_mem _)

theorem coeff_GF_mem (m n r : ℕ) (hmn : m ≠ n) : (Gp m * Fp n).coeff r ∈ I := by
  rw [coeff_GF_mem_iff]
  refine ⟨sameSide_zero m n r, fun m' n' j => ?_, fun N => ?_⟩
  · rw [M_eval, M_eval]
    have hj1 := j.isLt
    by_cases hc : n' = m ∧ m' = n ∧ (j : ℕ) + 1 = r
    · obtain ⟨rfl, rfl, hr⟩ := hc
      simp [Fin.val_succ, Fin.val_castSucc, hr]
      omega
    · rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
      · rintro ⟨h0, h1, h2, h3⟩; simp only [Prod.mk.injEq] at h3
        simp [Fin.val_castSucc] at h2; exact hc ⟨h1, h3.1, by omega⟩
      · rintro ⟨h1, h2, h3⟩; simp only [Prod.mk.injEq] at h3; exact absurd h3.2 (by decide)
      · rintro ⟨h0, h1, h2, h3⟩; simp only [Prod.mk.injEq] at h3; exact absurd h3.2 (by decide)
      · rintro ⟨h1, h2, h3⟩; simp only [Prod.mk.injEq] at h3
        simp [Fin.val_succ] at h2; exact hc ⟨h1, h3.1, by omega⟩
  · rw [M_eval, M_eval]
    have h1 : ¬ (N = m ∧ N = n) := fun h => hmn (h.1.symm.trans h.2)
    rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]
    · rintro ⟨-, h, -, h'⟩; simp only [Prod.mk.injEq] at h'; exact h1 ⟨h, h'.1⟩
    · rintro ⟨h, -, h'⟩; simp only [Prod.mk.injEq] at h'; exact h1 ⟨h, h'.1⟩
    · rintro ⟨-, h, -, h'⟩; simp only [Prod.mk.injEq] at h'; exact h1 ⟨h, h'.1⟩
    · rintro ⟨h, -, h'⟩; simp only [Prod.mk.injEq] at h'; exact h1 ⟨h, h'.1⟩

theorem coeff_GF_not_mem (n : ℕ) : (Gp n * Fp n).coeff 2 ∉ I := by
  rw [coeff_GF_mem_iff]
  intro h
  have := h.2.2 n
  rw [M_eval, M_eval] at this
  simp at this

/-! ### Transfer to `A[X]` and `A⟦X⟧` -/

/-- `Z ∣ c` in `A` for `c ∈ B` iff `c ∈ I`. -/
theorem Z_dvd_ι_iff' {c : B} : Z D ∣ ι D c ↔ c ∈ I := Z_dvd_ι_iff

theorem C_Z_dvd_iff (m n : ℕ) :
    Polynomial.C (Z D) ∣ (Gp m).map (ι D) * (Fp n).map (ι D) ↔
      ∀ r, (Gp m * Fp n).coeff r ∈ I := by
  rw [← Polynomial.map_mul, Polynomial.C_dvd_iff_dvd_coeff]
  simp only [Polynomial.coeff_map]
  exact forall_congr' fun r => Z_dvd_ι_iff'

theorem not_cc1_polynomial : ¬ CC1 (dvdRel (Polynomial.C (Z D))) := by
  intro h
  refine h (fun i => (Fp i).map (ι D)) (fun n => (Gp n).map (ι D))
    ⟨fun n i hin => (C_Z_dvd_iff n i).mpr fun r => coeff_GF_mem n i r (by omega),
     fun n hn => coeff_GF_not_mem n ((C_Z_dvd_iff n n).mp hn 2)⟩

theorem C_Z_ne_zero : Polynomial.C (Z D) ≠ 0 := by
  rw [Ne, Polynomial.C_eq_zero]; exact Z_ne_zero

/-- **`A[X]` is not Mori.** -/
theorem not_P_122_polynomial : ¬ P_122 (Polynomial (A D)) := by
  rintro ⟨_, _, hwf⟩
  exact not_cc1_polynomial (cc1_of_wellFoundedGT_divisorial hwf C_Z_ne_zero)

theorem powerSeries_C_dvd_iff {R : Type*} [CommRing R] (a : R) (p : Polynomial R) :
    PowerSeries.C a ∣ (p : PowerSeries R) ↔ Polynomial.C a ∣ p := by
  constructor
  · rintro ⟨ψ, hψ⟩
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    refine ⟨PowerSeries.coeff i ψ, ?_⟩
    have := congrArg (PowerSeries.coeff i) hψ
    rwa [Polynomial.coeff_coe, PowerSeries.coeff_C_mul] at this
  · rintro ⟨q, rfl⟩
    exact ⟨(q : PowerSeries R), by rw [Polynomial.coe_mul, Polynomial.coe_C]⟩

/-- **`A⟦X⟧` is not Mori.** -/
theorem not_P_122_powerSeries : ¬ P_122 (PowerSeries (A D)) := by
  rintro ⟨_, _, hwf⟩
  have hc : (PowerSeries.C (Z D)) ≠ 0 := fun h => Z_ne_zero (by
    have := congrArg PowerSeries.constantCoeff h; simpa using this)
  refine cc1_of_wellFoundedGT_divisorial hwf hc (fun i => ((Fp i).map (ι D) : PowerSeries (A D)))
    (fun n => ((Gp n).map (ι D) : PowerSeries (A D))) ⟨fun n i hin => ?_, fun n hn => ?_⟩
  · simp only [dvdRel]
    rw [← Polynomial.coe_mul, powerSeries_C_dvd_iff]
    exact (C_Z_dvd_iff n i).mpr fun r => coeff_GF_mem n i r (by omega)
  · simp only [dvdRel] at hn
    rw [← Polynomial.coe_mul, powerSeries_C_dvd_iff] at hn
    exact coeff_GF_not_mem n ((C_Z_dvd_iff n n).mp hn 2)

end R_100231

end DartLean
