module

public import DartLean.Slop.Rings.R_169.Homog

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # Kerr's `P₂` basis lemma

Kerr asserts without proof (J. Algebra **61** (1979) 590–592, p. 591) that

> `P₂` is the free `K`-module with basis `B = {γᵢⱼ = aᵢcⱼ − bᵢdⱼ, αᵢⱼ = aᵢbⱼ − aⱼbᵢ,
> βᵢⱼ = cᵢdⱼ − cⱼdᵢ}`.

The proof is elementary once one knows that `f` is a *monomial map* (`R_169.f_169_monomial`): the
quadratic monomials of `T` fall into the fibres of `μ` listed below, and the fibres of size `2`
are exactly the three families of `B`.

| image | preimages in `T₂` |
|---|---|
| `u² xᵢxⱼ` | `aᵢaⱼ` |
| `u xᵢxⱼ` | `aᵢbⱼ`, `aⱼbᵢ` |
| `xᵢxⱼ` | `bᵢbⱼ` |
| `u² xᵢyⱼ` | `aᵢdⱼ` |
| `u xᵢyⱼ` | `aᵢcⱼ`, `bᵢdⱼ` |
| `xᵢyⱼ` | `bᵢcⱼ` |
| `u² yᵢyⱼ` | `dᵢdⱼ` |
| `u yᵢyⱼ` | `cᵢdⱼ`, `cⱼdᵢ` |
| `yᵢyⱼ` | `cᵢcⱼ` |

Only the *spanning* half of Kerr's statement is needed downstream, and it is proved here in the
sharper form that is actually used: **every quadratic element of `P` is a scalar multiple of
`γ₀₀` modulo Kerr's ideal `I`** (`exists_sub_smul_γ_mem_I_of_isHomogeneous_two`).  Combined with
homogeneity of `P` (`R_169.f_169_homogeneousComponent`) and `P₀ = P₁ = 0` this gives the fact the
whole Goldie argument rests on: `P/I` is the one-dimensional ideal `ℚ·γ` of `R_169`
(`exists_sub_smul_γ_mem_I`).

The bookkeeping device is a set of **canonical** quadratic monomials — one from each fibre of
`μ`, chosen as `aᵢbⱼ (i ≤ j)`, `aᵢcⱼ`, `cᵢdⱼ (i ≤ j)` in the three two-element fibres — on which
`μ` is injective (`good_inj`).  Every quadratic monomial is congruent modulo `I` to a
combination of canonical monomials together with the one extra monomial `b₀d₀` occurring in
`γ₀₀` (`exists_good_reduction`), and a combination of those in `ker f` must be a multiple of
`γ₀₀`. -/

/-- The exponent vector of the quadratic monomial `X v * X w`. -/
noncomputable def pr169 (v w : VarT169) : VarT169 →₀ ℕ := Finsupp.single v 1 + Finsupp.single w 1

theorem pr169_comm (v w : VarT169) : pr169 v w = pr169 w v := add_comm _ _

theorem monomial_pr169 (v w : VarT169) (c : ℚ) :
    (monomial (pr169 v w) c : T169sub) = C c * (X v * X w) := by
  simp [pr169, MvPolynomial.X, monomial_mul_monomial, C_mul_monomial]

theorem μ_169_pr169 (v w : VarT169) : μ_169 (pr169 v w) = ν_169 v + ν_169 w := μ_169_pr v w

theorem pr169_eq_iff (v w v' w' : VarT169) :
    pr169 v w = pr169 v' w' ↔ (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') :=
  R_169.single_add_single_eq_iff v w v' w'

/-- The canonical representative pairs: one quadratic monomial from each fibre of `μ`. -/
def GoodPair169 : VarT169 → VarT169 → Prop
  | .a _, .a _ => True
  | .a i, .b j => i ≤ j
  | .a _, .c _ => True
  | .a _, .d _ => True
  | .b _, .b _ => True
  | .b _, .c _ => True
  | .c _, .c _ => True
  | .c i, .d j => i ≤ j
  | .d _, .d _ => True
  | _, _ => False

/-- A **canonical** quadratic exponent vector. -/
def Good169 (d : VarT169 →₀ ℕ) : Prop := ∃ v w, GoodPair169 v w ∧ d = pr169 v w

/-- Canonical, or the one extra monomial `b₀d₀` that `γ₀₀` contributes. -/
def Good169' (d : VarT169 →₀ ℕ) : Prop := Good169 d ∨ d = pr169 (.b 0) (.d 0)

theorem Good169.good' {d : VarT169 →₀ ℕ} (h : Good169 d) : Good169' d := Or.inl h

theorem good_ac (i j : ℕ) : Good169 (pr169 (.a i) (.c j)) :=
  ⟨.a i, .c j, trivial, rfl⟩

/-- **`μ` is injective on canonical quadratic monomials.** -/
theorem good_inj {d d' : VarT169 →₀ ℕ} (hd : Good169 d) (hd' : Good169 d')
    (h : μ_169 d = μ_169 d') : d = d' := by
  obtain ⟨v, w, hvw, rfl⟩ := hd
  obtain ⟨v', w', hv'w', rfl⟩ := hd'
  rw [μ_169_pr169, μ_169_pr169] at h
  obtain ⟨hu, hm⟩ := ν_add_eq h
  rw [R_169.single_add_single_eq_iff] at hm
  rw [pr169_eq_iff]
  cases v <;> cases w <;> cases v' <;> cases w' <;>
    simp_all [GoodPair169, mv_169, uv_169] <;> omega

theorem pr_bd_not_good : ¬ Good169 (pr169 (.b 0) (.d 0)) := by
  rintro ⟨v, w, hvw, h⟩
  rw [pr169_eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [GoodPair169] at hvw

theorem μ_pr_bd_eq : μ_169 (pr169 (.b 0) (.d 0)) = μ_169 (pr169 (.a 0) (.c 0)) := by
  rw [μ_169_pr169, μ_169_pr169]
  simp only [ν_169]
  abel

/-- `μ` is injective on `Good'` once the monomial `a₀c₀` is removed (it is the only other member
of the fibre of `b₀d₀`). -/
theorem good'_inj_off {d d' : VarT169 →₀ ℕ} (hd : Good169' d) (hd' : Good169' d')
    (hdne : d ≠ pr169 (.a 0) (.c 0)) (hd'ne : d' ≠ pr169 (.a 0) (.c 0))
    (h : μ_169 d = μ_169 d') : d = d' := by
  rcases hd with hd | rfl
  · rcases hd' with hd' | rfl
    · exact good_inj hd hd' h
    · exact absurd (good_inj hd (good_ac 0 0) (h.trans μ_pr_bd_eq)) hdne
  · rcases hd' with hd' | rfl
    · exact absurd (good_inj (good_ac 0 0) hd' (μ_pr_bd_eq.symm.trans h)).symm hd'ne
    · rfl

/-! ### The generators of `I` that do the reducing -/

theorem α_mem_I (i j : ℕ) : α_169 i j ∈ I_169 :=
  Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩)))

theorem β_mem_I (i j : ℕ) : β_169 i j ∈ I_169 :=
  Ideal.subset_span (Or.inl (Or.inr ⟨i, j, rfl⟩))

theorem γ_offdiag_mem_I {i j : ℕ} (h : i ≠ j) : γ_169 i j ∈ I_169 :=
  Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, h, rfl⟩))))

theorem γ_diag_sub_mem_I (i j : ℕ) : γ_169 i i - γ_169 j j ∈ I_169 :=
  Ideal.subset_span (Or.inr ⟨i, j, rfl⟩)

/-! ### Reducing a quadratic monomial modulo `I` -/

/-- `monomial d c` is congruent modulo `I` to a combination of canonical monomials. -/
def Red169 (d : VarT169 →₀ ℕ) (c : ℚ) : Prop :=
  ∃ z : T169sub, (∀ e ∈ z.support, Good169' e) ∧ monomial d c - z ∈ I_169

theorem support_monomial_mem {d e : VarT169 →₀ ℕ} {c : ℚ}
    (he : e ∈ (monomial d c : T169sub).support) : e = d := by
  by_contra hc
  exact MvPolynomial.mem_support_iff.mp he (by simp [coeff_monomial, Ne.symm hc])

theorem support_three_mem {d1 d2 d3 e : VarT169 →₀ ℕ} {c : ℚ}
    (he : e ∈ (monomial d1 c - monomial d2 c + monomial d3 c : T169sub).support) :
    e = d1 ∨ e = d2 ∨ e = d3 := by
  by_contra hc
  push Not at hc
  refine MvPolynomial.mem_support_iff.mp he ?_
  simp [coeff_monomial, Ne.symm hc.1, Ne.symm hc.2.1, Ne.symm hc.2.2]

theorem red_of_good' {d : VarT169 →₀ ℕ} (hd : Good169' d) (c : ℚ) : Red169 d c :=
  ⟨monomial d c, fun e he => support_monomial_mem he ▸ hd, by simp⟩

/-- Reduce `X v * X w` to the canonical `X v' * X w'`, the difference being in `I`. -/
theorem red_of_pair {v w v' w' : VarT169} (hgood : Good169' (pr169 v' w')) (c : ℚ)
    (h : (X v * X w - X v' * X w' : T169sub) ∈ I_169) : Red169 (pr169 v w) c := by
  refine ⟨monomial (pr169 v' w') c, fun e he => support_monomial_mem he ▸ hgood, ?_⟩
  rw [monomial_pr169, monomial_pr169, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h

theorem good_pair {v w : VarT169} (h : GoodPair169 v w) : Good169' (pr169 v w) :=
  Or.inl ⟨v, w, h, rfl⟩

theorem good_pair_comm {v w : VarT169} (h : GoodPair169 w v) : Good169' (pr169 v w) :=
  Or.inl ⟨w, v, h, pr169_comm v w⟩

/-- The diagonal case `bᵢdᵢ`: it needs *three* canonical monomials, because `γᵢᵢ` is congruent
to `γ₀₀` rather than to `0`. -/
theorem red_bd_diag (i : ℕ) (c : ℚ) : Red169 (pr169 (.b i) (.d i)) c := by
  refine ⟨monomial (pr169 (.a i) (.c i)) c - monomial (pr169 (.a 0) (.c 0)) c
            + monomial (pr169 (.b 0) (.d 0)) c, fun e he => ?_, ?_⟩
  · rcases support_three_mem he with rfl | rfl | rfl
    · exact (good_ac i i).good'
    · exact (good_ac 0 0).good'
    · exact Or.inr rfl
  · have hid : (monomial (pr169 (VarT169.b i) (VarT169.d i)) c
        - (monomial (pr169 (VarT169.a i) (VarT169.c i)) c
          - monomial (pr169 (VarT169.a 0) (VarT169.c 0)) c
          + monomial (pr169 (VarT169.b 0) (VarT169.d 0)) c) : T169sub)
        = C c * (γ_169 0 0 - γ_169 i i) := by
      simp only [monomial_pr169, γ_169]
      ring
    rw [hid]
    exact Ideal.mul_mem_left _ _ (γ_diag_sub_mem_I 0 i)

/-- **Every quadratic monomial reduces.** -/
theorem exists_good_reduction (v w : VarT169) (c : ℚ) : Red169 (pr169 v w) c := by
  match v, w with
  | .a i, .a j => exact red_of_good' (good_pair (v := .a i) (w := .a j) trivial) c
  | .a i, .b j =>
      rcases le_or_gt i j with h | h
      · exact red_of_good' (good_pair (v := .a i) (w := .b j) h) c
      · exact red_of_pair (v' := .a j) (w' := .b i)
          (good_pair (v := .a j) (w := .b i) (le_of_lt h)) c (α_mem_I i j)
  | .a i, .c j => exact red_of_good' (good_pair (v := .a i) (w := .c j) trivial) c
  | .a i, .d j => exact red_of_good' (good_pair (v := .a i) (w := .d j) trivial) c
  | .b i, .a j =>
      rcases le_or_gt j i with h | h
      · exact red_of_good' (good_pair_comm (v := .b i) (w := .a j) h) c
      · refine red_of_pair (v' := .a i) (w' := .b j)
          (good_pair (v := .a i) (w := .b j) (le_of_lt h)) c ?_
        have : (X (VarT169.b i) * X (VarT169.a j) - X (VarT169.a i) * X (VarT169.b j) : T169sub)
            = -(α_169 i j) := by rw [α_169]; ring
        rw [this]
        exact neg_mem (α_mem_I i j)
  | .b i, .b j => exact red_of_good' (good_pair (v := .b i) (w := .b j) trivial) c
  | .b i, .c j => exact red_of_good' (good_pair (v := .b i) (w := .c j) trivial) c
  | .b i, .d j =>
      rcases eq_or_ne i j with rfl | h
      · exact red_bd_diag i c
      · refine red_of_pair (v' := .a i) (w' := .c j) (good_ac i j).good' c ?_
        have : (X (VarT169.b i) * X (VarT169.d j) - X (VarT169.a i) * X (VarT169.c j) : T169sub)
            = -(γ_169 i j) := by rw [γ_169]; ring
        rw [this]
        exact neg_mem (γ_offdiag_mem_I h)
  | .c i, .a j => exact red_of_good' (good_pair_comm (v := .c i) (w := .a j) trivial) c
  | .c i, .b j => exact red_of_good' (good_pair_comm (v := .c i) (w := .b j) trivial) c
  | .c i, .c j => exact red_of_good' (good_pair (v := .c i) (w := .c j) trivial) c
  | .c i, .d j =>
      rcases le_or_gt i j with h | h
      · exact red_of_good' (good_pair (v := .c i) (w := .d j) h) c
      · exact red_of_pair (v' := .c j) (w' := .d i)
          (good_pair (v := .c j) (w := .d i) (le_of_lt h)) c (β_mem_I i j)
  | .d i, .a j => exact red_of_good' (good_pair_comm (v := .d i) (w := .a j) trivial) c
  | .d i, .b j =>
      rcases eq_or_ne i j with rfl | h
      · rw [pr169_comm]
        exact red_bd_diag i c
      · refine red_of_pair (v' := .a j) (w' := .c i) (good_ac j i).good' c ?_
        have : (X (VarT169.d i) * X (VarT169.b j) - X (VarT169.a j) * X (VarT169.c i) : T169sub)
            = -(γ_169 j i) := by rw [γ_169]; ring
        rw [this]
        exact neg_mem (γ_offdiag_mem_I (Ne.symm h))
  | .d i, .c j =>
      rcases le_or_gt j i with h | h
      · exact red_of_good' (good_pair_comm (v := .d i) (w := .c j) h) c
      · refine red_of_pair (v' := .c i) (w' := .d j)
          (good_pair (v := .c i) (w := .d j) (le_of_lt h)) c ?_
        have : (X (VarT169.d i) * X (VarT169.c j) - X (VarT169.c i) * X (VarT169.d j) : T169sub)
            = -(β_169 i j) := by rw [β_169]; ring
        rw [this]
        exact neg_mem (β_mem_I i j)
  | .d i, .d j => exact red_of_good' (good_pair (v := .d i) (w := .d j) trivial) c

/-! ### From monomials to polynomials -/

theorem f_eq_zero_of_mem_Pker {p : T169sub} (h : p ∈ Pker_169) : f_169 p = 0 := by
  rwa [Pker_169, RingHom.mem_ker] at h

/-- A homogeneous quadratic polynomial is, modulo `I`, supported on canonical monomials. -/
theorem exists_good_sub_mem_I {q : T169sub} (hq : q.IsHomogeneous 2) :
    ∃ z : T169sub, (∀ e ∈ z.support, Good169' e) ∧ q - z ∈ I_169 := by
  classical
  have key : ∀ s : Finset (VarT169 →₀ ℕ), (∀ d ∈ s, d.degree = 2) →
      ∃ z : T169sub, (∀ e ∈ z.support, Good169' e) ∧
        (∑ d ∈ s, monomial d (q.coeff d)) - z ∈ I_169 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨0, by simp, by simp⟩
    | insert a s ha ih =>
        intro hdeg
        obtain ⟨z, hz, hmem⟩ := ih fun d hd => hdeg d (Finset.mem_insert_of_mem hd)
        obtain ⟨v, w, hvw⟩ := R_169.exists_eq_single_add_single_of_degree_eq_two
          (hdeg a (Finset.mem_insert_self _ _))
        have hpr : pr169 v w = a := hvw.symm
        obtain ⟨za, hza, hmema⟩ := exists_good_reduction v w (q.coeff a)
        rw [hpr] at hmema
        refine ⟨za + z, fun e he => ?_, ?_⟩
        · rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
          · exact hza e h
          · exact hz e h
        · rw [Finset.sum_insert ha]
          have hrw : monomial a (q.coeff a) + (∑ d ∈ s, monomial d (q.coeff d)) - (za + z)
              = (monomial a (q.coeff a) - za) + ((∑ d ∈ s, monomial d (q.coeff d)) - z) := by
            ring
          rw [hrw]
          exact Ideal.add_mem _ hmema hmem
  obtain ⟨z, hz, hmem⟩ := key q.support fun d hd => degree_of_mem_support hq hd
  exact ⟨z, hz, by rwa [← q.as_sum] at hmem⟩

theorem C_mul_γ_eq (k : ℚ) :
    C k * γ_169 0 0
      = monomial (pr169 (.a 0) (.c 0)) k - monomial (pr169 (.b 0) (.d 0)) k := by
  simp only [monomial_pr169, γ_169]
  ring

theorem pr_ac_ne_pr_bd :
    pr169 (VarT169.a 0) (VarT169.c 0) ≠ pr169 (VarT169.b 0) (VarT169.d 0) := by
  rw [Ne, pr169_eq_iff]
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp at h

/-- **Kerr's `P₂` computation, in the form the Goldie argument needs**: a quadratic element of
`P` is a rational multiple of `γ₀₀` modulo `I`. -/
theorem exists_sub_smul_γ_mem_I_of_isHomogeneous_two {q : T169sub} (hq : q.IsHomogeneous 2)
    (hf : f_169 q = 0) : ∃ k : ℚ, q - C k * γ_169 0 0 ∈ I_169 := by
  classical
  obtain ⟨z, hz, hmem⟩ := exists_good_sub_mem_I hq
  have hfz : f_169 z = 0 := by
    have h1 : f_169 (q - z) = 0 := f_eq_zero_of_mem_Pker (I_169_le_Pker_169 hmem)
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h1
    exact h1
  set k : ℚ := z.coeff (pr169 (.a 0) (.c 0)) with hk
  set z' : T169sub := z - C k * γ_169 0 0 with hz'def
  have hz'supp : ∀ e ∈ z'.support, Good169' e := by
    intro e he
    by_cases h1 : e ∈ z.support
    · exact hz e h1
    by_cases h2 : e = pr169 (.a 0) (.c 0)
    · exact h2 ▸ (good_ac 0 0).good'
    by_cases h3 : e = pr169 (.b 0) (.d 0)
    · exact h3 ▸ Or.inr rfl
    refine absurd ?_ (MvPolynomial.mem_support_iff.mp he)
    rw [hz'def, C_mul_γ_eq]
    simp [MvPolynomial.notMem_support_iff.mp h1, coeff_monomial, Ne.symm h2, Ne.symm h3]
  have hz'ac : z'.coeff (pr169 (.a 0) (.c 0)) = 0 := by
    rw [hz'def, C_mul_γ_eq]
    simp [coeff_monomial, Ne.symm pr_ac_ne_pr_bd, ← hk]
  have hfz' : f_169 z' = 0 := by
    rw [hz'def, map_sub, map_mul, f_eq_zero_of_mem_Pker (γ_169_mem 0 0), mul_zero, hfz, sub_zero]
  have hz'0 : z' = 0 := by
    refine eq_zero_of_μ_injOn hfz' fun d hd d' hd' hμ => ?_
    refine good'_inj_off (hz'supp d' hd') (hz'supp d hd) ?_ ?_ hμ
    · intro hc
      exact MvPolynomial.mem_support_iff.mp hd' (hc ▸ hz'ac)
    · intro hc
      exact MvPolynomial.mem_support_iff.mp hd (hc ▸ hz'ac)
  refine ⟨k, ?_⟩
  have hzk : z = C k * γ_169 0 0 := by
    have := hz'0
    rw [hz'def, sub_eq_zero] at this
    exact this
  rwa [← hzk]

/-- **`P/I = ℚ·γ`**: every element of `P = ker f` is a rational multiple of `γ₀₀` modulo Kerr's
ideal `I`.  This is what makes `P/I` a minimal ideal of `R_169`. -/
theorem exists_sub_smul_γ_mem_I {p : T169sub} (hp : p ∈ Pker_169) :
    ∃ k : ℚ, p - C k * γ_169 0 0 ∈ I_169 := by
  classical
  have hfp : f_169 p = 0 := f_eq_zero_of_mem_Pker hp
  have hcomp : ∀ n, f_169 (homogeneousComponent n p) = 0 := f_169_homogeneousComponent hfp
  have hother : ∀ n, n ≠ 2 → homogeneousComponent n p ∈ I_169 := by
    intro n hn
    match n, hn with
    | 0, _ =>
        have h0 := hcomp 0
        rw [homogeneousComponent_zero] at h0
        have hfC : f_169 (C (p.coeff 0)) = C (p.coeff 0) := by simp [f_169]
        rw [hfC] at h0
        rw [homogeneousComponent_zero, MvPolynomial.C_eq_zero.mp h0, map_zero]
        exact Ideal.zero_mem _
    | 1, _ =>
        rw [eq_zero_of_isHomogeneous_one (homogeneousComponent_isHomogeneous 1 p) (hcomp 1)]
        exact Ideal.zero_mem _
    | 2, h => exact absurd rfl h
    | (n + 3), _ =>
        refine Ideal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ?_))))
        simp only [Set.mem_iUnion]
        exact ⟨n + 3, by omega, by
          rw [Pker_169, RingHom.mem_ker]; exact hcomp (n + 3),
          homogeneousComponent_isHomogeneous _ p⟩
  obtain ⟨k, hk⟩ := exists_sub_smul_γ_mem_I_of_isHomogeneous_two
    (homogeneousComponent_isHomogeneous 2 p) (hcomp 2)
  refine ⟨k, ?_⟩
  have hsum : p = ∑ n ∈ Finset.range (p.totalDegree + 1), homogeneousComponent n p :=
    (sum_homogeneousComponent p).symm
  by_cases h2 : 2 ∈ Finset.range (p.totalDegree + 1)
  · rw [hsum, ← Finset.add_sum_erase _ _ h2]
    have hrw : homogeneousComponent 2 p + (∑ n ∈ (Finset.range (p.totalDegree + 1)).erase 2,
          homogeneousComponent n p) - C k * γ_169 0 0
        = (homogeneousComponent 2 p - C k * γ_169 0 0)
          + ∑ n ∈ (Finset.range (p.totalDegree + 1)).erase 2, homogeneousComponent n p := by
      ring
    rw [hrw]
    exact Ideal.add_mem _ hk
      (Ideal.sum_mem _ fun n hn => hother n (Finset.ne_of_mem_erase hn))
  · have hlt : p.totalDegree < 2 := by
      rw [Finset.mem_range] at h2
      omega
    have hpI : p ∈ I_169 := by
      rw [hsum]
      refine Ideal.sum_mem _ fun n hn => hother n ?_
      rw [Finset.mem_range] at hn
      omega
    have h2z : homogeneousComponent 2 p = 0 := homogeneousComponent_eq_zero _ p hlt
    rw [h2z, zero_sub] at hk
    have hkI : C k * γ_169 0 0 ∈ I_169 := by
      have := neg_mem hk
      rwa [neg_neg] at this
    exact Ideal.sub_mem _ hpI hkI

end R_169

end DartLean
