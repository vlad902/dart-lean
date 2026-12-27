module

public import DartLean.Slop.Rings.R_169.Def

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-! # Kerr's ideal `I` does not contain `γ₀₀`: the element `γ ∈ R_169` is nonzero

Everything DART records about `RING_000169` past its definition — `PROP_000010` (not reduced),
`PROP_000100` (nonzero socle), and Kerr's own annihilator computation — rests on the single fact
that the distinguished degree-`2` element `γ = π(γ₀₀)` is **nonzero** in `R = T/I`.

Kerr justifies this by his basis lemma ("`P₂` is the free `K`-module with basis
`B = {γᵢⱼ, aᵢbⱼ − aⱼbᵢ, cᵢdⱼ − cⱼdᵢ}`", J. Algebra **61** (1979) 590–592, p. 591), from which
`I ∩ P₂ = span{γᵢⱼ (i ≠ j), αᵢⱼ, βᵢⱼ, γᵢᵢ − γⱼⱼ}` misses `γ₀₀`.  Formalizing the basis lemma
itself is unnecessary: it is enough to exhibit **one linear functional separating `γ₀₀` from
`I`**, and the "diagonal trace"

`Λ(p) = ∑ᵢ coeff_{aᵢcᵢ}(p)`

does it.  `Λ` kills `αᵢⱼ` and `βᵢⱼ` (no `aᵢcⱼ` monomials at all), kills `γᵢⱼ` for `i ≠ j` (its
only monomials are `aᵢcⱼ` and `bᵢdⱼ`, neither diagonal), kills `γᵢᵢ − γⱼⱼ` (both have diagonal
trace `1`), kills everything homogeneous of degree `≠ 2`, and `Λ(γ₀₀) = 1`.

Because `Λ` must also kill *multiples* `q·g` of the generators, the statement carried through the
`Submodule.span_induction` is `∀ q, Λ (q * p) = 0`; this works because every generator of `I` is
homogeneous of degree `≥ 2`, so `Λ (q * g) = constantCoeff q · Λ g` (`lam_mul_of_isHomogeneous`).

**The infinite sum is avoided** by using the truncations `Λ_N(p) = ∑_{i<N} coeff_{aᵢcᵢ}(p)`, each
a finite sum: the only generators whose `Λ_N` depends on `N` are the `γᵢᵢ − γⱼⱼ`, and for those
`Λ_N = 0` as soon as `N > max i j`.  So the induction carries "`Λ_N(q·p) = 0` for all large `N`",
which is enough since `Λ_N(γ₀₀) = 1` for every `N ≥ 1`. -/

/-- The exponent vector of the diagonal degree-`2` monomial `aᵢcᵢ`. -/
noncomputable def diagMon (i : ℕ) : VarT169 →₀ ℕ :=
  Finsupp.single (.a i) 1 + Finsupp.single (.c i) 1

theorem diagMon_apply (k : ℕ) (v : VarT169) :
    diagMon k v = (if VarT169.a k = v then 1 else 0) + (if VarT169.c k = v then 1 else 0) := by
  simp [diagMon, Finsupp.single_apply, eq_comm]

theorem degree_diagMon (k : ℕ) : Finsupp.degree (diagMon k) = 2 := by
  simp [diagMon, map_add, Finsupp.degree_single]

/-- The coefficient of a diagonal monomial in a product `X s * X t` of two variables. -/
theorem coeff_diagMon_X_mul_X (s t : VarT169) (k : ℕ) :
    (X s * X t : T169sub).coeff (diagMon k)
      = if Finsupp.single s 1 + Finsupp.single t 1 = diagMon k then 1 else 0 := by
  rw [X, X, monomial_mul_monomial, coeff_monomial]
  simp [eq_comm]

/-- `Λ_N`, the truncated diagonal trace `p ↦ ∑_{i<N} coeff_{aᵢcᵢ}(p)`. -/
noncomputable def lam (N : ℕ) (p : T169sub) : ℚ :=
  ∑ i ∈ Finset.range N, p.coeff (diagMon i)

theorem lam_add (N : ℕ) (p q : T169sub) : lam N (p + q) = lam N p + lam N q := by
  simp [lam, Finset.sum_add_distrib]

theorem lam_zero (N : ℕ) : lam N (0 : T169sub) = 0 := by simp [lam]

theorem lam_sub (N : ℕ) (p q : T169sub) : lam N (p - q) = lam N p - lam N q := by
  simp [lam, Finset.sum_sub_distrib]

/-- A polynomial homogeneous of degree `≠ 2` has zero diagonal trace. -/
theorem lam_eq_zero_of_isHomogeneous {p : T169sub} {n : ℕ} (hp : p.IsHomogeneous n) (hn : n ≠ 2)
    (N : ℕ) : lam N p = 0 := by
  refine Finset.sum_eq_zero fun i _ => hp.coeff_eq_zero ?_
  rw [degree_diagMon]
  exact fun h => hn h.symm

/-- **The key multiplicativity**: on a polynomial homogeneous of degree `≥ 2`, multiplication by
`q` only rescales the degree-`2` coefficients by `q`'s constant term. -/
theorem coeff_mul_of_isHomogeneous {g : T169sub} {n : ℕ} (hg : g.IsHomogeneous n) (hn : 2 ≤ n)
    (q : T169sub) {d : VarT169 →₀ ℕ} (hd : Finsupp.degree d = 2) :
    (q * g).coeff d = constantCoeff q * g.coeff d := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (0, d) (fun x hx hne => ?_) (fun h => absurd ?_ h)
  · rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h1 | h1
    · exact absurd (Prod.ext h1 (by rw [← hx, h1, zero_add])) hne
    · have hdeg : Finsupp.degree x.1 + Finsupp.degree x.2 = 2 := by
        rw [← map_add, hx, hd]
      have h1' : Finsupp.degree x.1 ≠ 0 := fun h =>
        h1 ((Finsupp.degree_eq_zero_iff _).mp h)
      rw [hg.coeff_eq_zero (by omega), mul_zero]
  · rw [Finset.mem_antidiagonal, zero_add]

/-- `Λ_N (q * g) = constantCoeff q · Λ_N g` for `g` homogeneous of degree `≥ 2`. -/
theorem lam_mul_of_isHomogeneous {g : T169sub} {n : ℕ} (hg : g.IsHomogeneous n) (hn : 2 ≤ n)
    (q : T169sub) (N : ℕ) : lam N (q * g) = constantCoeff q * lam N g := by
  rw [lam, lam, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    coeff_mul_of_isHomogeneous hg hn q (degree_diagMon i)

/-! ### The diagonal trace of the generators -/

theorem add_single_apply (s t v : VarT169) :
    ((Finsupp.single s 1 + Finsupp.single t 1 : VarT169 →₀ ℕ)) v
      = (if s = v then 1 else 0) + (if t = v then 1 else 0) := by
  simp [Finsupp.single_apply, eq_comm]

theorem single_ac_eq_diagMon_iff (i j k : ℕ) :
    (Finsupp.single (VarT169.a i) 1 + Finsupp.single (VarT169.c j) 1 = diagMon k)
      ↔ (i = k ∧ j = k) := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h (VarT169.a i)
    have h2 := DFunLike.congr_fun h (VarT169.c j)
    rw [add_single_apply, diagMon_apply] at h1 h2
    simp only [] at h1 h2
    constructor
    · by_contra hik
      simp [Ne.symm hik] at h1
    · by_contra hjk
      simp [Ne.symm hjk] at h2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem single_bd_ne_diagMon (i j k : ℕ) :
    (Finsupp.single (VarT169.b i) 1 + Finsupp.single (VarT169.d j) 1 ≠ diagMon k) := by
  intro h
  have h1 := DFunLike.congr_fun h (VarT169.b i)
  rw [add_single_apply, diagMon_apply] at h1
  simp at h1

theorem single_ab_ne_diagMon (i j k : ℕ) :
    (Finsupp.single (VarT169.a i) 1 + Finsupp.single (VarT169.b j) 1 ≠ diagMon k) := by
  intro h
  have h1 := DFunLike.congr_fun h (VarT169.b j)
  rw [add_single_apply, diagMon_apply] at h1
  simp at h1

theorem single_cd_ne_diagMon (i j k : ℕ) :
    (Finsupp.single (VarT169.c i) 1 + Finsupp.single (VarT169.d j) 1 ≠ diagMon k) := by
  intro h
  have h1 := DFunLike.congr_fun h (VarT169.d j)
  rw [add_single_apply, diagMon_apply] at h1
  simp at h1

theorem coeff_diagMon_γ (i j k : ℕ) :
    (γ_169 i j).coeff (diagMon k) = if i = k ∧ j = k then 1 else 0 := by
  rw [γ_169, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_diagMon_X_mul_X, coeff_diagMon_X_mul_X,
    ite_eq_right (single_bd_ne_diagMon i j k), sub_zero]
  exact if_congr (single_ac_eq_diagMon_iff i j k) rfl rfl

theorem lam_γ_offdiag {i j : ℕ} (h : i ≠ j) (N : ℕ) : lam N (γ_169 i j) = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [coeff_diagMon_γ, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h rfl

theorem lam_γ_diag (i N : ℕ) : lam N (γ_169 i i) = if i < N then 1 else 0 := by
  rw [lam]
  simp only [coeff_diagMon_γ, and_self]
  rw [Finset.sum_ite_eq (Finset.range N) i (fun _ => (1 : ℚ))]
  simp

theorem lam_α (i j N : ℕ) : lam N (α_169 i j) = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [α_169, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_diagMon_X_mul_X, coeff_diagMon_X_mul_X,
      ite_eq_right (single_ab_ne_diagMon i j k), ite_eq_right (single_ab_ne_diagMon j i k), sub_zero]

theorem lam_β (i j N : ℕ) : lam N (β_169 i j) = 0 :=
  Finset.sum_eq_zero fun k _ => by
    rw [β_169, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_diagMon_X_mul_X, coeff_diagMon_X_mul_X,
      ite_eq_right (single_cd_ne_diagMon i j k), ite_eq_right (single_cd_ne_diagMon j i k), sub_zero]

/-! ### Homogeneity of the degree-`2` generators -/

theorem isHomogeneous_X_mul_X (s t : VarT169) : (X s * X t : T169sub).IsHomogeneous 2 :=
  (isHomogeneous_X ℚ s).mul (isHomogeneous_X ℚ t)

theorem γ_isHomogeneous (i j : ℕ) : (γ_169 i j).IsHomogeneous 2 :=
  (isHomogeneous_X_mul_X _ _).sub (isHomogeneous_X_mul_X _ _)

theorem α_isHomogeneous (i j : ℕ) : (α_169 i j).IsHomogeneous 2 :=
  (isHomogeneous_X_mul_X _ _).sub (isHomogeneous_X_mul_X _ _)

theorem β_isHomogeneous (i j : ℕ) : (β_169 i j).IsHomogeneous 2 :=
  (isHomogeneous_X_mul_X _ _).sub (isHomogeneous_X_mul_X _ _)

/-! ### `γ₀₀ ∉ I` -/

/-- Every element of Kerr's ideal `I` has vanishing diagonal trace `Λ_N`, for all large `N` — and
so does every multiple of it, which is what makes the statement inductive over `Ideal.span`. -/
theorem exists_forall_lam_mul_eq_zero {p : T169sub} (hp : p ∈ I_169) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ q : T169sub, lam N (q * p) = 0 := by
  classical
  rw [I_169] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ((((hx | hx) | hx) | hx) | hx)
      · simp only [Set.mem_iUnion] at hx
        obtain ⟨n, hn, -, hhom⟩ := hx
        exact ⟨0, fun N _ q => by
          rw [lam_mul_of_isHomogeneous hhom (by omega) q N,
            lam_eq_zero_of_isHomogeneous hhom (by omega) N, mul_zero]⟩
      · obtain ⟨i, j, hij, rfl⟩ := hx
        exact ⟨0, fun N _ q => by
          rw [lam_mul_of_isHomogeneous (γ_isHomogeneous i j) le_rfl q N,
            lam_γ_offdiag hij N, mul_zero]⟩
      · obtain ⟨i, j, rfl⟩ := hx
        exact ⟨0, fun N _ q => by
          rw [lam_mul_of_isHomogeneous (α_isHomogeneous i j) le_rfl q N, lam_α i j N, mul_zero]⟩
      · obtain ⟨i, j, rfl⟩ := hx
        exact ⟨0, fun N _ q => by
          rw [lam_mul_of_isHomogeneous (β_isHomogeneous i j) le_rfl q N, lam_β i j N, mul_zero]⟩
      · obtain ⟨i, j, rfl⟩ := hx
        refine ⟨max i j + 1, fun N hN q => ?_⟩
        rw [lam_mul_of_isHomogeneous
          ((γ_isHomogeneous i i).sub (γ_isHomogeneous j j)) le_rfl q N,
          lam_sub, lam_γ_diag, lam_γ_diag, ite_eq_left (by omega), ite_eq_left (by omega)]
        ring
  | zero => exact ⟨0, fun N _ q => by rw [mul_zero, lam_zero]⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨Nx, hNx⟩ := ihx
      obtain ⟨Ny, hNy⟩ := ihy
      refine ⟨max Nx Ny, fun N hN q => ?_⟩
      rw [mul_add, lam_add, hNx N (le_trans (le_max_left _ _) hN) q,
        hNy N (le_trans (le_max_right _ _) hN) q, add_zero]
  | smul a x hx ih =>
      obtain ⟨N₀, hN⟩ := ih
      refine ⟨N₀, fun N hN' q => ?_⟩
      rw [smul_eq_mul, ← mul_assoc]
      exact hN N hN' (q * a)

/-- **`γ₀₀ ∉ I`** — Kerr's construction really does keep a nonzero degree-`2` element. -/
theorem γ_169_notMem_I_169 : γ_169 0 0 ∉ I_169 := by
  intro h
  obtain ⟨N₀, hN⟩ := exists_forall_lam_mul_eq_zero h
  have h1 := hN (max N₀ 1) (le_max_left _ _) 1
  rw [one_mul, lam_γ_diag, ite_eq_left (by omega)] at h1
  exact one_ne_zero h1

/-- **`γ ≠ 0` in `R_169`**, the fact underlying `PROP_000010`, `PROP_000100` and Kerr's
annihilator chain. -/
theorem γ_R169_ne_zero : (γ_R169 : R_169) ≠ 0 := by
  rw [γ_R169, Ne, π_169, Ideal.Quotient.eq_zero_iff_mem]
  exact γ_169_notMem_I_169

end R_169

end DartLean
