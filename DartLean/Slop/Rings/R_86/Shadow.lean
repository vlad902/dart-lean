module

public import DartLean.Slop.Rings.R_86.Involution
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Basis

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # The diagonal shadow of `RING_000086`: `A₀ ∩ ker θ = C` and the span of `X / C`

Continuing `Involution.lean` (Small–Stafford, Israel J. Math. **51** (1985) §3, for Bergman's
ring).  `θ = ab` evaluates `u, v` at diagonal matrices and takes the `(0,0)` entry; it is
multiplicative on `ℚ⟨u, v, t⟩`, kills `C`, and `θ ∘ σ = swap ∘ θ` (`ab_sig`).

* **Normal forms.**  With `e = E₂₂`, `a = E₀₂`, `b = E₂₀`, every `g ∈ A₀` is, modulo `C`, a
  `ℚ`-combination of `nf ⟨n, j⟩ = eʲ a^{n⁺} b^{n⁻}` (`n : ℤ`), since `A₀ / C` is commutative and
  `ba = e - e²` (`A0_le_T`).
* **Independence.**  Composing `θ` with `u₀₀ ↦ X T⁻¹`, `v₀₀ ↦ T` into `ℚ[X][T, T⁻¹]` sends
  `nf ⟨n, j⟩` to `Xʲ (X - X²)^{n⁻} Tⁿ` (`wv`), a linearly independent family (`wv_li`).  Hence
  **`A₀ ∩ ker θ = C`** (`mem_Cid_of_ab_eq_zero`).
* **`X / C` is spanned over `A₀`** by `1`, `τ` and the `σ(nf k)`, `k ∈ Jn` (all indices but those
  of `1` and `a = v`) (`Xsp_le_T0`), and the coefficients of the `σ(nf k)` are detected by `θ`
  (`ab_eq_zero_of_sum`, via `u₁₁ ↦ X T⁻¹`, `v₁₁ ↦ T` over `ℚ[t,x]`).
* Consequences for `C = X c`: `C ⊆ A₀c + A₀τc + ∑ A₀ c nf_k` with coefficients in `ω` when the
  element is in `ω` (`Cid_le_Gsp`, `mem_Gsp_om`), and `C · c nf_k ⊆ C c` (`Cid_mul_cnf`).
-/

namespace R_86.SS

open LaurentPolynomial

/-! ### Normal forms -/

/-- `nf ⟨n, j⟩ = eʲ a^{n⁺} b^{n⁻}`. -/
noncomputable def nf (i : Σ _ : ℤ, ℕ) : M2P :=
  gU 1 1 ^ i.2 * (gU 0 1 ^ i.1.toNat * gU 1 0 ^ (-i.1).toNat)

theorem nf_mem (i : Σ _ : ℤ, ℕ) : nf i ∈ A0 :=
  A0.mul_mem (A0.pow_mem (gU_mem0 1 1) _)
    (A0.mul_mem (A0.pow_mem (gU_mem0 0 1) _) (A0.pow_mem (gU_mem0 1 0) _))

theorem nf_nat (m j : ℕ) : nf ⟨(m : ℤ), j⟩ = gU 1 1 ^ j * gU 0 1 ^ m := by
  simp [nf]

theorem nf_neg (m j : ℕ) : nf ⟨-(m : ℤ), j⟩ = gU 1 1 ^ j * gU 1 0 ^ m := by
  simp [nf]

theorem nf_zero : nf ⟨0, 0⟩ = 1 := by simp [nf]

theorem nf_one : nf ⟨1, 0⟩ = gU 0 1 := by simp [nf]

/-- `span (nf) + C`. -/
noncomputable def T : Submodule ℚ M2P := Submodule.span ℚ (Set.range nf) ⊔ Cid

theorem nf_mem_T (i : Σ _ : ℤ, ℕ) : nf i ∈ T :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_T_of_sub {x y : M2P} (hy : y ∈ T) (h : x - y ∈ Cid) : x ∈ T := by
  have : x = y + (x - y) := by abel
  rw [this]; exact T.add_mem hy (Submodule.mem_sup_right h)

theorem T_le {x : M2P} (hx : x ∈ T) : x ∈ A0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  clear hx
  refine A0.add_mem ?_ (Cid_le hz)
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact nf_mem i
  | zero => exact A0.zero_mem
  | add x y _ _ hx hy => exact A0.add_mem hx hy
  | smul r x _ hx => exact A0.smul_mem hx r

theorem ba_eq : gU 1 0 * gU 0 1 = gU 1 1 - gU 1 1 * gU 1 1 := by
  simp only [gU]; noncomm_ring

theorem Cm_pow {x y : M2P} (hx : x ∈ A0) (hy : y ∈ A0) (j : ℕ) : Cm x (y ^ j) :=
  comm_mem_Cid hx (A0.pow_mem hy j)

/-- Left multiplication of a normal form by a generator other than `E₀₀`. -/
theorem gen_mul_nf (p q : Fin 2) (hpq : (p, q) ≠ (0, 0)) (i : Σ _ : ℤ, ℕ) :
    gU p q * nf i ∈ T := by
  obtain ⟨n, j⟩ := i
  set e := gU 1 1
  set a := gU 0 1
  set b := gU 1 0
  have he : e ∈ A0 := gU_mem0 1 1
  have ha : a ∈ A0 := gU_mem0 0 1
  have hb : b ∈ A0 := gU_mem0 1 0
  have hba : b * a = e - e * e := ba_eq
  have hsplit : ∀ (m : ℕ) (W : M2P), e ^ j * (e - e * e) * W =
      e ^ (j + 1) * W - e ^ (j + 2) * W := by
    intro m W; rw [pow_succ, pow_succ, pow_succ]; noncomm_ring
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · -- `a`
    change a * nf ⟨n, j⟩ ∈ T
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [nf_nat]
      refine mem_T_of_sub (nf_mem_T ⟨((m + 1 : ℕ) : ℤ), j⟩) ?_
      rw [nf_nat]
      have e1 : a * (e ^ j * a ^ m) - e ^ j * a ^ (m + 1) = (a * e ^ j - e ^ j * a) * a ^ m := by
        rw [pow_succ']; noncomm_ring
      rw [e1]; exact Cid_mul_right (A0.pow_mem ha m) (Cm_pow ha he j)
    · rw [nf_neg]
      rcases m with _ | m
      · rw [pow_zero, mul_one]
        refine mem_T_of_sub (nf_mem_T ⟨1, j⟩) ?_
        rw [show nf ⟨1, j⟩ = e ^ j * a by simpa using nf_nat 1 j]
        exact Cm_pow ha he j
      · refine mem_T_of_sub (T.sub_mem (nf_mem_T ⟨-(m : ℤ), j + 1⟩)
          (nf_mem_T ⟨-(m : ℤ), j + 2⟩)) ?_
        rw [nf_neg, nf_neg, ← hsplit m, ← hba]
        have e1 : a * (e ^ j * b ^ (m + 1)) - e ^ j * (b * a) * b ^ m =
            (a * e ^ j - e ^ j * a) * b ^ (m + 1) + e ^ j * (a * b - b * a) * b ^ m := by
          rw [pow_succ']; noncomm_ring
        rw [e1]
        exact Cid.add_mem (Cid_mul_right (A0.pow_mem hb _) (Cm_pow ha he j))
          (Cid_mul_right (A0.pow_mem hb _) (Cid_mul_left (A0.pow_mem he j) Cm_a_b))
  · -- `b`
    change b * nf ⟨n, j⟩ ∈ T
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [nf_nat]
      rcases m with _ | m
      · rw [pow_zero, mul_one]
        refine mem_T_of_sub (nf_mem_T ⟨-1, j⟩) ?_
        rw [show nf ⟨-1, j⟩ = e ^ j * b by simpa using nf_neg 1 j]
        exact Cm_pow hb he j
      · refine mem_T_of_sub (T.sub_mem (nf_mem_T ⟨(m : ℤ), j + 1⟩)
          (nf_mem_T ⟨(m : ℤ), j + 2⟩)) ?_
        rw [nf_nat, nf_nat, ← hsplit m, ← hba]
        have e1 : b * (e ^ j * a ^ (m + 1)) - e ^ j * (b * a) * a ^ m =
            (b * e ^ j - e ^ j * b) * a ^ (m + 1) := by
          rw [pow_succ']; noncomm_ring
        rw [e1]
        exact Cid_mul_right (A0.pow_mem ha _) (Cm_pow hb he j)
    · rw [nf_neg]
      refine mem_T_of_sub (nf_mem_T ⟨-((m + 1 : ℕ) : ℤ), j⟩) ?_
      rw [nf_neg]
      have e1 : b * (e ^ j * b ^ m) - e ^ j * b ^ (m + 1) = (b * e ^ j - e ^ j * b) * b ^ m := by
        rw [pow_succ']; noncomm_ring
      rw [e1]; exact Cid_mul_right (A0.pow_mem hb m) (Cm_pow hb he j)
  · -- `e`
    change e * nf ⟨n, j⟩ ∈ T
    have : e * nf ⟨n, j⟩ = nf ⟨n, j + 1⟩ := by simp only [nf, pow_succ', mul_assoc, e]
    rw [this]; exact nf_mem_T _

theorem gen_mul_T (p q : Fin 2) {x : M2P} (hx : x ∈ T) : gU p q * x ∈ T := by
  have key : ∀ p q : Fin 2, (p, q) ≠ (0, 0) → ∀ x ∈ T, gU p q * x ∈ T := by
    intro p q hpq x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    clear hx
    rw [Matrix.mul_add]
    refine T.add_mem ?_ (Submodule.mem_sup_right (Cid_mul_left (gU_mem0 p q) hz))
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact gen_mul_nf p q hpq i
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact T.add_mem hx hy
    | smul r x _ hx => rw [Matrix.mul_smul]; exact T.smul_mem r hx
  by_cases hpq : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    have e00 : gU 0 0 * x = x + cM * x - gU 1 1 * x := by
      rw [show gU 0 0 = 1 + cM - gU 1 1 by rw [cM_eq]; abel]; noncomm_ring
    rw [e00]
    exact T.sub_mem (T.add_mem hx (Submodule.mem_sup_right
      (by simpa using mem_Cid A0.one_mem (T_le hx)))) (key 1 1 (by decide) x hx)
  · exact key p q hpq x hx

/-- **Normal forms span `A₀` modulo `C`.** -/
theorem A0_le_T {g : M2P} (hg : g ∈ A0) : g ∈ T := by
  have h : ∀ x ∈ T, g * x ∈ T := by
    induction hg using Algebra.adjoin_induction with
    | mem g hg => obtain ⟨⟨p, q⟩, rfl⟩ := hg; exact fun x hx ↦ gen_mul_T p q hx
    | algebraMap r =>
        intro x hx
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
        exact T.smul_mem r hx
    | add g h _ _ hg hh => intro x hx; rw [Matrix.add_mul]; exact T.add_mem (hg x hx) (hh x hx)
    | mul g h _ _ hg hh => intro x hx; rw [Matrix.mul_assoc]; exact hg _ (hh x hx)
  simpa [nf_zero] using h _ (nf_mem_T ⟨0, 0⟩)

/-! ### The shadow `θ` -/

/-- `θ` as a `ℚ`-linear map. -/
noncomputable def abL : M2P →ₗ[ℚ] Poly_86 :=
  dlt.toLinearMap ∘ₗ (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ Poly_86) 0 ∘ₗ
    LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ Fin 2 → Poly_86) 0)

theorem abL_apply (g : M2P) : abL g = ab g := rfl

theorem ab_add (g h : M2P) : ab (g + h) = ab g + ab h := by simp [ab]

theorem ab_sub (g h : M2P) : ab (g - h) = ab g - ab h := by simp [ab]

theorem ab_smul (p : Poly_86) (g : M2P) : ab (p • g) = dlt p * ab g := by simp [ab]

theorem ab_cM : ab cM = 0 := by
  simp [ab, cM, dlt, uM, vM, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem ab_Cid {z : M2P} (hz : z ∈ Cid) : ab z = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [ab_mul' (A.mul_mem (mem_A ha) (mem_A cM_mem0)), ab_mul' (mem_A ha), ab_cM]; ring
  | zero => simp [ab]
  | add x y _ _ hx hy => rw [ab_add, hx, hy, add_zero]
  | smul r x _ hx => rw [← abL_apply, map_smul, abL_apply, hx, smul_zero]

/-- The polynomials in `u₀₀, v₀₀`. -/
noncomputable def S2 : Subalgebra ℚ Poly_86 := Algebra.adjoin ℚ {X u00, X v00}

theorem ab_e : ab (gU 1 1) = X u00 * X v00 := by
  simp [ab, gU, dlt, uM, vM, Matrix.mul_apply, Fin.sum_univ_two]

theorem ab_a : ab (gU 0 1) = X v00 := by simp [ab, gU, dlt, vM]

theorem ab_b : ab (gU 1 0) = X u00 - X u00 * X v00 * X u00 := by
  simp [ab, gU, dlt, uM, vM, Matrix.mul_apply, Fin.sum_univ_two]

theorem ab_e00 : ab (gU 0 0) = 1 - X v00 * X u00 := by
  simp [ab, gU, dlt, uM, vM, Matrix.mul_apply, Fin.sum_univ_two]

theorem ab_mem_S2 {g : M2P} (hg : g ∈ A0) : ab g ∈ S2 := by
  have h1 : X u00 ∈ S2 := Algebra.subset_adjoin (by simp)
  have h2 : X v00 ∈ S2 := Algebra.subset_adjoin (by simp)
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      fin_cases p <;> fin_cases q
      · change ab (gU 0 0) ∈ S2
        rw [ab_e00]; exact S2.sub_mem S2.one_mem (S2.mul_mem h2 h1)
      · change ab (gU 0 1) ∈ S2
        rw [ab_a]; exact h2
      · change ab (gU 1 0) ∈ S2
        rw [ab_b]; exact S2.sub_mem h1 (S2.mul_mem (S2.mul_mem h1 h2) h1)
      · change ab (gU 1 1) ∈ S2
        rw [ab_e]; exact S2.mul_mem h1 h2
  | algebraMap r =>
      simpa [ab, Matrix.algebraMap_eq_diagonal] using S2.algebraMap_mem r
  | add x y _ _ hx hy => rw [ab_add]; exact S2.add_mem hx hy
  | mul x y hxA _ hx hy => rw [ab_mul' (mem_A hxA)]; exact S2.mul_mem hx hy

/-! ### Laurent images and independence -/

/-- `ℚ[X][T, T⁻¹]` over a base `K`. -/
abbrev Lau (K : Type) [CommRing K] : Type := LaurentPolynomial (Polynomial K)

/-- The image family `Xʲ (X - X²)^{n⁻} Tⁿ`. -/
noncomputable def wv (K : Type) [CommRing K] (i : Σ _ : ℤ, ℕ) : Lau K :=
  LaurentPolynomial.C (Polynomial.X ^ i.2 * (Polynomial.X - Polynomial.X ^ 2) ^ (-i.1).toNat) *
    LaurentPolynomial.T i.1

theorem wv_li (K : Type) [CommRing K] [IsDomain K] : LinearIndependent K (wv K) := by
  set f : ∀ _ : ℤ, ℕ → Polynomial K :=
    fun n j ↦ Polynomial.X ^ j * (Polynomial.X - Polynomial.X ^ 2) ^ (-n).toNat with hf
  have hq : (Polynomial.X - Polynomial.X ^ 2 : Polynomial K) ≠ 0 := by
    intro h
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) h
    simp [Polynomial.coeff_X] at this
  have hfi : ∀ n, LinearIndependent K (f n) := by
    intro n
    have h0 : LinearIndependent K (fun j : ℕ ↦ (Polynomial.X ^ j : Polynomial K)) := by
      have := (Polynomial.basisMonomials K).linearIndependent
      simpa [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow] using this
    refine h0.map' (LinearMap.mulRight K ((Polynomial.X - Polynomial.X ^ 2) ^ (-n).toNat)) ?_
    rw [LinearMap.ker_eq_bot]
    exact mul_left_injective₀ (pow_ne_zero _ hq)
  have hsingle := Finsupp.linearIndependent_single (R := K) f hfi
  refine LinearIndependent.of_comp (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap ?_
  convert hsingle using 1
  funext i
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, wv, hf]
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  rfl

theorem wv_zero (K : Type) [CommRing K] : wv K ⟨0, 0⟩ = 1 := by
  simp [wv, LaurentPolynomial.T_zero]

theorem wv_one (K : Type) [CommRing K] : wv K ⟨1, 0⟩ = LaurentPolynomial.T 1 := by
  simp [wv]

/-- The image of a normal form under any `φ` with the three generator values. -/
theorem image_nf {K : Type} [CommRing K] [Algebra ℚ K] (φ : Poly_86 →ₐ[ℚ] Lau K)
    (he : φ (ab (gU 1 1)) = LaurentPolynomial.C Polynomial.X)
    (ha : φ (ab (gU 0 1)) = LaurentPolynomial.T 1)
    (hb : φ (ab (gU 1 0)) = LaurentPolynomial.C (Polynomial.X - Polynomial.X ^ 2) *
      LaurentPolynomial.T (-1)) (i : Σ _ : ℤ, ℕ) :
    φ (ab (nf i)) = wv K i := by
  obtain ⟨n, j⟩ := i
  have hA : ∀ (x : M2P) (k : ℕ), x ∈ A0 → ab (x ^ k) = ab x ^ k := by
    intro x k hx
    induction k with
    | zero => simp [ab]
    | succ k ih => rw [pow_succ, ab_mul' (mem_A (A0.pow_mem hx k)), ih, pow_succ]
  rw [nf, ab_mul' (mem_A (A0.pow_mem (gU_mem0 1 1) _)),
    ab_mul' (mem_A (A0.pow_mem (gU_mem0 0 1) _)), hA _ _ (gU_mem0 1 1),
    hA _ _ (gU_mem0 0 1), hA _ _ (gU_mem0 1 0), map_mul, map_mul, map_pow, map_pow, map_pow,
    he, ha, hb, mul_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, wv, map_mul, map_pow,
    map_pow]
  have hT : LaurentPolynomial.T (((n.toNat : ℕ) : ℤ) * 1) *
      LaurentPolynomial.T (((-n).toNat : ℤ) * -1) = (LaurentPolynomial.T n : Lau K) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    have := Int.toNat_sub_toNat_neg n
    omega
  calc _ = LaurentPolynomial.C Polynomial.X ^ j *
        LaurentPolynomial.C (Polynomial.X - Polynomial.X ^ 2) ^ (-n).toNat *
        (LaurentPolynomial.T ((n.toNat : ℤ) * 1) *
          LaurentPolynomial.T (((-n).toNat : ℤ) * -1)) := by ring
    _ = _ := by rw [hT]

/-- `u₀₀ ↦ X T⁻¹`, `v₀₀ ↦ T`, over `ℚ`. -/
noncomputable def kapB : Poly_86 →ₐ[ℚ] Lau ℚ :=
  aeval fun w ↦ if w = u00 then LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1)
    else if w = v00 then LaurentPolynomial.T 1 else 0

theorem kapB_u : kapB (X u00) = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1) := by
  simp [kapB]

theorem kapB_v : kapB (X v00) = LaurentPolynomial.T 1 := by
  simp [kapB, show v00 ≠ u00 by decide]

theorem kapB_nf (i : Σ _ : ℤ, ℕ) : kapB (ab (nf i)) = wv ℚ i := by
  have h1 : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : Lau ℚ) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  refine image_nf kapB ?_ ?_ ?_ i
  · rw [ab_e, map_mul, kapB_u, kapB_v, mul_assoc, h1, mul_one]
  · rw [ab_a, kapB_v]
  · rw [ab_b, map_sub, map_mul, map_mul, kapB_u, kapB_v, map_sub, sub_mul]
    congr 1
    calc _ = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.C Polynomial.X *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) * LaurentPolynomial.T (-1) := by
          ring
      _ = _ := by rw [h1, map_pow, pow_two]; ring

/-- `A₀ ∩ ker θ = C`. -/
theorem mem_Cid_of_ab_eq_zero {g : M2P} (hg : g ∈ A0) (h : ab g = 0) : g ∈ Cid := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (A0_le_T hg)
  have hy0 : ab y = 0 := by rw [ab_add, ab_Cid hz, add_zero] at h; exact h
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hy
  have hsum : (c.sum fun i a ↦ a • wv ℚ i) = 0 := by
    have := congrArg kapB hy0
    rw [map_zero, ← abL_apply, Finsupp.sum, map_sum, map_sum] at this
    rw [Finsupp.sum, ← this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, abL_apply, kapB_nf]
  have hc : c = 0 := by
    have := (wv_li ℚ)
    rw [linearIndependent_iff] at this
    exact this c (by rw [Finsupp.linearCombination_apply]; exact hsum)
  subst hc
  simpa using hz

end R_86.SS

end DartLean
