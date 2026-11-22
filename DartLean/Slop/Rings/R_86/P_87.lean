module

public import DartLean.Slop.Rings.R_86.Model
public import DartLean.Slop.RingProperties.P_87.Def

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86

/-! # `RING_000086` is not left coherent (`PROP_000087`)

Work in the generic-matrix model `Θ : R_86 ↪ M₂(ℚ[t,u,v])` (`Model.lean`), with
`c = uv - vu = Θ(E₀₀ + E₂₂ - 1)` and `τ = tr v`.

* **2 × 2 identities.**  `vc + cv = τc`, `uc = c ū`, `vc = c v̄` (`x̄ = tr x - x`).  So
  `m_j := τʲ c` lies in `Θ(R)` for all `j` (`m (j+1) = E₀₂ m_j + m_j E₀₂`), and every `g` in the
  algebra `A = ℚ⟨u,v,t⟩` satisfies `g c ∈ c M₂` (`exists_mul_c`).
* **Syzygies.**  For the left ideal `I = R m₀ + R m₁` (`m₁ = τ c`), a syzygy `a m₀ + b m₁ = 0`
  forces `Θa = -τ Θb` (`c` is cancellable: `det c ≠ 0`), so `τ Θ b ∈ Θ(R)`.  Every `m_j` is the
  second coordinate of the syzygy `(-m_{j+1}, m_j)`.
* **Step 3: `τ Θb ∈ A`, `Θb ∈ A` ⟹ `Θb ∈ c M₂`.**  Modulo `c M₂` every `g ∈ A` is its normal
  ordering `N(ab g)` (`sub_N_ab_mem`), where `ab g` is the `(0,0)` entry of `g` at diagonal
  `u, v`, a polynomial in `t, u₀₀, v₀₀` only.  `(v₀₀ + v₁₁)·ab(Θb) = ab(τΘb)` then forces
  `ab(Θb) = 0` (shift `v₁₁ ↦ v₁₁ + 1`).
* **The functional.**  Write `Θℓ = c s`; `ψ(s) := (s at t = 1, u = 0, v = diag(β, 0))₀₀`.  Every
  `g ∈ A` is `λ(t) + u a + v b`, and `ū, v̄` have zero first row at that point, so left
  multiplication by `R` scales `ψ` by rationals (`psi_left_mul`); but `ψ(τʲ) = βʲ`.  A finite
  generating set of the syzygy ideal would bound the degrees: contradiction.
-/

namespace R_86.Coh

/-! ### The commutator `c` and the `2 × 2` identities -/

/-- `c = uv - vu`. -/
noncomputable def cM : M2P := uM * vM - vM * uM

/-- `τ = tr v`. -/
noncomputable def tau : Poly_86 := vM 0 0 + vM 1 1

/-- The adjugate `x̄ = tr(x) - x` of a `2 × 2` matrix. -/
noncomputable def bar (x : M2P) : M2P := (x 0 0 + x 1 1) • (1 : M2P) - x

theorem uM_mul_cM : uM * cM = cM * bar uM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cM, bar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem vM_mul_cM : vM * cM = cM * bar vM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cM, bar, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

theorem vM_cM_add : vM * cM + cM * vM = tau • cM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [cM, tau, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A point where `c` is invertible: `u ↦ e₀₁`, `v ↦ e₁₀`. -/
noncomputable def evc : Poly_86 →+* ℚ :=
  MvPolynomial.eval fun w => if w = some (Sum.inl 0, Sum.inl 1) ∨ w = some (Sum.inl 1, Sum.inr 0)
    then 1 else 0

theorem cM_det_ne_zero : cM.det ≠ 0 := by
  intro h
  have h1 : evc cM.det = -1 := by
    rw [RingHom.map_det, Matrix.det_fin_two]
    simp [cM, evc, uM, vM, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, map_zero] at h1
  norm_num at h1

theorem cM_mul_cancel {x y : M2P} (h : cM * x = cM * y) : x = y := by
  have h1 := congrArg (fun z => cM.adjugate * z) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h1
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ cM_det_ne_zero this

theorem mul_cM_eq_zero {x : M2P} (h : x * cM = 0) : x = 0 := by
  have h1 := congrArg (fun z => z * cM.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.zero_mul] at h1
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left cM_det_ne_zero

/-! ### `c M₂` and left multiplication by `A` -/

/-- `x ∈ c M₂`. -/
def InC (x : M2P) : Prop := ∃ s : M2P, x = cM * s

theorem InC.zero : InC 0 := ⟨0, by simp⟩

theorem InC.add {x y : M2P} (hx : InC x) (hy : InC y) : InC (x + y) := by
  obtain ⟨s, rfl⟩ := hx; obtain ⟨s', rfl⟩ := hy; exact ⟨s + s', by rw [Matrix.mul_add]⟩

theorem InC.neg {x : M2P} (hx : InC x) : InC (-x) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨-s, by rw [Matrix.mul_neg]⟩

theorem InC.sub {x y : M2P} (hx : InC x) (hy : InC y) : InC (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem InC.mul_right {x : M2P} (hx : InC x) (y : M2P) : InC (x * y) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨s * y, by rw [Matrix.mul_assoc]⟩

theorem InC.smul {x : M2P} (hx : InC x) (p : Poly_86) : InC (p • x) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨p • s, by rw [Matrix.mul_smul]⟩

theorem InC.qsmul {x : M2P} (hx : InC x) (q : ℚ) : InC (q • x) := by
  obtain ⟨s, rfl⟩ := hx; exact ⟨q • s, by rw [Matrix.mul_smul]⟩

/-- Every `g ∈ A` satisfies `g c = c g'`. -/
theorem exists_mul_c {g : M2P} (hg : g ∈ A) : ∃ g' : M2P, g * cM = cM * g' := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨_, uM_mul_cM⟩
      · exact ⟨_, vM_mul_cM⟩
      · exact ⟨tv • 1, by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]⟩
  | algebraMap r => exact ⟨algebraMap ℚ M2P r, Algebra.commutes r cM⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Matrix.add_mul, ha, hb, Matrix.mul_add]⟩
  | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]⟩

theorem InC.mul_left {x : M2P} (hx : InC x) {g : M2P} (hg : g ∈ A) : InC (g * x) := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨g', hg'⟩ := exists_mul_c hg
  exact ⟨g' * s, by rw [← Matrix.mul_assoc, hg', Matrix.mul_assoc]⟩

/-! ### The elements `m_j = τʲ c` of `R_86` -/

/-- `m₀ = E₀₀ + E₂₂ - 1`, with `Θ m₀ = c`. -/
noncomputable def mm : ℕ → R_86
  | 0 => eE 0 0 + eE 1 1 - 1
  | j + 1 => eE 0 1 * mm j + mm j * eE 0 1

theorem Theta_mm (j : ℕ) : Theta (mm j) = tau ^ j • cM := by
  induction j with
  | zero =>
      simp only [mm, map_sub, map_add, map_one, Theta_eE, pow_zero, one_smul, cM]
      simp only [gU]
      noncomm_ring
  | succ j ih =>
      rw [mm, map_add, map_mul, map_mul, ih, Theta_eE]
      simp only [gU]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, vM_cM_add, smul_smul, pow_succ]

/-! ### Step 3: the normal ordering modulo `c M₂` -/

/-- The variable `u₀₀`. -/
abbrev u00 : Var_86 := some (Sum.inl 0, Sum.inl 0)
/-- The variable `v₀₀`. -/
abbrev v00 : Var_86 := some (Sum.inl 0, Sum.inr 0)
/-- The variable `v₁₁`. -/
abbrev v11 : Var_86 := some (Sum.inl 1, Sum.inr 1)

/-- The normally ordered word `tᵃ uᵇ vᶜ` attached to a monomial. -/
noncomputable def wd (m : Var_86 →₀ ℕ) : M2P :=
  tv ^ (m none) • (uM ^ (m u00) * vM ^ (m v00))

/-- The normal ordering `N : ℚ[t, x] → M₂`. -/
noncomputable def N : Poly_86 →ₗ[ℚ] M2P := (basisMonomials Var_86 ℚ).constr ℚ wd

theorem N_monomial (m : Var_86 →₀ ℕ) (q : ℚ) : N (monomial m q) = q • wd m := by
  have : monomial m q = q • (basisMonomials Var_86 ℚ m) := by
    simp [coe_basisMonomials, smul_monomial]
  rw [this, map_smul, N, Module.Basis.constr_basis]

theorem wd_mem (m : Var_86 →₀ ℕ) : wd m ∈ A := by
  have h : tv ^ (m none) • (uM ^ (m u00) * vM ^ (m v00)) =
      (tv • (1 : M2P)) ^ (m none) * (uM ^ (m u00) * vM ^ (m v00)) := by
    rw [smul_pow, one_pow, smul_mul_assoc, one_mul]
  rw [wd, h]
  exact A.mul_mem (A.pow_mem tv1_mem _) (A.mul_mem (A.pow_mem uM_mem _) (A.pow_mem vM_mem _))

theorem N_mem (p : Poly_86) : N p ∈ A := by
  induction p using MvPolynomial.induction_on' with
  | monomial m q => rw [N_monomial]; exact A.smul_mem (wd_mem m) q
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq

theorem comm1 (b : ℕ) : InC (vM * uM ^ b - uM ^ b * vM) := by
  induction b with
  | zero => simpa using InC.zero
  | succ b ih =>
      have e : vM * uM ^ (b + 1) - uM ^ (b + 1) * vM =
          (vM * uM ^ b - uM ^ b * vM) * uM + uM ^ b * (vM * uM - uM * vM) := by
        rw [pow_succ]; noncomm_ring
      rw [e]
      refine (ih.mul_right _).add (InC.mul_left ?_ (A.pow_mem uM_mem _))
      exact ⟨-1, by rw [cM]; noncomm_ring⟩

theorem comm_pow (a b : ℕ) : InC (vM ^ a * uM ^ b - uM ^ b * vM ^ a) := by
  induction a with
  | zero => simpa using InC.zero
  | succ a ih =>
      have e : vM ^ (a + 1) * uM ^ b - uM ^ b * vM ^ (a + 1) =
          vM * (vM ^ a * uM ^ b - uM ^ b * vM ^ a) + (vM * uM ^ b - uM ^ b * vM) * vM ^ a := by
        rw [pow_succ']; noncomm_ring
      rw [e]
      exact (ih.mul_left vM_mem).add ((comm1 b).mul_right _)

theorem wd_mul (m n : Var_86 →₀ ℕ) : InC (wd m * wd n - wd (m + n)) := by
  have e : wd m * wd n - wd (m + n) = tv ^ (m none + n none) •
      (uM ^ (m u00) * (vM ^ (m v00) * uM ^ (n u00) - uM ^ (n u00) * vM ^ (m v00)) *
        vM ^ (n v00)) := by
    simp only [wd, Finsupp.add_apply, pow_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (tv ^ n none), ← smul_sub]
    congr 1
    noncomm_ring
  rw [e]
  exact (((comm_pow _ _).mul_left (A.pow_mem uM_mem _)).mul_right _).smul _

theorem N_mul (p q : Poly_86) : InC (N p * N q - N (p * q)) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | monomial n b =>
          rw [monomial_mul_monomial, N_monomial, N_monomial, N_monomial, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, ← smul_sub]
          exact (wd_mul m n).qsmul _
      | add q q' hq hq' =>
          have e : N (monomial m a) * N (q + q') - N (monomial m a * (q + q')) =
              (N (monomial m a) * N q - N (monomial m a * q)) +
                (N (monomial m a) * N q' - N (monomial m a * q')) := by
            rw [mul_add, map_add, map_add, Matrix.mul_add]; abel
          rw [e]; exact hq.add hq'
  | add p p' hp hp' =>
      have e : N (p + p') * N q - N ((p + p') * q) =
          (N p * N q - N (p * q)) + (N p' * N q - N (p' * q)) := by
        rw [add_mul, map_add, map_add, Matrix.add_mul]; abel
      rw [e]; exact hp.add hp'

/-- The diagonalizing substitution: `u, v ↦ diag(u₀₀, u₁₁), diag(v₀₀, v₁₁)`. -/
noncomputable def dlt : Poly_86 →ₐ[ℚ] Poly_86 :=
  aeval fun w => match w with
    | some (Sum.inl a, Sum.inl b) => if a = b then X (some (Sum.inl a, Sum.inl b)) else 0
    | some (Sum.inl a, Sum.inr b) => if a = b then X (some (Sum.inl a, Sum.inr b)) else 0
    | some (Sum.inr a, b) => X (some (Sum.inr a, b))
    | none => X none

theorem dlt_offdiag {g : M2P} (hg : g ∈ A) : dlt (g 0 1) = 0 ∧ dlt (g 1 0) = 0 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · simp [dlt, uM]
      · simp [dlt, vM]
      · simp
  | algebraMap r => simp [Matrix.algebraMap_eq_diagonal]
  | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  | mul x y _ _ hx hy =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2]

/-- The commutative image `ab g = dlt (g₀₀)`. -/
noncomputable def ab (g : M2P) : Poly_86 := dlt (g 0 0)

theorem ab_mul (g h : M2P) : ab (g * h) = ab g * ab h + dlt (g 0 1) * dlt (h 1 0) := by
  simp [ab, Matrix.mul_apply, Fin.sum_univ_two]

theorem ab_mul' {g h : M2P} (hg : g ∈ A) : ab (g * h) = ab g * ab h := by
  rw [ab_mul, (dlt_offdiag hg).1, zero_mul, add_zero]

/-- The polynomials in `t, u₀₀, v₀₀`. -/
noncomputable def S3 : Subalgebra ℚ Poly_86 := Algebra.adjoin ℚ {X none, X u00, X v00}

theorem ab_mem {g : M2P} (hg : g ∈ A) : ab g ∈ S3 := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact Algebra.subset_adjoin (by simp [ab, dlt, uM])
      · exact Algebra.subset_adjoin (by simp [ab, dlt, vM])
      · exact Algebra.subset_adjoin (by simp [ab, dlt, tv])
  | algebraMap r =>
      simpa [ab, Matrix.algebraMap_eq_diagonal] using S3.algebraMap_mem r
  | add x y _ _ hx hy => simpa [ab] using S3.add_mem hx hy
  | mul x y hxA _ hx hy => rw [ab_mul' hxA]; exact S3.mul_mem hx hy

theorem ab_uM : ab uM = X u00 := by simp [ab, dlt, uM]
theorem ab_vM : ab vM = X v00 := by simp [ab, dlt, vM]

/-- **Modulo `c M₂`, every `g ∈ A` equals its normal ordering.** -/
theorem sub_N_ab_mem {g : M2P} (hg : g ∈ A) : InC (g - N (ab g)) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [ab_uM, X, N_monomial, one_smul]
        simpa [wd] using InC.zero
      · rw [ab_vM, X, N_monomial, one_smul]
        simpa [wd] using InC.zero
      · have : ab (tv • (1 : M2P)) = X none := by simp [ab, dlt, tv]
        rw [this, X, N_monomial, one_smul]
        simpa [wd] using InC.zero
  | algebraMap r =>
      have : ab (algebraMap ℚ M2P r) = monomial 0 r := by
        simp [ab, Matrix.algebraMap_eq_diagonal, MvPolynomial.algebraMap_eq]
      rw [this, N_monomial]
      simpa [wd, Algebra.algebraMap_eq_smul_one] using InC.zero
  | add x y _ _ hx hy =>
      have e : x + y - N (ab (x + y)) = (x - N (ab x)) + (y - N (ab y)) := by
        simp only [ab, Matrix.add_apply, map_add]; abel
      rw [e]; exact hx.add hy
  | mul x y hxA hyA hx hy =>
      have e : x * y - N (ab (x * y)) = (x - N (ab x)) * y + N (ab x) * (y - N (ab y)) +
          (N (ab x) * N (ab y) - N (ab x * ab y)) := by
        rw [ab_mul' hxA]; noncomm_ring
      rw [e]
      exact ((hx.mul_right y).add (hy.mul_left (N_mem _))).add (N_mul _ _)

/-- The shift `v₁₁ ↦ v₁₁ + 1`. -/
noncomputable def shift : Poly_86 →ₐ[ℚ] Poly_86 :=
  aeval fun w => if w = v11 then X w + 1 else X w

theorem shift_S3 {p : Poly_86} (hp : p ∈ S3) : shift p = p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl <;> simp [shift]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- **Step 3.** -/
theorem InC_of_tau {b : M2P} (hb : b ∈ A) {b' : M2P} (hb' : b' ∈ A) (h : tau • b = b') :
    InC b := by
  have hab : (X v00 + X v11) * ab b = ab b' := by
    rw [← h]
    simp [ab, tau, dlt, vM]
  have h1 := congrArg shift hab
  rw [map_mul, shift_S3 (ab_mem hb), shift_S3 (ab_mem hb')] at h1
  have h2 : shift (X v00 + X v11) = X v00 + X v11 + 1 := by simp [shift, add_assoc]
  rw [h2, ← hab, add_mul, add_eq_left] at h1
  rw [one_mul] at h1
  have := sub_N_ab_mem hb
  rwa [h1, map_zero, sub_zero] at this

/-! ### The functional `ψ` -/

/-- The point `t ↦ 1`, `u ↦ 0`, `v ↦ diag(β, 0)`, into `ℚ[β]`. -/
noncomputable def ev : Poly_86 →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun w => if w = v00 then Polynomial.X else if w = none then 1 else 0

/-- `ψ(s) = (s at the point)₀₀`. -/
noncomputable def psi (s : M2P) : Polynomial ℚ := ev (s 0 0)

/-- The polynomials in `t`. -/
noncomputable def T1 : Subalgebra ℚ Poly_86 := Algebra.adjoin ℚ {tv}

theorem T1_smul_one_mem {l : Poly_86} (hl : l ∈ T1) : l • (1 : M2P) ∈ A := by
  induction hl using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact tv1_mem
  | algebraMap r =>
      rw [algebraMap_smul]
      exact (Algebra.algebraMap_eq_smul_one (A := M2P) r) ▸ A.algebraMap_mem r
  | add x y _ _ hx hy => rw [add_smul]; exact A.add_mem hx hy
  | mul x y _ _ hx hy =>
      have := A.mul_mem hx hy
      rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul] at this

theorem ev_T1 {l : Poly_86} (hl : l ∈ T1) : ∃ q : ℚ, ev l = Polynomial.C q := by
  induction hl using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact ⟨1, by simp [ev, tv]⟩
  | algebraMap r => exact ⟨r, by simp [ev, MvPolynomial.algebraMap_eq]⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
  | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a * b, by rw [map_mul, ha, hb, map_mul]⟩

/-- Every `g ∈ A` is `λ(t) + u a + v b`. -/
theorem decomp {g : M2P} (hg : g ∈ A) :
    ∃ l ∈ T1, ∃ a ∈ A, ∃ b ∈ A, g = l • (1 : M2P) + uM * a + vM * b := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, T1.zero_mem, 1, A.one_mem, 0, A.zero_mem, by simp⟩
      · exact ⟨0, T1.zero_mem, 0, A.zero_mem, 1, A.one_mem, by simp⟩
      · exact ⟨tv, Algebra.subset_adjoin rfl, 0, A.zero_mem, 0, A.zero_mem, by simp⟩
  | algebraMap r =>
      exact ⟨algebraMap ℚ Poly_86 r, T1.algebraMap_mem r, 0, A.zero_mem, 0, A.zero_mem, by
        rw [algebraMap_smul, Algebra.algebraMap_eq_smul_one]; simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨l, hl, a, ha, b, hb, rfl⟩ := hx
      obtain ⟨l', hl', a', ha', b', hb', rfl⟩ := hy
      refine ⟨l + l', T1.add_mem hl hl', a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', ?_⟩
      rw [add_smul, Matrix.mul_add, Matrix.mul_add]; abel
  | mul x y _ hyA hx hy =>
      obtain ⟨l, hl, a, ha, b, hb, rfl⟩ := hx
      obtain ⟨l', hl', a', ha', b', hb', hy'⟩ := hy
      have hl1 := T1_smul_one_mem hl
      refine ⟨l * l', T1.mul_mem hl hl', a * y + (l • (1 : M2P)) * a',
        A.add_mem (A.mul_mem ha hyA) (A.mul_mem hl1 ha'),
        b * y + (l • (1 : M2P)) * b', A.add_mem (A.mul_mem hb hyA) (A.mul_mem hl1 hb'), ?_⟩
      rw [hy']
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.mul_assoc, smul_add, mul_comm l' l]
      abel

theorem psi_bar_mul (x M : M2P) (h0 : ev (bar x 0 0) = 0) (h1 : ev (bar x 0 1) = 0) :
    psi (bar x * M) = 0 := by
  simp [psi, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

theorem ev_bar_uM : ev (bar uM 0 0) = 0 ∧ ev (bar uM 0 1) = 0 := by
  constructor <;> simp [bar, uM, ev]

theorem ev_bar_vM : ev (bar vM 0 0) = 0 ∧ ev (bar vM 0 1) = 0 := by
  constructor <;> simp [bar, vM, ev]

/-- **Left multiplication scales `ψ` by a rational.** -/
theorem psi_left_mul {g : M2P} (hg : g ∈ A) (s : M2P) :
    ∃ q : ℚ, ∃ s' : M2P, g * (cM * s) = cM * s' ∧ psi s' = Polynomial.C q * psi s := by
  obtain ⟨l, hl, a, ha, b, hb, rfl⟩ := decomp hg
  obtain ⟨a', ha'⟩ := exists_mul_c ha
  obtain ⟨b', hb'⟩ := exists_mul_c hb
  obtain ⟨q, hq⟩ := ev_T1 hl
  refine ⟨q, l • s + bar uM * (a' * s) + bar vM * (b' * s), ?_, ?_⟩
  · have e1 : uM * a * (cM * s) = cM * (bar uM * (a' * s)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, ha', Matrix.mul_assoc, ← Matrix.mul_assoc uM,
        uM_mul_cM, Matrix.mul_assoc]
    have e2 : vM * b * (cM * s) = cM * (bar vM * (b' * s)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, hb', Matrix.mul_assoc, ← Matrix.mul_assoc vM,
        vM_mul_cM, Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.add_mul, e1, e2, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_smul]
  · have e1 := psi_bar_mul uM (a' * s) ev_bar_uM.1 ev_bar_uM.2
    have e2 := psi_bar_mul vM (b' * s) ev_bar_vM.1 ev_bar_vM.2
    simp only [psi, Matrix.add_apply, map_add] at e1 e2 ⊢
    rw [e1, e2, Matrix.smul_apply, smul_eq_mul, map_mul, hq]
    ring

theorem psi_tau_pow (j : ℕ) : psi (tau ^ j • (1 : M2P)) = Polynomial.X ^ j := by
  simp [psi, tau, vM, ev]

end R_86.Coh

open R_86.Coh in
/-- **`PROP_000087` (coherence) fails on the left for `RING_000086`.**  The left ideal
`R m₀ + R m₁` (`Θ m₀ = c = uv - vu`, `Θ m₁ = (tr v) c`) is finitely generated, but its module of
syzygies is not: its second-coordinate projection contains every `m_j` (`Θ m_j = (tr v)ʲ c`), and
the functional `ψ` takes the values `βʲ` on them while a finite generating set would confine all
values of `ψ` to a finite-dimensional space. -/
@[dart_ring_property]
theorem not_P_87_left_R_86 : ¬ P_87.left R_86 := by
  intro hcoh
  have := R_86_isDomain
  set c0 := mm 0 with hc0
  set c1 := mm 1 with hc1
  set I : Ideal R_86 := Submodule.span R_86 {c0, c1} with hI
  have hIfg : I.FG := Submodule.fg_span (Set.toFinite _)
  have hfp := hcoh I hIfg
  set f0 : (Fin 2 → R_86) →ₗ[R_86] R_86 :=
    (LinearMap.proj 0 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight c0 +
      (LinearMap.proj 1 : (Fin 2 → R_86) →ₗ[R_86] R_86).smulRight c1 with hf0
  have hf0_apply : ∀ a, f0 a = a 0 * c0 + a 1 * c1 := fun a => rfl
  have hmem : ∀ a, f0 a ∈ I := fun a =>
    Submodule.mem_span_pair.mpr ⟨a 0, a 1, by rw [hf0_apply]; rfl⟩
  set f : (Fin 2 → R_86) →ₗ[R_86] ↥I := f0.codRestrict I hmem with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨![a, b], Subtype.ext (by simp [hf, hf0_apply, smul_eq_mul])⟩
  have hker : (LinearMap.ker f).FG := Module.FinitePresentation.fg_ker f hsurj
  set K' : Submodule R_86 R_86 :=
    (LinearMap.ker f).map (LinearMap.proj 1 : (Fin 2 → R_86) →ₗ[R_86] R_86) with hK'
  have hK'fg : K'.FG := hker.map _
  -- every `m_j` is in `K'`
  have hmK : ∀ j, mm j ∈ K' := by
    intro j
    refine ⟨![-mm (j + 1), mm j], ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf]
    apply Subtype.ext
    rw [LinearMap.codRestrict_apply, ZeroMemClass.coe_zero, hf0_apply]
    apply Theta_injective
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
      map_neg, map_zero, hc0, hc1, Theta_mm, pow_zero, one_smul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    rw [one_mul, mul_comm tau, neg_add_cancel]
  -- every element of `K'` is in `c M₂`
  have hK'C : ∀ b ∈ K', InC (Theta b) := by
    rintro b ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hf] at ha
    have ha0 : f0 a = 0 := congrArg Subtype.val ha
    rw [hf0_apply] at ha0
    have h1 := congrArg Theta ha0
    rw [map_add, map_mul, map_mul, map_zero, hc0, hc1, Theta_mm, Theta_mm, pow_zero, one_smul,
      pow_one, Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.add_mul] at h1
    have h2 := mul_cM_eq_zero h1
    refine InC_of_tau (b' := Theta (-(a 0))) (Theta_mem _) (Theta_mem _) ?_
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact h2
  -- a finite generating set bounds the degrees of `ψ`
  obtain ⟨S, hS⟩ := hK'fg
  classical
  have hsC : ∀ ℓ : R_86, ∃ s : M2P, ℓ ∈ K' → Theta ℓ = cM * s := fun ℓ => by
    by_cases h : ℓ ∈ K'
    · obtain ⟨s, hs⟩ := hK'C ℓ h; exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose sf hsf using hsC
  set D := S.sup fun ℓ => (psi (sf ℓ)).natDegree with hD
  have hm : mm (D + 1) ∈ Submodule.span R_86 (S : Set R_86) := by rw [hS]; exact hmK _
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp hm
  have hterm : ∀ ℓ ∈ S, ∃ q : ℚ, ∃ s' : M2P, Theta (g ℓ • ℓ) = cM * s' ∧
      psi s' = Polynomial.C q * psi (sf ℓ) := by
    intro ℓ hℓ
    have hℓK : ℓ ∈ K' := hS ▸ Submodule.subset_span hℓ
    rw [smul_eq_mul, map_mul, hsf ℓ hℓK]
    exact psi_left_mul (Theta_mem _) _
  choose! qf s'f hs'f using hterm
  have hsum : Theta (mm (D + 1)) = cM * ∑ ℓ ∈ S, s'f ℓ := by
    rw [← hg, map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun ℓ hℓ => (hs'f ℓ hℓ).1
  rw [Theta_mm, ← Matrix.mul_one cM, ← Matrix.mul_smul, Matrix.mul_one] at hsum
  have heq := cM_mul_cancel hsum
  have hpsi := congrArg psi heq
  rw [psi_tau_pow] at hpsi
  have hpsi2 : psi (∑ ℓ ∈ S, s'f ℓ) = ∑ ℓ ∈ S, Polynomial.C (qf ℓ) * psi (sf ℓ) := by
    simp only [psi, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun ℓ hℓ => (hs'f ℓ hℓ).2
  rw [hpsi2] at hpsi
  have hdeg : (∑ ℓ ∈ S, Polynomial.C (qf ℓ) * psi (sf ℓ)).natDegree ≤ D :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (Finset.le_sup (f := fun ℓ =>
        (psi (sf ℓ)).natDegree) hℓ)
  rw [← hpsi, Polynomial.natDegree_X_pow] at hdeg
  omega

end DartLean
