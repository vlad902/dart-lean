module

public import DartLean.Slop.Rings.R_86.P_87

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # The coefficient involution and the twisted span for `RING_000086`

Small–Stafford, *Homological properties of generic matrix rings*, Israel J. Math. **51** (1985),
§3, adapted to Bergman's ring.  In the generic-matrix model `Θ : R_86 ↪ M₂(ℚ[t,u,v])`
(`Model.lean`), let `A₀ = ℚ⟨E₀₀, E₀₂, E₂₀, E₂₂⟩` (the images `gU p q`), `c = uv - vu` and
`C = A₀ c A₀`.

* `σ` (`sig`) applies entrywise the coefficient involution `u₀₀ ↔ u₁₁`, `u₀₁ ↦ -u₀₁`, … (same
  for `v`), so `σ u = adj u`, `σ v = adj v`, `σ c = c`, `σ² = 1`, and `c g = σ(g) c` for every
  `g ∈ ℚ⟨u, v, t⟩` (`cM_mul_eq`).
* Each generator satisfies `σ(E_pq) = λ + ε E_p'q'` with `λ` a scalar and `ε = ±1`
  (`sig_gU`); `E² = E` makes the generators commute modulo `C` (`comm_mem_Cid`).
* `X = span σ(A₀) A₀` is stable under left multiplication by `A₀`
  (`mul_mem_X`); consequently `C = X c = c X`, `σ(X) = X`, and `σ(A₀)`, `A₀` commute modulo `C`.
* `ω` is the ideal of `A₀` spanned by the nonempty words; `1 + c = E₀₀ + E₂₂ ∈ ω`.
-/

namespace R_86.SS

/-- The coefficient involution on the indeterminates. -/
noncomputable def psiV : Var_86 → Poly_86
  | none => X none
  | some (Sum.inl a, Sum.inl b) =>
      if a = b then X (some (Sum.inl (1 - a), Sum.inl (1 - b))) else -X (some (Sum.inl a, Sum.inl b))
  | some (Sum.inl a, Sum.inr b) =>
      if a = b then X (some (Sum.inl (1 - a), Sum.inr (1 - b))) else -X (some (Sum.inl a, Sum.inr b))
  | some (Sum.inr a, b) => X (some (Sum.inr a, b))

/-- `ψ : ℚ[t,x] → ℚ[t,x]`. -/
noncomputable def psi : Poly_86 →ₐ[ℚ] Poly_86 := aeval psiV

/-- `σ`, the entrywise application of `ψ`. -/
noncomputable def sig : M2P →ₐ[ℚ] M2P := psi.mapMatrix

theorem psi_psi (p : Poly_86) : psi (psi p) = p := by
  have h : psi.comp psi = AlgHom.id ℚ Poly_86 := by
    apply MvPolynomial.algHom_ext
    intro w
    rcases w with _ | ⟨a | a, b | b⟩
    · simp [psi, psiV]
    · fin_cases a <;> fin_cases b <;> simp [psi, psiV]
    · fin_cases a <;> fin_cases b <;> simp [psi, psiV]
    · simp [psi, psiV]
    · simp [psi, psiV]
  exact AlgHom.congr_fun h p

theorem sig_sig (x : M2P) : sig (sig x) = x := by
  ext i j; simp [sig, psi_psi]

theorem psi_tv : psi tv = tv := by simp [psi, psiV, tv]

theorem sig_smul (p : Poly_86) (x : M2P) : sig (p • x) = psi p • sig x := by
  ext i j; simp [sig]

theorem sig_tv_smul (x : M2P) : sig (tv • x) = tv • sig x := by rw [sig_smul, psi_tv]

theorem cM_mul_uM : cM * uM = sig uM * cM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [sig, psi, psiV, cM, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem cM_mul_vM : cM * vM = sig vM * cM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [sig, psi, psiV, cM, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem sig_cM : sig cM = cM := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [sig, psi, psiV, cM, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **(F1)** `c g = σ(g) c` on the generic algebra. -/
theorem cM_mul_eq {g : M2P} (hg : g ∈ A) : cM * g = sig g * cM := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact cM_mul_uM
      · exact cM_mul_vM
      · rw [sig_tv_smul, map_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul]
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r cM).symm
  | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy, map_add, Matrix.add_mul]
  | mul x y _ _ hx hy => rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, map_mul,
      Matrix.mul_assoc]

/-- `g c = c σ(g)` on the generic algebra. -/
theorem mul_cM_eq {g : M2P} (hg : g ∈ A) : g * cM = cM * sig g := by
  have h := congrArg sig (cM_mul_eq hg)
  rwa [map_mul, map_mul, sig_cM, sig_sig, eq_comm] at h

/-! ### `A₀`, `C` and `ω` -/

/-- `A₀ = ℚ⟨E₀₀, E₀₂, E₂₀, E₂₂⟩ ⊆ M₂`. -/
noncomputable def A0 : Subalgebra ℚ M2P :=
  Algebra.adjoin ℚ (Set.range fun pq : Fin 2 × Fin 2 => gU pq.1 pq.2)

theorem gU_mem0 (p q : Fin 2) : gU p q ∈ A0 := Algebra.subset_adjoin ⟨(p, q), rfl⟩

theorem A0_le_A : A0 ≤ A := Algebra.adjoin_le (by rintro _ ⟨⟨p, q⟩, rfl⟩; exact gU_mem p q)

theorem mem_A {g : M2P} (hg : g ∈ A0) : g ∈ A := A0_le_A hg

theorem cM_eq : cM = gU 0 0 + gU 1 1 - 1 := by simp only [cM, gU]; noncomm_ring

theorem cM_mem0 : cM ∈ A0 := by
  rw [cM_eq]; exact A0.sub_mem (A0.add_mem (gU_mem0 0 0) (gU_mem0 1 1)) A0.one_mem

theorem gU_idem (i k : Fin 2) : gU i 0 * gU 0 k + gU i 1 * gU 1 k = gU i k := by
  fin_cases i <;> fin_cases k <;> simp only [gU] <;> noncomm_ring

/-- `C = A₀ c A₀`. -/
noncomputable def Cid : Submodule ℚ M2P :=
  Submodule.span ℚ {z | ∃ a ∈ A0, ∃ b ∈ A0, z = a * cM * b}

theorem mem_Cid {a b : M2P} (ha : a ∈ A0) (hb : b ∈ A0) : a * cM * b ∈ Cid :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem cM_mem_Cid : cM ∈ Cid := by
  simpa using mem_Cid A0.one_mem A0.one_mem

theorem Cid_le {z : M2P} (hz : z ∈ Cid) : z ∈ A0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact A0.mul_mem (A0.mul_mem ha cM_mem0) hb
  | zero => exact A0.zero_mem
  | add x y _ _ hx hy => exact A0.add_mem hx hy
  | smul r x _ hx => exact A0.smul_mem hx r

theorem Cid_mul_left {g z : M2P} (hg : g ∈ A0) (hz : z ∈ Cid) : g * z ∈ Cid := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      simpa only [Matrix.mul_assoc] using mem_Cid (A0.mul_mem hg ha) hb
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [Matrix.mul_smul]; exact Cid.smul_mem r hx

theorem Cid_mul_right {g z : M2P} (hg : g ∈ A0) (hz : z ∈ Cid) : z * g ∈ Cid := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      simpa only [Matrix.mul_assoc] using mem_Cid ha (A0.mul_mem hb hg)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Cid.smul_mem r hx

/-- `ω`, the ideal of `A₀` spanned by the nonempty generator words. -/
noncomputable def om : Submodule ℚ M2P :=
  Submodule.span ℚ {z | ∃ a ∈ A0, ∃ b ∈ A0, ∃ p q : Fin 2, z = a * gU p q * b}

theorem gU_mem_om (p q : Fin 2) : gU p q ∈ om :=
  Submodule.subset_span ⟨1, A0.one_mem, 1, A0.one_mem, p, q, by simp⟩

theorem om_le {z : M2P} (hz : z ∈ om) : z ∈ A0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, p, q, rfl⟩ := hx
      exact A0.mul_mem (A0.mul_mem ha (gU_mem0 p q)) hb
  | zero => exact A0.zero_mem
  | add x y _ _ hx hy => exact A0.add_mem hx hy
  | smul r x _ hx => exact A0.smul_mem hx r

theorem om_mul_left {g z : M2P} (hg : g ∈ A0) (hz : z ∈ om) : g * z ∈ om := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, p, q, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * a, A0.mul_mem hg ha, b, hb, p, q, by
        simp only [Matrix.mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact om.add_mem hx hy
  | smul r x _ hx => rw [Matrix.mul_smul]; exact om.smul_mem r hx

theorem om_mul_right {g z : M2P} (hg : g ∈ A0) (hz : z ∈ om) : z * g ∈ om := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, p, q, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, ha, b * g, A0.mul_mem hb hg, p, q, by
        simp only [Matrix.mul_assoc]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact om.add_mem hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact om.smul_mem r hx

theorem one_add_cM_mem_om : 1 + cM ∈ om := by
  have : 1 + cM = gU 0 0 + gU 1 1 := by rw [cM_eq]; abel
  rw [this]; exact om.add_mem (gU_mem_om 0 0) (gU_mem_om 1 1)

/-- **The `1 + c` trick**: for `y ∈ A₀`, `y c ∈ ω` forces `y ∈ ω`. -/
theorem mem_om_of_mul_cM {y : M2P} (hy : y ∈ A0) (h : y * cM ∈ om) : y ∈ om := by
  have e : y = y * (1 + cM) - y * cM := by noncomm_ring
  rw [e]
  exact om.sub_mem (om_mul_left hy one_add_cM_mem_om) h

/-! ### `A₀ / C` is commutative -/

/-- `x y - y x ∈ C`. -/
def Cm (x y : M2P) : Prop := x * y - y * x ∈ Cid

theorem Cm.mul_right {x y z : M2P} (hy : y ∈ A0) (hz : z ∈ A0) (h1 : Cm x y)
    (h2 : Cm x z) : Cm x (y * z) := by
  have e : x * (y * z) - y * z * x = (x * y - y * x) * z + y * (x * z - z * x) := by noncomm_ring
  unfold Cm; rw [e]
  exact Cid.add_mem (Cid_mul_right hz h1) (Cid_mul_left hy h2)

theorem Cm_of_mem_Cid {x y : M2P} (hx : x ∈ Cid) (hy : y ∈ A0) : Cm x y :=
  Cid.sub_mem (Cid_mul_right hy hx) (Cid_mul_left hy hx)

theorem Cm.symm {x y : M2P} (h : Cm x y) : Cm y x := by
  unfold Cm at *
  rw [← neg_sub]; exact Cid.neg_mem h

theorem Cm_e00 {y : M2P} (hy : y ∈ A0) (h : Cm (gU 1 1) y) : Cm (gU 0 0) y := by
  have e00 : gU 0 0 = 1 + cM - gU 1 1 := by rw [cM_eq]; abel
  have e : gU 0 0 * y - y * gU 0 0 = (cM * y - y * cM) - (gU 1 1 * y - y * gU 1 1) := by
    rw [e00]; noncomm_ring
  unfold Cm; rw [e]
  exact Cid.sub_mem (Cm_of_mem_Cid cM_mem_Cid hy) h

theorem Cm_e_a : Cm (gU 1 1) (gU 0 1) := by
  have e : gU 1 1 * gU 0 1 - gU 0 1 * gU 1 1 = 1 * cM * gU 0 1 := by
    simp only [gU, cM]; noncomm_ring
  unfold Cm; rw [e]; exact mem_Cid A0.one_mem (gU_mem0 0 1)

theorem Cm_e_b : Cm (gU 1 1) (gU 1 0) := by
  have e : gU 1 1 * gU 1 0 - gU 1 0 * gU 1 1 = (-gU 1 0) * cM * 1 := by
    simp only [gU, cM]; noncomm_ring
  unfold Cm; rw [e]; exact mem_Cid (A0.neg_mem (gU_mem0 1 0)) A0.one_mem

theorem Cm_a_b : Cm (gU 0 1) (gU 1 0) := by
  have e : gU 0 1 * gU 1 0 - gU 1 0 * gU 0 1 =
      (-1) * cM * 1 + 1 * cM * gU 1 1 + gU 1 1 * cM * 1 - 1 * cM * cM := by
    simp only [gU, cM]; noncomm_ring
  unfold Cm; rw [e]
  exact Cid.sub_mem (Cid.add_mem (Cid.add_mem (mem_Cid (A0.neg_mem A0.one_mem) A0.one_mem)
    (mem_Cid A0.one_mem (gU_mem0 1 1))) (mem_Cid (gU_mem0 1 1) A0.one_mem))
    (mem_Cid A0.one_mem cM_mem0)

theorem Cm_self (x : M2P) : Cm x x := by unfold Cm; rw [sub_self]; exact Cid.zero_mem

/-- The three non-`E₀₀` generators commute with every generator modulo `C`. -/
theorem Cm_gen (p q r s : Fin 2) (hpq : (p, q) ≠ (0, 0)) : Cm (gU p q) (gU r s) := by
  have hrs : ∀ x, x ∈ A0 → Cm x (gU 1 1) → Cm x (gU 0 0) := fun x hx h ↦
    (Cm_e00 hx h.symm).symm
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · -- `a`
    fin_cases r <;> fin_cases s
    · exact hrs _ (gU_mem0 0 1) Cm_e_a.symm
    · exact Cm_self _
    · exact Cm_a_b
    · exact Cm_e_a.symm
  · -- `b`
    fin_cases r <;> fin_cases s
    · exact hrs _ (gU_mem0 1 0) Cm_e_b.symm
    · exact Cm_a_b.symm
    · exact Cm_self _
    · exact Cm_e_b.symm
  · -- `e`
    fin_cases r <;> fin_cases s
    · exact hrs _ (gU_mem0 1 1) (Cm_self _)
    · exact Cm_e_a
    · exact Cm_e_b
    · exact Cm_self _

theorem Cm_gen_left (p q : Fin 2) {y : M2P} (hy : y ∈ A0) : Cm (gU p q) y := by
  have key : ∀ p q : Fin 2, (p, q) ≠ (0, 0) → Cm (gU p q) y := by
    intro p q hpq
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
        obtain ⟨⟨r, s⟩, rfl⟩ := hx
        exact Cm_gen p q r s hpq
    | algebraMap r =>
        unfold Cm; rw [Algebra.commutes, sub_self]; exact Cid.zero_mem
    | add x z _ _ hx hz =>
        unfold Cm at *
        have e : gU p q * (x + z) - (x + z) * gU p q =
            (gU p q * x - x * gU p q) + (gU p q * z - z * gU p q) := by noncomm_ring
        rw [e]; exact Cid.add_mem hx hz
    | mul x z hx' hz' hx hz => exact Cm.mul_right hx' hz' hx hz
  by_cases hpq : (p, q) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
    exact Cm_e00 hy (key 1 1 (by decide))
  · exact key p q hpq

/-- **`A₀ / C` is commutative.** -/
theorem comm_mem_Cid {x y : M2P} (hx : x ∈ A0) (hy : y ∈ A0) : Cm x y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      exact Cm_gen_left p q hy
  | algebraMap r =>
      unfold Cm; rw [Algebra.commutes, sub_self]; exact Cid.zero_mem
  | add x z _ _ hx hz =>
      unfold Cm at *
      have e : (x + z) * y - y * (x + z) = (x * y - y * x) + (z * y - y * z) := by noncomm_ring
      rw [e]; exact Cid.add_mem hx hz
  | mul x z hx' hz' hx hz =>
      exact (Cm.mul_right hx' hz' hx.symm hz.symm).symm

/-! ### `σ` on the generators -/

theorem scalar_comm (l : Poly_86) (ε : ℚ) (g y : M2P) :
    (l • (1 : M2P) + ε • g) * y - y * (l • (1 : M2P) + ε • g) = ε • (g * y - y * g) := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub]
  abel

theorem sig_gU (p q : Fin 2) : ∃ (l : Poly_86) (ε : ℚ) (p' q' : Fin 2),
    sig (gU p q) = l • (1 : M2P) + ε • gU p' q' := by
  fin_cases p <;> fin_cases q
  · refine ⟨1 - ((uM * vM) 0 0 + (uM * vM) 1 1), 1, 1, 1, ?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [sig, psi, psiV, gU, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · refine ⟨tau, -1, 0, 1, ?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [sig, psi, psiV, gU, vM, tau]
  · refine ⟨(uM 0 0 + uM 1 1) - ((uM * vM * uM) 0 0 + (uM * vM * uM) 1 1), -1, 1, 0, ?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [sig, psi, psiV, gU, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · refine ⟨(uM * vM) 0 0 + (uM * vM) 1 1 - 1, 1, 0, 0, ?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [sig, psi, psiV, gU, uM, vM, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `σ(E_pq)` commutes with `A₀` modulo `C`. -/
theorem Cm_sig_gU (p q : Fin 2) {y : M2P} (hy : y ∈ A0) : Cm (sig (gU p q)) y := by
  obtain ⟨l, ε, p', q', h⟩ := sig_gU p q
  unfold Cm; rw [h, scalar_comm]
  exact Cid.smul_mem ε (comm_mem_Cid (gU_mem0 p' q') hy)

/-- `[g, σ h] = σ z` with `z ∈ A₀`, for generators `g, h`. -/
theorem gU_sig_comm (p q : Fin 2) (h : M2P) (hh : h ∈ A0) :
    ∃ z ∈ A0, gU p q * sig h - sig h * gU p q = sig z := by
  obtain ⟨l, ε, p', q', hs⟩ := sig_gU p q
  refine ⟨sig (gU p q) * h - h * sig (gU p q), ?_, ?_⟩
  · rw [hs, scalar_comm]
    exact A0.smul_mem (A0.sub_mem (A0.mul_mem (gU_mem0 p' q') hh)
      (A0.mul_mem hh (gU_mem0 p' q'))) ε
  · rw [map_sub, map_mul, map_mul, sig_sig]

/-! ### The twisted span `X = span σ(A₀) A₀` -/

/-- `X = span σ(A₀) A₀`. -/
noncomputable def Xsp : Submodule ℚ M2P :=
  Submodule.span ℚ {z | ∃ a ∈ A0, ∃ b ∈ A0, z = sig a * b}

theorem mem_Xsp {a b : M2P} (ha : a ∈ A0) (hb : b ∈ A0) : sig a * b ∈ Xsp :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

theorem A0_le_Xsp {b : M2P} (hb : b ∈ A0) : b ∈ Xsp := by
  simpa using mem_Xsp A0.one_mem hb

theorem sig_mem_Xsp {a : M2P} (ha : a ∈ A0) : sig a ∈ Xsp := by
  simpa using mem_Xsp ha A0.one_mem

theorem Xsp_mul_right {x g : M2P} (hx : x ∈ Xsp) (hg : g ∈ A0) : x * g ∈ Xsp := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [Matrix.mul_assoc]; exact mem_Xsp ha (A0.mul_mem hb hg)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Xsp.add_mem hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Xsp.smul_mem r hx

theorem sig_mul_Xsp {x a : M2P} (hx : x ∈ Xsp) (ha : a ∈ A0) : sig a * x ∈ Xsp := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a', ha', b, hb, rfl⟩ := hx
      rw [← Matrix.mul_assoc, ← map_mul]; exact mem_Xsp (A0.mul_mem ha ha') hb
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Xsp.add_mem hx hy
  | smul r x _ hx => rw [Matrix.mul_smul]; exact Xsp.smul_mem r hx

/-- `g σ(b) ∈ X` for a generator `g` and a word `b`. -/
theorem gU_mul_sig_mem (p q : Fin 2) {b : M2P} (hb : b ∈ A0) : gU p q * sig b ∈ Xsp := by
  replace hb : b ∈ Subalgebra.toSubmodule A0 := hb
  rw [A0, Algebra.adjoin_eq_span] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
      induction hb using Submonoid.closure_induction_left with
      | one => simpa using mem_Xsp A0.one_mem (gU_mem0 p q)
      | mul_left h hh b' hb' ih =>
          obtain ⟨⟨r, s⟩, rfl⟩ := hh
          obtain ⟨z, hz, hzeq⟩ := gU_sig_comm p q (gU r s) (gU_mem0 r s)
          have hb'0 : b' ∈ Subalgebra.toSubmodule A0 := by
            rw [A0, Algebra.adjoin_eq_span]; exact Submodule.subset_span hb'
          have e : gU p q * sig (gU r s * b') =
              sig (gU r s) * (gU p q * sig b') + sig (z * b') := by
            rw [map_mul, map_mul, ← hzeq]; noncomm_ring
          rw [e]
          exact Xsp.add_mem (sig_mul_Xsp ih (gU_mem0 r s))
            (sig_mem_Xsp (A0.mul_mem hz hb'0))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Matrix.mul_add]; exact Xsp.add_mem hx hy
  | smul r x _ hx => rw [map_smul, Matrix.mul_smul]; exact Xsp.smul_mem r hx

/-- `A₀ X ⊆ X`. -/
theorem mul_mem_Xsp {g x : M2P} (hg : g ∈ A0) (hx : x ∈ Xsp) : g * x ∈ Xsp := by
  induction hg using Algebra.adjoin_induction generalizing x with
  | mem g hg =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hg
      induction hx using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hx
          rw [← Matrix.mul_assoc]; exact Xsp_mul_right (gU_mul_sig_mem p q ha) hb
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Xsp.add_mem hx hy
      | smul r x _ hx => rw [Matrix.mul_smul]; exact Xsp.smul_mem r hx
  | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
      exact Xsp.smul_mem r hx
  | add g h _ _ hg hh => rw [Matrix.add_mul]; exact Xsp.add_mem (hg hx) (hh hx)
  | mul g h _ _ hg hh => rw [Matrix.mul_assoc]; exact hg (hh hx)

theorem mul_sig_mem_Xsp {a b : M2P} (ha : a ∈ A0) (hb : b ∈ A0) : a * sig b ∈ Xsp :=
  mul_mem_Xsp ha (sig_mem_Xsp hb)

theorem sig_mem_Xsp_of_mem {x : M2P} (hx : x ∈ Xsp) : sig x ∈ Xsp := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [map_mul, sig_sig]; exact mul_sig_mem_Xsp ha hb
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Xsp.add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Xsp.smul_mem r hx

theorem Xsp_mul_sig {x a : M2P} (hx : x ∈ Xsp) (ha : a ∈ A0) : x * sig a ∈ Xsp := by
  have h := sig_mem_Xsp_of_mem (Xsp_mul_right (sig_mem_Xsp_of_mem hx) ha)
  rwa [map_mul, sig_sig] at h

/-! ### `C = X c = c X` -/

/-- `c X ⊆ C`. -/
theorem cM_mul_Xsp {x : M2P} (hx : x ∈ Xsp) : cM * x ∈ Cid := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have e : cM * (sig a * b) = a * cM * b := by
        rw [← Matrix.mul_assoc, ← mul_cM_eq (mem_A ha)]
      rw [e]; exact mem_Cid ha hb
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [Matrix.mul_smul]; exact Cid.smul_mem r hx

/-- `X c ⊆ C`. -/
theorem Xsp_mul_cM {x : M2P} (hx : x ∈ Xsp) : x * cM ∈ Cid := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      have e : sig a * b * cM = cM * (a * sig b) := by
        rw [Matrix.mul_assoc, mul_cM_eq (mem_A hb), ← Matrix.mul_assoc, ← cM_mul_eq (mem_A ha),
          Matrix.mul_assoc]
      rw [e]; exact cM_mul_Xsp (mul_sig_mem_Xsp ha hb)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Cid.smul_mem r hx

/-- `C ⊆ X c`. -/
theorem exists_Xsp_of_mem_Cid {z : M2P} (hz : z ∈ Cid) : ∃ x ∈ Xsp, z = x * cM := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      exact ⟨a * sig b, mul_sig_mem_Xsp ha hb, by
        rw [Matrix.mul_assoc a, cM_mul_eq (mem_A hb), Matrix.mul_assoc]⟩
  | zero => exact ⟨0, Xsp.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', Xsp.add_mem hx' hy', (Matrix.add_mul _ _ _).symm⟩
  | smul r x _ hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨r • x', Xsp.smul_mem r hx', (Matrix.smul_mul _ _ _).symm⟩

theorem sig_mul_Cid {a z : M2P} (ha : a ∈ A0) (hz : z ∈ Cid) : sig a * z ∈ Cid := by
  obtain ⟨x, hx, rfl⟩ := exists_Xsp_of_mem_Cid hz
  rw [← Matrix.mul_assoc]; exact Xsp_mul_cM (sig_mul_Xsp hx ha)

theorem Cid_mul_sig {a z : M2P} (ha : a ∈ A0) (hz : z ∈ Cid) : z * sig a ∈ Cid := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a', ha', b, hb, rfl⟩ := hz
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      exact Cid_mul_left ha' (cM_mul_Xsp (mul_sig_mem_Xsp hb ha))
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Cid.smul_mem r hx

theorem sig_Cid_mul {z b : M2P} (hz : z ∈ Cid) (hb : b ∈ A0) : sig z * b ∈ Cid := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, b', hb', rfl⟩ := hz
      have e : sig (a * cM * b') * b = cM * (a * sig b' * b) := by
        rw [map_mul, map_mul, sig_cM, ← cM_mul_eq (mem_A ha)]; noncomm_ring
      rw [e]; exact cM_mul_Xsp (Xsp_mul_right (mul_sig_mem_Xsp ha hb') hb)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Matrix.add_mul]; exact Cid.add_mem hx hy
  | smul r x _ hx => rw [map_smul, Matrix.smul_mul]; exact Cid.smul_mem r hx

/-- **`σ(A₀)` and `A₀` commute modulo `C`.** -/
theorem Cm_sig {a b : M2P} (ha : a ∈ A0) (hb : b ∈ A0) : Cm (sig a) b := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨⟨p, q⟩, rfl⟩ := hx
      exact Cm_sig_gU p q hb
  | algebraMap r =>
      unfold Cm; rw [AlgHom.commutes, Algebra.commutes, sub_self]; exact Cid.zero_mem
  | add x z _ _ hx hz =>
      unfold Cm at *
      have e : sig (x + z) * b - b * sig (x + z) = (sig x * b - b * sig x) +
          (sig z * b - b * sig z) := by rw [map_add]; noncomm_ring
      rw [e]; exact Cid.add_mem hx hz
  | mul x z hx' hz' hx hz =>
      unfold Cm at *
      have e : sig (x * z) * b - b * sig (x * z) =
          sig x * (sig z * b - b * sig z) + (sig x * b - b * sig x) * sig z := by
        rw [map_mul]; noncomm_ring
      rw [e]; exact Cid.add_mem (sig_mul_Cid hx' hz) (Cid_mul_sig hz' hx)

end R_86.SS

end DartLean
