module

public import DartLean.Slop.Rings.R_86.Shadow

@[expose] public section

namespace DartLean

open MvPolynomial Matrix R_86 R_86.Coh

/-! # The coefficient module `C / (A₀c + A₀τc)` of `RING_000086`

Continuing `Shadow.lean`.  Let `Jn` be the normal-form indices other than those of `1` and
`a = v`.  In the left-module form of Small–Stafford's Theorem 3.4 (Israel J. Math. **51**
(1985)), the classes of `c · nf k` (`k ∈ Jn`) are a basis of `C / (A₀c + A₀τc)` over `A₀ / C`:

* **Spanning** (`Cid_le_Gsp`): `C = X c` and `X ⊆ A₀ + A₀τ + ∑ A₀ σ(nf k) + C` (`Xsp_le_T0`),
  using `σ(v) = τ - v` and that `σ(A₀)` commutes with `A₀` modulo `C`; `σ(nf k) c = c nf k`.
  For `z ∈ C ∩ ω` the coefficients can be taken in `ω` (`mem_Gsp_om`, by `z = (1+c)z - cz`).
* **Independence** (`ab_eq_zero_of_sum`): if `∑ r_k σ(nf k) = a + τ a'` with `r_k, a, a'` in
  `ℚ⟨u, v, t⟩`, then every `θ(r_k) = 0`.  Apply `θ` (`θ ∘ σ = swap ∘ θ`) and then
  `u₁₁ ↦ X T⁻¹`, `v₁₁ ↦ T` into `ℚ[t,x][X][T, T⁻¹]`; the `θ(r_k)` only involve `t, u₀₀, v₀₀`, so
  they become scalars and `wv_li` applies.
* **Annihilation** (`Cid_mul_cnf`): `C · c nf k ⊆ C c` (inside `ω c` when the left factor is in
  `ω`).
-/

namespace R_86.SS

open LaurentPolynomial

/-- The normal-form indices other than those of `1` and `a`. -/
abbrev Jn : Type := {i : Σ _ : ℤ, ℕ // i ≠ ⟨0, 0⟩ ∧ i ≠ ⟨1, 0⟩}

theorem sig_a : sig (gU 0 1) = tau • (1 : M2P) - gU 0 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [sig, psi, psiV, gU, vM, tau]

/-- `A₀ + A₀ τ + ∑ A₀ σ(nf k) + C`. -/
noncomputable def T0 : Submodule ℚ M2P :=
  Submodule.span ℚ {z | ∃ y ∈ A0, z = y ∨ z = y * (tau • (1 : M2P)) ∨
    ∃ k : Jn, z = y * sig (nf k.val)} ⊔ Cid

/-- **`X / C` is spanned over `A₀` by `1`, `τ` and the `σ(nf k)`.** -/
theorem Xsp_le_T0 {x : M2P} (hx : x ∈ Xsp) : x ∈ T0 := by
  have hsp : ∀ {z}, (∃ y ∈ A0, z = y ∨ z = y * (tau • (1 : M2P)) ∨
      ∃ k : Jn, z = y * sig (nf k.val)) → z ∈ T0 := fun h ↦
    Submodule.mem_sup_left (Submodule.subset_span h)
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.mp (A0_le_T ha)
      clear ha
      rw [map_add, Matrix.add_mul]
      refine T0.add_mem ?_ (Submodule.mem_sup_right (sig_Cid_mul hz hb))
      induction hn using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          have e : sig (nf i) * b = b * sig (nf i) + (sig (nf i) * b - b * sig (nf i)) := by abel
          rw [e]
          refine T0.add_mem ?_ (Submodule.mem_sup_right (Cm_sig (nf_mem i) hb))
          by_cases h0 : i = ⟨0, 0⟩
          · subst h0
            rw [nf_zero, map_one, Matrix.mul_one]
            exact hsp ⟨b, hb, Or.inl rfl⟩
          by_cases h1 : i = ⟨1, 0⟩
          · subst h1
            rw [nf_one, sig_a, Matrix.mul_sub]
            exact T0.sub_mem (hsp ⟨b, hb, Or.inr (Or.inl rfl)⟩)
              (hsp ⟨b * gU 0 1, A0.mul_mem hb (gU_mem0 0 1), Or.inl rfl⟩)
          · exact hsp ⟨b, hb, Or.inr (Or.inr ⟨⟨i, h0, h1⟩, rfl⟩)⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, Matrix.add_mul]; exact T0.add_mem hx hy
      | smul r x _ hx => rw [map_smul, Matrix.smul_mul]; exact T0.smul_mem r hx
  | zero => exact T0.zero_mem
  | add x y _ _ hx hy => exact T0.add_mem hx hy
  | smul r x _ hx => exact T0.smul_mem r hx

/-- `W c + W τc + ∑ W c nf_k`. -/
noncomputable def Gsp (W : Submodule ℚ M2P) : Submodule ℚ M2P :=
  Submodule.span ℚ {z | ∃ y ∈ W, z = y * cM ∨ z = y * (tau • cM) ∨
    ∃ k : Jn, z = y * (cM * nf k.val)}

/-- **`C ⊆ A₀c + A₀τc + ∑ A₀ c nf_k`.** -/
theorem Cid_le_Gsp {z : M2P} (hz : z ∈ Cid) : z ∈ Gsp (Subalgebra.toSubmodule A0) := by
  obtain ⟨x, hx, rfl⟩ := exists_Xsp_of_mem_Cid hz
  have hT := Xsp_le_T0 hx
  clear hz hx
  have hsp : ∀ {z}, (∃ y ∈ Subalgebra.toSubmodule A0, z = y * cM ∨ z = y * (tau • cM) ∨
      ∃ k : Jn, z = y * (cM * nf k.val)) → z ∈ Gsp (Subalgebra.toSubmodule A0) := fun h ↦
    Submodule.subset_span h
  obtain ⟨t, ht, w, hw, rfl⟩ := Submodule.mem_sup.mp hT
  clear hT
  rw [Matrix.add_mul]
  refine Submodule.add_mem _ ?_ (hsp ⟨w, Cid_le hw, Or.inl rfl⟩)
  induction ht using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨y, hy, hxy | hxy | ⟨k, hxy⟩⟩ := hx <;> rw [hxy]
      · exact hsp ⟨y, hy, Or.inl rfl⟩
      · rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
        exact hsp ⟨y, hy, Or.inr (Or.inl rfl)⟩
      · rw [Matrix.mul_assoc, ← cM_mul_eq (mem_A (nf_mem k.val))]
        exact hsp ⟨y, hy, Or.inr (Or.inr ⟨k, rfl⟩)⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r hx

/-- **For `z ∈ C ∩ ω` the coefficients may be taken in `ω`.** -/
theorem mem_Gsp_om {z : M2P} (hz : z ∈ Cid) (hzo : z ∈ om) : z ∈ Gsp om := by
  have e : z = (1 + cM) * z - cM * z := by noncomm_ring
  rw [e]
  refine Submodule.sub_mem _ ?_ ?_
  · have h := Cid_le_Gsp hz
    clear e hzo hz
    induction h using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨y, hy, hxy | hxy | ⟨k, hxy⟩⟩ := hx <;> rw [hxy, ← Matrix.mul_assoc] <;>
          refine Submodule.subset_span ⟨(1 + cM) * y, om_mul_right hy one_add_cM_mem_om, ?_⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨k, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ r hx
  · obtain ⟨x, hx, rfl⟩ := exists_Xsp_of_mem_Cid hz
    have hcx : cM * x ∈ A0 := Cid_le (cM_mul_Xsp hx)
    have hom : cM * x * cM ∈ om := by
      rw [Matrix.mul_assoc]; exact om_mul_left cM_mem0 hzo
    rw [← Matrix.mul_assoc]
    exact Submodule.subset_span ⟨cM * x, mem_om_of_mul_cM hcx hom, Or.inl rfl⟩

/-- **`C · c nf_k ⊆ C c`**, inside `ω c` when the left factor is in `ω`. -/
theorem Cid_mul_cnf {z : M2P} (hz : z ∈ Cid) (k : Jn) :
    ∃ y ∈ Cid, z * (cM * nf k.val) = y * cM ∧ (z ∈ om → y ∈ om) := by
  refine ⟨z * sig (nf k.val), Cid_mul_sig (nf_mem k.val) hz, ?_, fun hzo ↦ ?_⟩
  · rw [cM_mul_eq (mem_A (nf_mem k.val)), Matrix.mul_assoc]
  · refine mem_om_of_mul_cM (Cid_le (Cid_mul_sig (nf_mem k.val) hz)) ?_
    rw [Matrix.mul_assoc, ← cM_mul_eq (mem_A (nf_mem k.val))]
    exact om_mul_right (A0.mul_mem cM_mem0 (nf_mem k.val)) hzo

/-! ### Independence -/

/-- The variable `u₁₁`. -/
abbrev u11 : Var_86 := some (Sum.inl 1, Sum.inl 1)

/-- Swap `u₀₀ ↔ u₁₁`, `v₀₀ ↔ v₁₁`. -/
noncomputable def swp : Poly_86 →ₐ[ℚ] Poly_86 :=
  aeval fun w ↦ if w = u00 then X u11 else if w = u11 then X u00 else
    if w = v00 then X v11 else if w = v11 then X v00 else X w

theorem dlt_psi (p : Poly_86) : dlt (psi p) = swp (dlt p) := by
  have h : dlt.comp psi = swp.comp dlt := by
    apply MvPolynomial.algHom_ext
    intro w
    rcases w with _ | ⟨a | a, b | b⟩
    · simp [psi, psiV, dlt, swp]
    · fin_cases a <;> fin_cases b <;> simp [psi, psiV, dlt, swp]
    · fin_cases a <;> fin_cases b <;> simp [psi, psiV, dlt, swp]
    · simp [psi, psiV, dlt, swp]
    · simp [psi, psiV, dlt, swp]
  exact AlgHom.congr_fun h p

/-- **`θ ∘ σ = swap ∘ θ`.** -/
theorem ab_sig (g : M2P) : ab (sig g) = swp (ab g) := by
  simp only [ab, sig, AlgHom.mapMatrix_apply, Matrix.map_apply, dlt_psi]

/-- `u₁₁ ↦ X T⁻¹`, `v₁₁ ↦ T`, over `ℚ[t, x]`. -/
noncomputable def kapI : Poly_86 →ₐ[ℚ] Lau Poly_86 :=
  aeval fun w ↦ if w = u11 then LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1)
    else if w = v11 then LaurentPolynomial.T 1 else algebraMap Poly_86 (Lau Poly_86) (X w)

theorem kapI_S3 {p : Poly_86} (hp : p ∈ S3) : kapI p = algebraMap Poly_86 (Lau Poly_86) p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl <;> simp [kapI]
  | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ Poly_86 (Lau Poly_86)]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem kapI_u11 : kapI (X u11) = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.T (-1) := by
  simp [kapI]

theorem kapI_v11 : kapI (X v11) = LaurentPolynomial.T 1 := by
  simp [kapI, show v11 ≠ u11 by decide]

theorem kapI_v00 : kapI (X v00) = algebraMap Poly_86 (Lau Poly_86) (X v00) := by
  simp [kapI, show v00 ≠ u11 by decide, show v00 ≠ v11 by decide]

theorem kapI_swp_nf (i : Σ _ : ℤ, ℕ) : kapI (swp (ab (nf i))) = wv Poly_86 i := by
  have hu : swp (X u00) = X u11 := by simp [swp]
  have hv : swp (X v00) = X v11 := by simp [swp, show v00 ≠ u00 by decide, show v00 ≠ u11 by decide]
  have h1 : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : Lau Poly_86) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  refine image_nf (kapI.comp swp) ?_ ?_ ?_ i
  · rw [AlgHom.comp_apply, ab_e, map_mul, map_mul, hu, hv, kapI_u11, kapI_v11, mul_assoc, h1,
      mul_one]
  · rw [AlgHom.comp_apply, ab_a, hv, kapI_v11]
  · rw [AlgHom.comp_apply, ab_b, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hu, hv,
      kapI_u11, kapI_v11, map_sub, sub_mul]
    congr 1
    calc _ = LaurentPolynomial.C Polynomial.X * LaurentPolynomial.C Polynomial.X *
          (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) * LaurentPolynomial.T (-1) := by
          ring
      _ = _ := by rw [h1, map_pow, pow_two]; ring

theorem dlt_tau : dlt tau = X v00 + X v11 := by simp [dlt, tau, vM]

/-- **Independence**: `∑ r_k σ(nf k) = a + τ a'` forces `θ(r_k) = 0`. -/
theorem ab_eq_zero_of_sum (s : Finset Jn) (r : Jn → M2P) (hr : ∀ k, r k ∈ A) {a a' : M2P}
    (ha : a ∈ A) (ha' : a' ∈ A) (h : ∑ k ∈ s, r k * sig (nf k.val) = a + tau • a') :
    ∀ k ∈ s, ab (r k) = 0 := by
  classical
  set alg := algebraMap Poly_86 (Lau Poly_86) with halg
  -- apply `θ` and the Laurent map
  have h1 := congrArg (fun g ↦ kapI (abL g)) h
  simp only [map_sum, map_add, abL_apply, ab_mul' (hr _), ab_sig, ab_smul, dlt_tau, map_mul,
    kapI_swp_nf, kapI_S3 (ab_mem (hr _)), kapI_S3 (ab_mem ha), kapI_S3 (ab_mem ha'), kapI_v00,
    kapI_v11] at h1
  set s' : Finset (Σ _ : ℤ, ℕ) :=
    insert ⟨0, 0⟩ (insert ⟨1, 0⟩ (s.map (Function.Embedding.subtype _))) with hs'
  set g : (Σ _ : ℤ, ℕ) → Poly_86 := fun i ↦
    if hi : i ≠ ⟨0, 0⟩ ∧ i ≠ ⟨1, 0⟩ then ab (r ⟨i, hi⟩)
    else if i = ⟨0, 0⟩ then -(ab a + X v00 * ab a') else -ab a' with hg
  have hn0 : (⟨0, 0⟩ : Σ _ : ℤ, ℕ) ∉ insert ⟨1, 0⟩ (s.map (Function.Embedding.subtype _)) := by
    simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype, not_or]
    refine ⟨by simp, ?_⟩
    rintro ⟨k, _, hk⟩
    exact k.property.1 hk
  have hn1 : (⟨1, 0⟩ : Σ _ : ℤ, ℕ) ∉ s.map (Function.Embedding.subtype _) := by
    simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    rintro ⟨k, _, hk⟩
    exact k.property.2 hk
  have hsum : ∑ i ∈ s', g i • wv Poly_86 i = 0 := by
    rw [hs', Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_map]
    have hk : ∀ k : Jn, g k.val = ab (r k) := fun k ↦ by
      rw [hg]; simp [k.property]
    simp only [Function.Embedding.coe_subtype, hk]
    have hg0 : g ⟨0, 0⟩ = -(ab a + X v00 * ab a') := by rw [hg]; simp
    have hg1 : g ⟨1, 0⟩ = -ab a' := by rw [hg]; simp
    rw [hg0, hg1, wv_zero, wv_one]
    simp only [Algebra.smul_def, ← halg] at h1 ⊢
    rw [h1]
    simp only [map_neg, map_add, map_mul]
    ring
  intro k hks
  have := linearIndependent_iff'.mp (wv_li Poly_86) s' g hsum k.val (by
    rw [hs']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_map_of_mem _ hks)))
  rw [hg] at this
  simpa [k.property] using this

end R_86.SS

end DartLean
