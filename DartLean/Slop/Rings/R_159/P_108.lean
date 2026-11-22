module

public import DartLean.Slop.Rings.R_159.Coherent
public import DartLean.Slop.PI.ExteriorSupercommutative
public import DartLean.Slop.RingProperties.P_108.Def

@[expose] public section

namespace DartLean

namespace R_159

/-! Monomial bookkeeping for the Ikeda–Nakayama counterexample. -/

theorem repr_E3_ne_zero {a b c W : Finset ℕ} (h : basis159.repr (E159 a * E159 b * E159 c) W ≠ 0) :
    W = a ∪ b ∪ c := by
  by_cases hd : Disjoint a b
  · obtain ⟨k, _, hk⟩ := E159_mul_of_disjoint hd
    rw [hk, smul_mul_assoc, map_smul, Finsupp.smul_apply] at h
    by_contra hne
    exact h (by rw [repr_E_mul_E159_eq_zero hne, smul_zero])
  · rw [E159_mul_of_not_disjoint hd, zero_mul, map_zero] at h
    exact absurd rfl h

theorem repr_E3_self {a b c : Finset ℕ} (hab : Disjoint a b) (habc : Disjoint (a ∪ b) c) :
    basis159.repr (E159 a * E159 b * E159 c) (a ∪ b ∪ c) ≠ 0 := by
  obtain ⟨k, hk0, hk⟩ := E159_mul_of_disjoint hab
  obtain ⟨k', hk'0, hk'⟩ := E159_mul_of_disjoint habc
  rw [hk, smul_mul_assoc, hk', smul_smul, map_smul, repr_E159]
  simp [hk0, hk'0]

/-- `E s · E t = σ · E t · E s` with `σ ≠ 0` for disjoint `s, t`. -/
theorem exists_comm (s t : Finset ℕ) (h : Disjoint s t) :
    ∃ σ : ℚ, E159 s * E159 t = σ • (E159 t * E159 s) := by
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint h
  obtain ⟨c', hc', hcm'⟩ := E159_mul_of_disjoint h.symm
  refine ⟨c * c'⁻¹, ?_⟩
  rw [hcm, hcm', smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one, Finset.union_comm]

/-- `Q m`: the span of the monomials containing `{1, …, m}`. -/
noncomputable def Q (m : ℕ) : Submodule ℚ R_159 :=
  Submodule.span ℚ (basis159 '' {s | Finset.Icc 1 m ⊆ s})

theorem mem_Q_iff {m : ℕ} {x : R_159} :
    x ∈ Q m ↔ ∀ s ∈ (basis159.repr x).support, Finset.Icc 1 m ⊆ s := by
  rw [Q, Module.Basis.mem_span_image]
  rfl

theorem E_mem_Q {m : ℕ} {s : Finset ℕ} (h : Finset.Icc 1 m ⊆ s) : E159 s ∈ Q m :=
  Submodule.subset_span ⟨s, h, rfl⟩

theorem mul_mem_Q {m : ℕ} (r : R_159) {x : R_159} (hx : x ∈ Q m) : r * x ∈ Q m := by
  rw [← basis159_sum_repr r, ← basis159_sum_repr x, Finset.sum_mul]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  have hsub := mem_Q_iff.mp hx s hs
  by_cases hd : Disjoint t s
  · obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
    rw [hcm]
    exact Submodule.smul_mem _ _ (E_mem_Q (hsub.trans Finset.subset_union_right))
  · rw [E159_mul_of_not_disjoint hd]; exact Submodule.zero_mem _

theorem eq_zero_of_forall_mem_Q {x : R_159} (h : ∀ m, x ∈ Q m) : x = 0 := by
  by_contra hx
  obtain ⟨s, hs⟩ : (basis159.repr x).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finsupp.support_eq_empty]
    intro h'; exact hx (by simpa using congrArg basis159.repr.symm h')
  have := mem_Q_iff.mp (h (s.sup id + 1)) s hs
  have hm : s.sup id + 1 ∈ s := this (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have h2 : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) hm
  omega

/-- The generator `eᵢ`. -/
noncomputable abbrev g (i : ℕ) : R_159 := E159 {i}

/-- `q k = e₁ ⋯ e_k`. -/
noncomputable abbrev q (k : ℕ) : R_159 := E159 (Finset.Icc 1 k)

theorem g_g_self (i : ℕ) : g i * g i = 0 :=
  E159_mul_of_not_disjoint (by simp)

theorem q_mul_q {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) : q k * q l = 0 :=
  E159_mul_of_not_disjoint (Finset.not_disjoint_iff.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩⟩)

theorem g1_mul_q {k : ℕ} (hk : 1 ≤ k) : g 1 * q k = 0 :=
  E159_mul_of_not_disjoint (Finset.not_disjoint_iff.mpr
    ⟨1, Finset.mem_singleton_self 1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩)

/-- `q k ∈ Λ e₁`. -/
theorem q_eq_mul_g1 {k : ℕ} (hk : 1 ≤ k) : ∃ r : R_159, q k = r * g 1 := by
  have hd : Disjoint (Finset.Icc 2 k) {1} := by simp
  obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint hd
  have hu : Finset.Icc 2 k ∪ {1} = Finset.Icc 1 k := by
    ext j; simp [Finset.mem_Icc]; omega
  rw [hu] at hcm
  refine ⟨c⁻¹ • E159 (Finset.Icc 2 k), ?_⟩
  rw [smul_mul_assoc, hcm, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem gi_g0_q_of_le {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) : g i * g 0 * q k = 0 := by
  rw [mul_assoc]
  have hd : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 k) := by simp
  obtain ⟨c, _, hcm⟩ := E159_mul_of_disjoint hd
  rw [hcm, mul_smul_comm, E159_mul_of_not_disjoint, smul_zero]
  exact Finset.not_disjoint_iff.mpr ⟨i, Finset.mem_singleton_self i,
    Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi, hik⟩)⟩

/-- The signs with `e₀ q_k = τ_k q_k e₀`. -/
noncomputable def τ (k : ℕ) : ℚ :=
  (exists_comm {0} (Finset.Icc 1 k) (by simp)).choose

theorem τ_spec (k : ℕ) : g 0 * q k = τ k • (q k * g 0) :=
  (exists_comm {0} (Finset.Icc 1 k) (by simp)).choose_spec

/-- Truncation `w_N = ∑_{k=1}^N q_k` of the formal sum `w`. -/
noncomputable def w (N : ℕ) : R_159 := ∑ k ∈ Finset.Icc 1 N, q k

/-- `u_i = ∑_{k=1}^{i-1} τ_k q_k`, so that `u_i e₀ = e₀ w_{i-1}`. -/
noncomputable def u (i : ℕ) : R_159 := ∑ k ∈ Finset.Ico 1 i, τ k • q k

theorem u_mul_g0 (i : ℕ) : u i * g 0 = ∑ k ∈ Finset.Ico 1 i, g 0 * q k := by
  rw [u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, τ_spec]

theorem u_mul_w (i N : ℕ) : u i * w N = 0 := by
  rw [u, w, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [smul_mul_assoc, q_mul_q (Finset.mem_Ico.mp hk).1 (Finset.mem_Icc.mp hl).1, smul_zero]

theorem u_mul_of_g1 {c : R_159} (hc : g 1 * c = 0) (i : ℕ) : u i * c = 0 := by
  rw [u, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨r, hr⟩ := q_eq_mul_g1 (Finset.mem_Ico.mp hk).1
  rw [smul_mul_assoc, hr, mul_assoc, hc, mul_zero, smul_zero]

/-- The left ideal `B = {β | β (e₀ + w) = 0}`, via truncations. -/
noncomputable def B : Ideal R_159 where
  carrier := {β | ∀ N, β * (g 0 + w N) ∈ Q (N + 1)}
  add_mem' {x y} hx hy N := by rw [add_mul]; exact add_mem (hx N) (hy N)
  zero_mem' N := by rw [zero_mul]; exact Submodule.zero_mem _
  smul_mem' r x hx N := by
    change r * x * _ ∈ _
    rw [mul_assoc]; exact mul_mem_Q r (hx N)

/-- `β_i = e_i (e₀ - u_i) ∈ B`. -/
theorem beta_mem_B {i : ℕ} (hi : 1 ≤ i) : g i * (g 0 - u i) ∈ B := by
  intro N
  have hexp : g i * (g 0 - u i) * (g 0 + w N)
      = ∑ k ∈ Finset.Icc 1 N, g i * g 0 * q k - ∑ k ∈ Finset.Ico 1 i, g i * g 0 * q k := by
    have h1 : g i * (g 0 - u i) * (g 0 + w N)
        = g i * (g 0 * g 0) + g i * g 0 * w N - g i * (u i * g 0) - g i * (u i * w N) := by
      noncomm_ring
    rw [h1, g_g_self, u_mul_w, u_mul_g0, w, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_zero, zero_add, sub_zero, mul_assoc]
  rw [hexp]
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun k => k < i)
    (fun k => g i * g 0 * q k)
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 i) (fun k => k ≤ N)
    (fun k => g i * g 0 * q k)
  have hz : ∑ k ∈ Finset.Icc 1 N with ¬ k < i, g i * g 0 * q k = 0 :=
    Finset.sum_eq_zero fun k hk => gi_g0_q_of_le hi (by simp at hk; omega)
  have heqf : (Finset.Icc 1 N).filter (fun k => k < i) = (Finset.Ico 1 i).filter (fun k => k ≤ N) := by
    ext k; simp [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [← hsplit1, ← hsplit2, hz, heqf, add_zero, sub_add_cancel_left]
  refine neg_mem (Submodule.sum_mem _ fun k hk => mul_mem_Q _ (E_mem_Q ?_))
  simp only [Finset.mem_filter, Finset.mem_Ico, not_le] at hk
  intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega

end R_159

namespace R_159

open R_159

/-- A product of distinct generators is a nonzero multiple of the monomial on their set. -/
theorem mono_eq_smul_E159 : ∀ l : List ℕ, l.Nodup →
    ∃ c : ℚ, c ≠ 0 ∧ ExteriorSuper.mono (R := ℚ) (l.map b159) = c • E159 l.toFinset
  | [], _ => ⟨1, one_ne_zero, by simp [E159_empty]⟩
  | i :: l, h => by
      obtain ⟨c, hc, hcm⟩ := mono_eq_smul_E159 l (List.nodup_cons.mp h).2
      have hd : Disjoint ({i} : Finset ℕ) l.toFinset := by
        simpa using (List.nodup_cons.mp h).1
      obtain ⟨c', hc', hcm'⟩ := E159_mul_of_disjoint hd
      refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
      rw [List.map_cons, ExteriorSuper.mono_cons, hcm, ← E159_singleton, mul_smul_comm, hcm',
        smul_smul, List.toFinset_cons, Finset.insert_eq]

/-- **Even monomials are central.** -/
theorem E159_central_of_even {s : Finset ℕ} (hs : Even s.card) (x : R_159) :
    E159 s * x = x * E159 s := by
  obtain ⟨c, hc, hcm⟩ := mono_eq_smul_E159 s.toList (Finset.nodup_toList s)
  rw [Finset.toList_toFinset] at hcm
  have hE : E159 s = c⁻¹ • ExteriorSuper.mono (R := ℚ) (s.toList.map b159) := by
    rw [hcm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hcen := ExteriorSuper.mono_central_of_even (R := ℚ)
    (l := s.toList.map b159) (by rw [List.length_map, Finset.length_toList]; exact hs) x
  rw [hE, smul_mul_assoc, mul_smul_comm]
  exact congrArg (c⁻¹ • ·) hcen

theorem g1_g2 : g 1 * g 2 = -(g 2 * g 1) := by
  rw [eq_neg_iff_add_eq_zero, g, g, E159_singleton, E159_singleton]
  exact ExteriorAlgebra.ι_add_mul_swap _ _

/-- `e₃ ⋯ e_{2k+2}`. -/
noncomputable abbrev zt (k : ℕ) : R_159 := E159 (Finset.Icc 3 (2 * k + 2))

theorem zt_central (k : ℕ) (x : R_159) : zt k * x = x * zt k :=
  E159_central_of_even (by rw [Nat.card_Icc]; exact ⟨k, by omega⟩) x

/-- Truncation `z_N = ∑_{k=1}^N e₃ ⋯ e_{2k+2}` of the formal sum `z`. -/
noncomputable def z (N : ℕ) : R_159 := ∑ k ∈ Finset.Icc 1 N, zt k

theorem z_central (N : ℕ) (x : R_159) : z N * x = x * z N := by
  rw [z, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => zt_central k x

/-- `g_N = e₂ + z_N e₁`, with `g_N² = 0`. -/
noncomputable def gg (N : ℕ) : R_159 := g 2 + z N * g 1

theorem gg_sq (N : ℕ) : gg N * gg N = 0 := by
  have h1 : gg N * gg N = g 2 * g 2 + (g 2 * z N * g 1 + z N * (g 1 * g 2))
      + z N * g 1 * z N * g 1 := by
    rw [gg]; noncomm_ring
  have h2 : g 2 * z N * g 1 = z N * (g 2 * g 1) := by rw [← z_central N (g 2), mul_assoc]
  have h3 : z N * g 1 * z N * g 1 = z N * z N * (g 1 * g 1) := by
    rw [mul_assoc (z N) (g 1) (z N), ← z_central N (g 1)]; noncomm_ring
  rw [h1, h2, h3, g_g_self, g_g_self, g1_g2, mul_neg, add_neg_cancel, mul_zero, zero_add,
    add_zero]

theorem gj_zt_eq_zero {j k : ℕ} (hj : 3 ≤ j) (hjk : j ≤ 2 * k + 2) : g j * zt k = 0 :=
  E159_mul_of_not_disjoint (Finset.not_disjoint_iff.mpr
    ⟨j, Finset.mem_singleton_self j, Finset.mem_Icc.mpr ⟨hj, hjk⟩⟩)

/-- `x_j = e_j g` (a finite element). -/
noncomputable def xj (j : ℕ) : R_159 := g j * gg j

theorem gj_gg {j N : ℕ} (hj : 3 ≤ j) (hN : j ≤ N) : g j * gg N = xj j := by
  have hz : g j * z N = g j * z j := by
    rw [z, z, Finset.mul_sum, Finset.mul_sum]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun k hk hk' => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
    exact gj_zt_eq_zero hj (by have := hk' hk.1; omega)
  rw [xj, gg, gg, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hz]

/-- `K = Σ_{j ≥ 3} Λ x_j`, a left ideal of `Λ` inside `Λ̂ g`. -/
noncomputable def K : Ideal R_159 := Ideal.span (xj '' {j | 3 ≤ j})

theorem exists_of_mem_K {k : R_159} (hk : k ∈ K) :
    ∃ v : R_159, ∃ N0 : ℕ, ∀ N, N0 ≤ N → k = v * gg N := by
  induction hk using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨g j, j, fun N hN => (gj_gg hj hN).symm⟩
  | zero => exact ⟨0, 0, fun N _ => by rw [zero_mul]⟩
  | add x y _ _ hx hy =>
      obtain ⟨v, N0, hv⟩ := hx
      obtain ⟨v', N0', hv'⟩ := hy
      exact ⟨v + v', max N0 N0', fun N hN => by
        rw [add_mul, ← hv N (le_of_max_le_left hN), ← hv' N (le_of_max_le_right hN)]⟩
  | smul r x _ hx =>
      obtain ⟨v, N0, hv⟩ := hx
      exact ⟨r * v, N0, fun N hN => by rw [smul_eq_mul, hv N hN, mul_assoc]⟩

theorem mul_g1_g2_of_mem_K {y : R_159} (hy : y * g 1 ∈ K) : y * g 1 * g 2 = 0 := by
  obtain ⟨v, N, hv⟩ := exists_of_mem_K hy
  have h1 : y * g 1 * gg N = 0 := by rw [hv N le_rfl, mul_assoc, gg_sq, mul_zero]
  have h2 : y * g 1 * gg N = y * g 1 * g 2 := by
    rw [gg, mul_add, ← mul_assoc, mul_assoc y (g 1) (z N), ← z_central N (g 1)]
    rw [show y * (z N * g 1) * g 1 = y * z N * (g 1 * g 1) by noncomm_ring, g_g_self, mul_zero,
      add_zero]
  rw [← h2, h1]

theorem repr_E4_ne_zero {a b c d W : Finset ℕ}
    (h : basis159.repr (E159 a * E159 b * E159 c * E159 d) W ≠ 0) : W = a ∪ b ∪ c ∪ d := by
  by_cases hd : Disjoint a b
  · obtain ⟨k, _, hk⟩ := E159_mul_of_disjoint hd
    rw [hk, smul_mul_assoc, smul_mul_assoc, map_smul, Finsupp.smul_apply] at h
    have h' : basis159.repr (E159 (a ∪ b) * E159 c * E159 d) W ≠ 0 := fun h0 =>
      h (by rw [h0, smul_zero])
    exact repr_E3_ne_zero h'
  · rw [E159_mul_of_not_disjoint hd, zero_mul, zero_mul, map_zero] at h
    exact absurd rfl h

theorem repr_E4_self {a b c d : Finset ℕ} (hab : Disjoint a b) (habc : Disjoint (a ∪ b) c)
    (habcd : Disjoint (a ∪ b ∪ c) d) :
    basis159.repr (E159 a * E159 b * E159 c * E159 d) (a ∪ b ∪ c ∪ d) ≠ 0 := by
  obtain ⟨k, hk0, hk⟩ := E159_mul_of_disjoint hab
  rw [hk, smul_mul_assoc, smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_ne_zero hk0 (repr_E3_self habc habcd)

end R_159

open R_159 R_159 in
/-- **`PROP_000108` (FI-injective) fails on the left for `RING_000159`**, the Grassmann algebra
`⋀(V)` with `dim V = ℵ₀` (mirror of the right-handed argument, with the completion replaced by
truncations).  With `z = ∑_{k ≥ 1} e₃ ⋯ e_{2k+2}` (central) and `g = e₂ + z e₁` (`g² = 0`), the
elements `x_j = e_j g` (`j ≥ 3`) are finite; on `T = Λ e₁ + Σ Λ x_j` the map
`y e₁ + k ↦ y e₁ e₂` is well defined (if `y e₁ ∈ Σ Λ x_j = (·) g` then `y e₁ g = 0`, i.e.
`y e₁ e₂ = 0`) with cyclic image `Λ e₁ e₂`.  An extension `t ↦ t d` would force `e₁(d - e₂) = 0`
and `x_j d = 0` for all `j`, and the coefficient of `e_j e₁ e₂ ⋯ e_{2M+4}` in `x_j d` is nonzero
for `j = 2M + 5`, `M` beyond the support of `d`. -/
@[dart_ring_property]
theorem not_P_108_left_R_159 : ¬ P_108.left R_159 := by
  classical
  intro hP
  set T : Ideal R_159 := Ideal.span {g 1} ⊔ K with hT
  have hdec : ∀ t ∈ T, ∃ p : R_159 × R_159, p.2 ∈ K ∧ p.1 * g 1 + p.2 = t := by
    intro t ht
    obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact ⟨(y, k), hk, rfl⟩
  have wd : ∀ y k y' k' : R_159, k ∈ K → k' ∈ K → y * g 1 + k = y' * g 1 + k' →
      y * g 1 * g 2 = y' * g 1 * g 2 := by
    intro y k y' k' hk hk' h
    have hmem : (y - y') * g 1 ∈ K := by
      have : (y - y') * g 1 = k' - k := by rw [sub_mul, sub_eq_sub_iff_add_eq_add, h, add_comm]
      rw [this]; exact K.sub_mem hk' hk
    have := mul_g1_g2_of_mem_K hmem
    rwa [sub_mul, sub_mul, sub_eq_zero] at this
  let α : T →ₗ[R_159] R_159 :=
    { toFun := fun t => (hdec t.val t.property).choose.1 * g 1 * g 2
      map_add' := fun t t' => by
        change (hdec (t + t').val (t + t').property).choose.1 * g 1 * g 2
          = (hdec t.val t.property).choose.1 * g 1 * g 2 + (hdec t'.val t'.property).choose.1 * g 1 * g 2
        obtain ⟨h1, h1'⟩ := (hdec (t + t').val (t + t').property).choose_spec
        obtain ⟨h2, h2'⟩ := (hdec t.val t.property).choose_spec
        obtain ⟨h3, h3'⟩ := (hdec t'.val t'.property).choose_spec
        rw [← add_mul, ← add_mul]
        refine wd _ _ _ _ h1 (K.add_mem h2 h3) ?_
        have h23 := congrArg₂ (· + ·) h2' h3'
        rw [h1', add_mul, Submodule.coe_add, ← h23]; abel
      map_smul' := fun r t => by
        change (hdec (r • t).val (r • t).property).choose.1 * g 1 * g 2
          = r * ((hdec t.val t.property).choose.1 * g 1 * g 2)
        obtain ⟨h1, h1'⟩ := (hdec (r • t).val (r • t).property).choose_spec
        obtain ⟨h2, h2'⟩ := (hdec t.val t.property).choose_spec
        rw [← mul_assoc, ← mul_assoc]
        refine wd _ _ _ _ h1 (K.mul_mem_left r h2) ?_
        rw [h1', mul_assoc, ← mul_add, h2']
        rfl }
  have hα : ∀ (y k : R_159) (hk : k ∈ K) (ht : y * g 1 + k ∈ T),
      α ⟨y * g 1 + k, ht⟩ = y * g 1 * g 2 := by
    intro y k hk ht
    obtain ⟨h1, h1'⟩ := (hdec (y * g 1 + k) ht).choose_spec
    exact wd _ _ _ _ h1 hk h1'
  have hrange : (LinearMap.range α).FG := by
    have : LinearMap.range α = Ideal.span {g 1 * g 2} := by
      apply le_antisymm
      · rintro _ ⟨t, rfl⟩
        exact Ideal.mem_span_singleton'.mpr ⟨(hdec t.val t.property).choose.1, by
          change _ = (hdec t.val t.property).choose.1 * g 1 * g 2; rw [mul_assoc]⟩
      · rw [Ideal.span_le]
        rintro _ rfl
        have hg1 : (1 : R_159) * g 1 + 0 ∈ T :=
          Submodule.mem_sup_left (by rw [one_mul, add_zero]; exact Ideal.mem_span_singleton_self _)
        refine ⟨⟨_, hg1⟩, ?_⟩
        rw [hα 1 0 K.zero_mem hg1, one_mul]
    rw [this]; exact Submodule.fg_span_singleton _
  obtain ⟨G, hG⟩ := hP T α hrange
  set d := G 1 with hd
  have hGt : ∀ t, G t = t * d := fun t => by
    rw [hd, ← smul_eq_mul, ← G.map_smul, smul_eq_mul, mul_one]
  -- `e₁ (d - e₂) = 0`
  have hg1T : (1 : R_159) * g 1 + 0 ∈ T :=
    Submodule.mem_sup_left (by rw [one_mul, add_zero]; exact Ideal.mem_span_singleton_self _)
  have h1 : g 1 * d = g 1 * g 2 := by
    have := hG _ hg1T
    rw [hα 1 0 K.zero_mem hg1T, hGt, one_mul, add_zero] at this
    simpa using this
  set u' := d - g 2 with hu'
  have hu'1 : g 1 * u' = 0 := by rw [hu', mul_sub, h1, sub_self]
  -- `x_j d = 0`
  have hxj : ∀ j, 3 ≤ j → xj j * d = 0 := by
    intro j hj
    have hT' : (0 : R_159) * g 1 + xj j ∈ T :=
      Submodule.mem_sup_right (by rw [zero_mul, zero_add]; exact Ideal.subset_span ⟨j, hj, rfl⟩)
    have := hG _ hT'
    rw [hα 0 (xj j) (Ideal.subset_span ⟨j, hj, rfl⟩) hT', hGt, zero_mul, zero_add, zero_mul]
      at this
    exact this
  set M := (basis159.repr u').support.sup fun s => s.sup id with hM
  set j := 2 * M + 5 with hj
  have hx := hxj j (by omega)
  have hexp : xj j * d = g j * g 2 * u' + ∑ k ∈ Finset.Icc 1 j, g j * zt k * g 1 * g 2 := by
    have hd' : d = g 2 + u' := by rw [hu']; abel
    have h1 : xj j * d = g j * (g 2 * g 2) + g j * g 2 * u' + g j * z j * g 1 * g 2
        + g j * z j * (g 1 * u') := by
      rw [xj, gg, hd']; noncomm_ring
    rw [h1, g_g_self, hu'1, z]
    simp only [mul_zero, zero_add, add_zero, Finset.mul_sum, Finset.sum_mul]
  rw [hexp] at hx
  set m : Finset ℕ := {j} ∪ Finset.Icc 3 (2 * (M + 1) + 2) ∪ {1} ∪ {2} with hm
  have hcoef := congrArg (fun x => basis159.repr x m) hx
  simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, map_zero,
    Finsupp.zero_apply] at hcoef
  have hfirst : basis159.repr (g j * g 2 * u') m = 0 := by
    conv_lhs => rw [← basis159_sum_repr u']
    rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply]
    by_contra hne
    have hne' : basis159.repr (E159 {j} * E159 {2} * E159 s) m ≠ 0 := by
      intro h0; exact hne (by rw [h0, smul_zero])
    have hWeq := repr_E3_ne_zero hne'
    have hmem : 2 * M + 4 ∈ m := by
      rw [hm]; simp only [Finset.mem_union, Finset.mem_Icc]; left; left; right; omega
    rw [hWeq] at hmem
    simp only [Finset.mem_union, Finset.mem_singleton] at hmem
    rcases hmem with (h | h) | h
    · omega
    · omega
    · have hle : 2 * M + 4 ≤ s.sup id := Finset.le_sup (f := id) h
      have hle2 : s.sup id ≤ M := Finset.le_sup (f := fun s => s.sup id) hs
      omega
  rw [hfirst, zero_add, Finset.sum_eq_single (M + 1)] at hcoef
  · refine repr_E4_self ?_ ?_ ?_ hcoef
    · simp [Finset.mem_Icc]; omega
    · simp; omega
    · simp [Finset.mem_Icc]; omega
  · intro k hk hne
    by_contra h0
    have hWeq := repr_E4_ne_zero h0
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmem1 : 2 * M + 4 ∈ m := by
      rw [hm]; simp only [Finset.mem_union, Finset.mem_Icc]; left; left; right; omega
    have hmem2 : 2 * k + 2 ∈ ({j} ∪ Finset.Icc 3 (2 * k + 2) ∪ {1} ∪ {2} : Finset ℕ) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; left; left; right; omega
    rw [hWeq] at hmem1
    rw [← hWeq, hm] at hmem2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hmem1 hmem2
    omega
  · intro h; simp [Finset.mem_Icc] at h; omega

end DartLean
