module

public import DartLean.Slop.Rings.R_159.Properties
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.RingTheorems.T_567
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_159 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_159`) and of characteristic zero (it receives a ring map from `ℚ`). -/
@[dart_ring_fact]
theorem R_159_card_eq : Cardinal.mk R_159 = Cardinal.aleph0 := by
  have : Countable R_159 := P_149_R_159
  exact mk_eq_aleph0_of_ratHom (algebraMap ℚ (ExteriorAlgebra ℚ V_159))

/-- **DART's `DIM_000001` for `RING_000159`: `0`.**  The Grassmann algebra is 2-primal
(`P_34_R_159`) and strongly π-regular (local with nil Jacobson radical, `T_567`), so every prime
is minimal (`ringClassicalKrullDim_eq_zero_of_P_34_of_P_45`). -/
@[dart_ring_fact]
theorem R_159_krullDim_eq : ringClassicalKrullDim R_159 = 0 :=
  ringClassicalKrullDim_eq_zero_of_P_34_of_P_45 P_34_R_159 (T_567 ⟨P_23_R_159, P_22_R_159⟩)

/-- **`l.ann(e₀) = ⋀(V)·e₀`**: if `x e₀ = 0` then every monomial of `x` contains `e₀`. -/
theorem R_159_eq_mul_g0_of_mul_g0_eq_zero {x : R_159} (h : x * g159 0 = 0) :
    ∃ u, x = u * g159 0 := by
  classical
  have hcoef : ∀ s, 0 ∉ s → basis159.repr x s = 0 := by
    intro s hs
    obtain ⟨c, hc, hcm⟩ := E159_mul_of_disjoint (s := s) (t := {0})
      (Finset.disjoint_singleton_right.mpr hs)
    have hexp : basis159.repr (x * g159 0) (s ∪ {0}) = basis159.repr x s * c := by
      conv_lhs => rw [← basis159_sum_repr x]
      rw [g159_eq_E159, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single s]
      · rw [smul_mul_assoc, map_smul, hcm, map_smul, repr_E159]; simp [mul_comm]
      · intro t _ hts
        rw [smul_mul_assoc, map_smul, Finsupp.smul_apply]
        by_cases h0t : 0 ∈ t
        · rw [E159_mul_of_not_disjoint (Finset.not_disjoint_iff.mpr ⟨0, h0t, by simp⟩)]
          simp
        · rw [repr_E_mul_E159_eq_zero, smul_zero]
          intro heq
          apply hts
          ext i
          by_cases hi : i = 0
          · subst hi; simp [hs, h0t]
          · have := congrArg (i ∈ ·) heq
            exact (by simpa [hi] using this : i ∈ s ↔ i ∈ t).symm
      · intro hs'
        rw [Finsupp.notMem_support_iff.mp hs', zero_smul, zero_mul, map_zero,
          Finsupp.zero_apply]
    rw [h, map_zero, Finsupp.zero_apply] at hexp
    exact (mul_eq_zero.mp hexp.symm).resolve_right hc
  have hsplit : ∀ s : Finset ℕ, 0 ∈ s → ∃ r : R_159, r * g159 0 = E159 s := by
    intro s hs
    obtain ⟨r, hr⟩ := E159_union_mem_span (s := s.erase 0) (t := {0}) (by simp)
    refine ⟨r, ?_⟩
    rw [g159_eq_E159, hr, Finset.union_comm, Finset.singleton_union, Finset.insert_erase hs]
  refine ⟨∑ s ∈ (basis159.repr x).support, basis159.repr x s •
      (if hs : 0 ∈ s then (hsplit s hs).choose else 0), ?_⟩
  rw [Finset.sum_mul]
  conv_lhs => rw [← basis159_sum_repr x]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h0 : 0 ∈ s := by
    by_contra h0
    exact (Finsupp.mem_support_iff.mp hs) (hcoef s h0)
  simp only [h0, ↓reduceDIte]
  rw [smul_mul_assoc, (hsplit s h0).choose_spec]

/-- `e₀ ∉ e₀ ⋀(V) e₀`: the right side lies in degree `≥ 2`. -/
theorem R_159_g0_mul_mul_g0_ne (u : R_159) : g159 0 * (u * g159 0) ≠ g159 0 := by
  intro h
  have h1 : g159 0 ∈ U159 1 := by rw [g159_eq_E159]; exact E159_mem_U159 (by simp)
  have h2 : g159 0 * (u * g159 0) ∈ U159 (1 + 1) :=
    U159_mul h1 (U159_mul_left u h1)
  rw [h, mem_U159_iff] at h2
  have := h2 {0} (by simp)
  rw [g159_eq_E159, repr_E159] at this
  simp at this

/-- **`DIM_000005` for `RING_000159`: weak global dimension `∞`.**  `e₀² = 0` and
`l.ann(e₀) = ⋀(V) e₀`, so `⋀(V) e₀ ≅ ⋀(V) ⧸ ⋀(V) e₀` reproduces itself; it is not flat since
`e₀ ∉ e₀ ⋀(V) e₀`. -/
@[dart_ring_fact]
theorem R_159_weakGlobalDim_eq : weakGlobalDim R_159 = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_mul_self_eq_zero
    (by rw [g159]; exact ExteriorAlgebra.ι_sq_zero _)
    (fun _ hz => R_159_eq_mul_g0_of_mul_g0_eq_zero hz) R_159_g0_mul_mul_g0_ne

/-- **`DIM_000004` (left) for `RING_000159`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_159_globalDimension_eq : globalDimension.{0} R_159 = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top R_159_weakGlobalDim_eq

/-- **`DIM_000004` (right) for `RING_000159`: global dimension `∞`**, by the reversal
anti-automorphism (`R_159_antiAutomorphic`). -/
@[dart_ring_fact]
theorem R_159_globalDimension_op_eq : globalDimension.{0} R_159ᵐᵒᵖ = ⊤ := by
  obtain ⟨e⟩ := R_159_antiAutomorphic
  rw [← globalDimension_eq_of_ringEquiv e, R_159_globalDimension_eq]

end DartLean
