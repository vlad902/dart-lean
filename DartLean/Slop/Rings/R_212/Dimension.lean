module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_212.Properties
public import DartLean.Slop.Dimension.KrullDimTopOfOrderValuation
public import DartLean.Slop.Rings.R_212.WeakGlobalDim
public import DartLean.Slop.Dimension.GlobalDimNonReduced
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000212` has cardinality `max ℵ₀ #K`** (`DIM_000003`).  `R_212` is a localization of a
quotient of `K[xₙ, yₙ | n ∈ ℕ]`, so `#R_212 ≤ max ℵ₀ #K`; conversely `K` embeds, and `R_212` is
infinite because it has a regular non-unit (`not_P_83_left_R_212`). -/
@[dart_ring_fact]
theorem R_212_card_eq (prm : R_212.Param.{u}) : Cardinal.mk (R_212 prm) = max ℵ₀ (#prm.K) := by
  have : Infinite (R_212 prm) :=
    CardFam.infinite_of_not_forall_regular_isUnit fun h => not_P_83_left_R_212 prm h
  refine CardFam.mk_eq_max_of_le ((algebraMap (R_212Base prm) (R_212 prm)).comp
    ((π_212 prm).comp MvPolynomial.C)) ?_
  refine (IsLocalization.cardinalMk_le (S_212 prm)).trans ?_
  exact (mk_le_of_surjective (π_212_surjective prm)).trans CardFam.mk_mvPolynomial_le₀

namespace R_212

open MvPolynomial

variable (prm : R_212.Param.{u})

/-- `ψₖ : K[X, Y] → K[X, Y]`: kill every `Xₙ` and every `Yₙ` with `n ≥ k`. -/
noncomputable def ψ (k : ℕ) : R_212Poly prm →ₐ[prm.K] R_212Poly prm :=
  aeval (Sum.elim (fun _ => 0) fun n => if n < k then X (.inr n) else 0)

theorem I_212_le_ker_ψ (k : ℕ) : I_212 prm ≤ RingHom.ker (ψ prm k).toRingHom := by
  rw [I_212, Ideal.span_le]
  rintro _ ⟨i, n, -, rfl⟩
  simp [ψ]

/-- `ψₖ` descended to `R_0`. -/
noncomputable def χ (k : ℕ) : R_212Base prm →+* R_212Poly prm :=
  Ideal.Quotient.lift (I_212 prm) (ψ prm k).toRingHom fun _ h => I_212_le_ker_ψ prm k h

/-- `Pₖ = ker χₖ = (x₀, x₁, …, y_k, y_{k+1}, …)`, a prime of `R_0`. -/
noncomputable def P (k : ℕ) : Ideal (R_212Base prm) := RingHom.ker (χ prm k)

instance P_isPrime (k : ℕ) : (P prm k).IsPrime := RingHom.ker_isPrime _

theorem ψ_comp_ψ (k : ℕ) : (ψ prm k).comp (ψ prm (k + 1)) = ψ prm k := by
  refine MvPolynomial.algHom_ext fun i => ?_
  rcases i with n | n
  · simp [ψ]
  · simp only [AlgHom.comp_apply, ψ, aeval_X, Sum.elim_inr]
    by_cases h1 : n < k
    · simp only [show n < k + 1 by omega, ↓reduceIte, aeval_X]; simp [h1]
    · by_cases h2 : n < k + 1
      · simp only [h2, ↓reduceIte, aeval_X]; simp [h1]
      · simp only [h2, h1, ↓reduceIte, map_zero]

theorem P_succ_le (k : ℕ) : P prm (k + 1) ≤ P prm k := by
  intro a ha
  obtain ⟨f, rfl⟩ := π_212_surjective prm a
  change ψ prm (k + 1) f = 0 at ha
  change ψ prm k f = 0
  rw [← ψ_comp_ψ, AlgHom.comp_apply, ha, map_zero]

theorem y_mem_P (k : ℕ) : y_212 prm k ∈ P prm k := by
  change ψ prm k (X (.inr k)) = 0
  simp [ψ]

theorem y_notMem_P_succ (k : ℕ) : y_212 prm k ∉ P prm (k + 1) := by
  change ¬ ψ prm (k + 1) (X (.inr k)) = 0
  simp [ψ, X_ne_zero]

/-- `Pₖ ⊆ M`: `evM = eval 0 ∘ χₖ`. -/
theorem P_le_M (k : ℕ) : P prm k ≤ M_212 prm := by
  intro a ha
  rw [M_212_eq_ker, RingHom.mem_ker]
  obtain ⟨f, rfl⟩ := π_212_surjective prm a
  change ψ prm k f = 0 at ha
  have : (eval (0 : ℕ ⊕ ℕ → prm.K)).comp (ψ prm k).toRingHom = eval 0 := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [ψ]) fun i => ?_
    rcases i with n | n
    · simp [ψ]
    · by_cases h : n < k <;> simp [ψ, h]
  rw [evM_212_π, ← this, RingHom.comp_apply]
  change eval 0 (ψ prm k f) = 0
  rw [ha, map_zero]

theorem disjoint_P (k : ℕ) : Disjoint (S_212 prm : Set (R_212Base prm)) (P prm k) := by
  rw [coe_S_212, Set.disjoint_compl_left_iff_subset]
  exact fun x hx => Or.inl (P_le_M prm k hx)

end R_212

/-- **`ringKrullDim R_212 = ⊤`** (`DIM_000001`): the primes
`Pₖ = (x₀, x₁, …, y_k, y_{k+1}, …) ⊆ M` of `R_0` (kernels of `R_0 → K[y₀, …, y_{k-1}]`) form an
infinite strictly decreasing chain `P₀ ⊋ P₁ ⊋ ⋯` (`y_k ∈ Pₖ ∖ P_{k+1}`), all inside `M` hence
disjoint from `R_0 ∖ (M ∪ Q)`, so they survive in the localization `R_212`. -/
@[dart_ring_fact]
theorem R_212_krullDim_eq (prm : R_212.Param.{u}) : ringClassicalKrullDim (R_212 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  let L := fun k => (R_212.P prm k).map (algebraMap (R_212Base prm) (R_212 prm))
  have hcomap : ∀ k, (L k).comap (algebraMap (R_212Base prm) (R_212 prm)) = R_212.P prm k :=
    fun k => IsLocalization.under_map_of_isPrime_disjoint (S_212 prm) (R_212 prm)
      (R_212.P_isPrime prm k) (R_212.disjoint_P prm k)
  refine ringKrullDim_eq_top_of_strictAnti L (fun k => IsLocalization.isPrime_of_isPrime_disjoint
    (S_212 prm) (R_212 prm) _ (R_212.P_isPrime prm k) (R_212.disjoint_P prm k)) fun k => ?_
  refine lt_of_le_of_ne (Ideal.map_mono (R_212.P_succ_le prm k)) fun h => ?_
  apply R_212.y_notMem_P_succ prm k
  rw [← hcomap (k + 1), h, hcomap k]
  exact R_212.y_mem_P prm k

open R_212 R_212 in
/-- **`w.gl.dim R_212 = ∞`** (`DIM_000005`).  For each `n`, let `U ⊆ R_0` be the elements that
become units in `L = K'[Y₀, …, Y_{n-1}]_{(Y₀, …, Y_{n-1})}`, `K' = K(Y_n, Y_{n+1}, …)`, under
`R_0 → L` (`xₖ ↦ 0`, `Y_j ↦ Y_j` for `j < n`, `Y_j ↦ Y_j ∈ K'` for `j ≥ n`).  Then `L` is the
localization of `R_0` at `U` (`isLocalization_U`: each `y_m - 1`, `m ≥ n`, becomes a unit, and
it kills `x₀, …, x_m`), and `U ⊇ R_0 ∖ (M ∪ Q)` (`S_212_le_U`), so `L` is a localization of
`R_212`.  `L` is regular local of dimension `≥ n` (`R_212.le_globalDimension`), and
weak global dimension does not increase under localization. -/
@[dart_ring_fact]
theorem R_212_weakGlobalDim_eq (prm : R_212.Param.{u}) : weakGlobalDim (R_212 prm) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_natCast_ge_of_ne_top hne
  let n := m + 1
  let _ : Algebra (R_212Base prm) (L prm n) := (G prm n).toAlgebra
  have := isLocalization_U prm n
  let _ : Algebra (R_212 prm) (L prm n) := IsLocalization.localizationAlgebraOfSubmonoidLe
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  have := IsLocalization.localization_isScalarTower_of_submonoid_le
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  let V := (U prm n).map (algebraMap (R_212Base prm) (R_212 prm))
  have : IsLocalization V (L prm n) := IsLocalization.isLocalization_of_submonoid_le
    (R_212 prm) (L prm n) (S_212 prm) (U prm n) (S_212_le_U prm n)
  let ψ : Localization V ≃+* L prm n :=
    (IsLocalization.algEquiv V (Localization V) (L prm n)).toRingEquiv
  have hwl : weakGlobalDim (Localization V) ≤ m := weakGlobalDim_localization_le V hm
  have : IsNoetherianRing (Localization V) := isNoetherianRing_of_ringEquiv _ ψ.symm
  rw [← globalDimension_eq_weakGlobalDim, globalDimension_eq_of_ringEquiv ψ] at hwl
  have h := (le_globalDimension (K' prm) n).trans hwl
  norm_cast at h
  omega

/-- **DART's `DIM_000004` for `RING_000212`: `∞`** (`w.gl.dim ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_212_globalDimension_eq (prm : R_212.Param.{u}) : globalDimension.{u} (R_212 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_212_weakGlobalDim_eq prm)

/-- **DART's `DIM_000004` (right) for `RING_000212`: `∞`** (`R_212` is commutative). -/
@[dart_ring_fact]
theorem R_212_globalDimension_op_eq (prm : R_212.Param.{u}) :
    globalDimension.{u} (R_212 prm)ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite (R_212 prm)),
    R_212_globalDimension_eq]

end DartLean
