module

public import DartLean.Slop.Rings.R_161.RankCompletionRegular
public import DartLean.Slop.Rings.R_161.VonNeumannGeometry

@[expose] public section

/-!
# Principal left ideals of the rank-metric completion `RC k E` and von Neumann's `L^(∞)[E]`

For the concrete regular ring `RC k E` (the rank-metric completion of `lim→ M_{n_v}(E)`,
`DartLean/Slop/Regular/RankCompletion.lean`) we construct the "row-space" map
`Θ : RC k E → vNGeometry k E` into von Neumann's continuous geometry `L^(∞)[E]`
(`DartLean/Slop/Rings/R_161/R_161.lean`) and prove

* `Θ_le_iff`: `Θ x ≤ Θ y ↔ x ∈ RC · y` (i.e. `∃ r, r * y = x`);
* `Θ_surjective`: every point of `L^(∞)[E]` is some `Θ x`.

So `RC · x ↦ Θ x` is an order isomorphism from the principal left ideals of `RC k E` onto
`L^(∞)[E]` — the content of von Neumann's coordinatization of `L^(∞)` by the rank-completed
matrix ring (cf. K. R. Goodearl, *Von Neumann Regular Rings*, Pitman 1979, ch. 19, and J. von
Neumann, *Continuous Geometry*, Part II).

## The argument

* Finite level: `θ(A) = ` row space of `A` (`rs`).  `rs (A B) ≤ rs B`;
  `δ(rs A, rs B) ≤ 2 rk (A - B)` (`rs A ≤ rs B ⊔ rs (A - B)`); for an idempotent `F`,
  `rk (X - X F) + dim (rs F) ≤ dim (rs X ⊔ rs F)` (the rows of `X - X F` are killed by `F`, so
  independent of `rs F`); and, given an idempotent `E` with row space `U` and any subspace `V`,
  there is an idempotent `F` with row space `V` and `rk (E - F) ≤ dim (U ⊔ V) - dim (U ⊓ V)`
  (`exists_proj_near`: take `F` the projection onto `V` along a complement of `V` containing
  a complement `K₀` of `ker E ⊓ V` in `ker E`; `E - F` vanishes on `(U ⊓ V) ⊕ K₀`).
* `θ` is compatible with the block embeddings (`rowSpace_step`), so it descends to
  `θ : Lim k E → Lω k E`, 2-Lipschitz, and extends to `Θ` on the completions.
* `Θ (r x) ≤ Θ x` by density, giving `⇐` of `Θ_le_iff`.  For `⇒`, replace `y` by the idempotent
  `f = g y` (`y g y = y`), which has `Θ f = Θ y` and `RC f = RC y`; the rank inequality passes to
  the completion along idempotent approximations (`exists_idempotent_seq`, Goodearl 19.3):
  `NC (x - x f) + dimC (Θ f) ≤ dimC (Θ x ⊔ Θ f)`, so `Θ x ≤ Θ f` forces `x = x f`.
* Surjectivity: approximate `p` by `aₙ ∈ Lω` with `δ(aₙ, aₙ₊₁) ≤ 2⁻ⁿ⁻¹` and choose idempotents
  `eₙ ∈ Lim` with `θ eₙ = aₙ` and `N(eₙ - eₙ₊₁) ≤ δ(aₙ, aₙ₊₁)` (`exists_idem_θ_near`); they are
  Cauchy, and `Θ (lim eₙ) = lim aₙ = p`.
-/

namespace DartLean
namespace R_161

open RankCompletion R_161 Module
open scoped Matrix

universe u

/-! ## Linear algebra: moving a projection onto a nearby subspace -/

section Linear

variable {D : Type u} [DivisionRing D] {W : Type*} [AddCommGroup W] [Module D W]
  [FiniteDimensional D W]

theorem finrank_range_add_le_of_le_ker (g : W →ₗ[D] W) (S : Submodule D W)
    (h : S ≤ LinearMap.ker g) :
    finrank D (LinearMap.range g) + finrank D S ≤ finrank D W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := Submodule.finrank_mono h
  omega

theorem finrank_sup_of_inf_eq_bot {S T : Submodule D W} (h : S ⊓ T = ⊥) :
    finrank D ↥(S ⊔ T) = finrank D S + finrank D T := by
  have := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [h, finrank_bot, add_zero] at this
  exact this

/-- Given a projection `φ` (onto `U = range φ`) and a subspace `V`, there is a projection `ψ` onto
`V` with `dim range (φ - ψ) + dim (U ⊓ V) ≤ dim (U ⊔ V)`. -/
theorem exists_proj_near (φ : W →ₗ[D] W) (hφ : IsIdempotentElem φ) (V : Submodule D W) :
    ∃ ψ : W →ₗ[D] W, IsIdempotentElem ψ ∧ LinearMap.range ψ = V ∧
      finrank D (LinearMap.range (φ - ψ)) + finrank D ↥(LinearMap.range φ ⊓ V) ≤
        finrank D ↥(LinearMap.range φ ⊔ V) := by
  set U := LinearMap.range φ with hUdef
  set K := LinearMap.ker φ with hKdef
  have hU : ∀ u ∈ U, φ u = u := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun hφ.eq w
  have hUK : U ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxK⟩
    rw [Submodule.mem_bot, ← hU x hxU]
    exact hxK
  obtain ⟨C, hC⟩ := exists_isCompl (K ⊓ V)
  set K0 := C ⊓ K with hK0def
  have hK0V : K0 ⊓ V = ⊥ := by
    rw [eq_bot_iff, ← hC.inf_eq_bot]
    exact le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
      (inf_le_left.trans inf_le_left)
  have hKle : K ≤ (K ⊓ V) ⊔ K0 := by
    have : ((K ⊓ V) ⊔ C) ⊓ K = (K ⊓ V) ⊔ C ⊓ K := sup_inf_assoc_of_le C inf_le_left
    rw [hC.sup_eq_top, top_inf_eq] at this
    exact le_of_eq this
  obtain ⟨KF, hK0KF, hKF⟩ := (disjoint_iff.mpr hK0V).exists_isCompl
  set ψ := V.projection KF hKF.symm with hψdef
  refine ⟨ψ, Submodule.isIdempotentElem_projection _, Submodule.range_projection _, ?_⟩
  have hker : (U ⊓ V) ⊔ K0 ≤ LinearMap.ker (φ - ψ) := by
    refine sup_le ?_ ?_
    · rintro x ⟨hxU, hxV⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, hU x hxU,
        Submodule.projection_apply_of_mem_left _ hxV, sub_self]
    · intro x hx
      have hxK : x ∈ K := hx.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mem_ker.mp hxK,
        Submodule.projection_apply_of_mem_right _ (hK0KF hx), sub_self]
  have h1 := finrank_range_add_le_of_le_ker _ _ hker
  have h2 : finrank D ↥((U ⊓ V) ⊔ K0) = finrank D ↥(U ⊓ V) + finrank D K0 :=
    finrank_sup_of_inf_eq_bot (by
      rw [eq_bot_iff, ← hUK]
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  have h3 : finrank D K ≤ finrank D ↥(K ⊓ V) + finrank D K0 :=
    (Submodule.finrank_mono hKle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h4 := LinearMap.finrank_range_add_finrank_ker φ
  rw [← hUdef, ← hKdef] at h4
  have h5 : finrank D ↥(K ⊓ V) + finrank D ↥(U ⊓ V) ≤ finrank D V := by
    rw [← finrank_sup_of_inf_eq_bot (by
      rw [eq_bot_iff, ← hUK]
      exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left))]
    exact Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

end Linear

/-! ## Row spaces of square matrices -/

section Matrix

variable {D : Type u} [DivisionRing D] {m : Type*} [Fintype m] [DecidableEq m]

/-- The row space `{x ᵥ* A}` of a matrix, a left `D`-subspace (von Neumann's `L_n[𝔇]`). -/
abbrev rs (A : Matrix m m D) : Submodule D (m → D) := LinearMap.range A.vecMulLinear

theorem vecMulLinear_eq (A : Matrix m m D) : A.vecMulLinear = Matrix.toLinearMapRight' A := rfl

omit [DecidableEq m] in
theorem rs_mul_le (A B : Matrix m m D) : rs (A * B) ≤ rs B := by
  rw [rs, vecMulLinear_mul]
  exact LinearMap.range_comp_le_range _ _

omit [DecidableEq m] in
theorem rs_le_sup_sub (A B : Matrix m m D) : rs A ≤ rs B ⊔ rs (A - B) := by
  rintro _ ⟨x, rfl⟩
  have : x ᵥ* A = x ᵥ* B + x ᵥ* (A - B) := by rw [Matrix.vecMul_sub]; abel
  rw [Matrix.vecMulLinear_apply, this]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

omit [DecidableEq m] in
theorem rs_le_sup_sub' (A B : Matrix m m D) : rs B ≤ rs A ⊔ rs (A - B) := by
  rintro _ ⟨x, rfl⟩
  have : x ᵥ* B = x ᵥ* A + (-x) ᵥ* (A - B) := by
    rw [Matrix.neg_vecMul, Matrix.vecMul_sub]; abel
  rw [Matrix.vecMulLinear_apply, this]
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨-x, rfl⟩

omit [DecidableEq m] in
/-- `dim (rs A ⊔ rs B) ≤ dim (rs A ⊓ rs B) + 2 rk (A - B)`. -/
theorem finrank_sup_le_inf_add (A B : Matrix m m D) :
    finrank D ↥(rs A ⊔ rs B) ≤ finrank D ↥(rs A ⊓ rs B) + 2 * rk (A - B) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rs A) (rs B)
  have h2 : finrank D ↥(rs A ⊔ rs B) ≤ finrank D (rs B) + rk (A - B) :=
    (Submodule.finrank_mono (sup_le (rs_le_sup_sub A B) le_sup_left)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have h3 : finrank D ↥(rs A ⊔ rs B) ≤ finrank D (rs A) + rk (A - B) :=
    (Submodule.finrank_mono (sup_le le_sup_left (rs_le_sup_sub' A B))).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  unfold rk at h2 h3 ⊢
  omega

omit [DecidableEq m] in
/-- For an idempotent `F`: `rk (X - X F) + dim (rs F) ≤ dim (rs X ⊔ rs F)`. -/
theorem rk_sub_mul_add_le (X F : Matrix m m D) (hF : IsIdempotentElem F) :
    rk (X - X * F) + finrank D (rs F) ≤ finrank D ↥(rs X ⊔ rs F) := by
  have hdisj : rs (X - X * F) ⊓ rs F = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨z, rfl⟩, ⟨y, hy⟩⟩
    simp only [Matrix.vecMulLinear_apply] at hy ⊢
    rw [Submodule.mem_bot]
    have e1 : (y ᵥ* F) ᵥ* F = y ᵥ* F := by rw [Matrix.vecMul_vecMul, hF.eq]
    have e2 : (z ᵥ* (X - X * F)) ᵥ* F = 0 := by
      rw [Matrix.vecMul_vecMul, Matrix.sub_mul, mul_assoc, hF.eq, sub_self, Matrix.vecMul_zero]
    rw [← hy, ← e1, hy, e2]
  have hle : rs (X - X * F) ⊔ rs F ≤ rs X ⊔ rs F := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨z, rfl⟩
    have : z ᵥ* (X - X * F) = z ᵥ* X + (-(z ᵥ* X)) ᵥ* F := by
      rw [Matrix.vecMul_sub, Matrix.neg_vecMul, ← Matrix.vecMul_vecMul]; abel
    rw [Matrix.vecMulLinear_apply, this]
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨_, rfl⟩
  unfold rk
  rw [← finrank_sup_of_inf_eq_bot hdisj]
  exact Submodule.finrank_mono hle

omit [DecidableEq m] in
/-- Given an idempotent matrix `A` and a subspace `V`, an idempotent matrix `B` with row space
`V` and `rk (A - B) + dim (rs A ⊓ V) ≤ dim (rs A ⊔ V)`. -/
theorem exists_idem_near (A : Matrix m m D) (hA : IsIdempotentElem A)
    (V : Submodule D (m → D)) :
    ∃ B : Matrix m m D, IsIdempotentElem B ∧ rs B = V ∧
      rk (A - B) + finrank D ↥(rs A ⊓ V) ≤ finrank D ↥(rs A ⊔ V) := by
  classical
  have hφ : IsIdempotentElem A.vecMulLinear := by
    change A.vecMulLinear ∘ₗ A.vecMulLinear = A.vecMulLinear
    rw [← vecMulLinear_mul, hA.eq]
  obtain ⟨ψ, hψ, hψV, hψr⟩ := exists_proj_near A.vecMulLinear hφ V
  set B := LinearMap.toMatrixRight' ψ with hBdef
  have hB : B.vecMulLinear = ψ := LinearMap.toMatrixRight'.symm_apply_apply ψ
  refine ⟨B, ?_, by rw [rs, hB, hψV], ?_⟩
  · refine Matrix.toLinearMapRight'.injective ?_
    rw [← vecMulLinear_eq, ← vecMulLinear_eq, vecMulLinear_mul, hB]
    exact hψ.eq
  · have : (A - B).vecMulLinear = A.vecMulLinear - ψ := by
      rw [vecMulLinear_eq, map_sub, ← vecMulLinear_eq, ← vecMulLinear_eq, hB]
    unfold rk
    rw [this]
    exact hψr

end Matrix

/-! ## The row-space map on the direct limit -/

section Lim

variable (k : ℕ → ℕ) (D : Type u) [DivisionRing D]

theorem rs_trans (v w : ℕ) (h : v ≤ w) (A : Mat k D v) :
    rs (trans k D v w h A) = transL k D v w h (rs A) := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
      rw [show trans k D v (w + 1) (hw.trans w.le_succ) = (step k D w).comp (trans k D v w hw)
        from BlockDoubling.tower_succ (step k D) v w hw _, RingHom.comp_apply, rs,
        rowSpace_step, ← rs, ih, transL_succ k D v w hw]
      rfl

/-- The row-space map `θ : lim→ M_{n_v}(D) → L^(ω)[D]`. -/
noncomputable def θ : Lim k D → Lω k D :=
  DirectLimit.lift _ (fun v A ↦ ιω k D v (rs A)) (fun v w h A ↦ by
    rw [rs_trans, ιω_transL])

variable {k D}

@[simp] theorem θ_ιL (v : ℕ) (A : Mat k D v) : θ k D (ιL k D v A) = ιω k D v (rs A) := rfl

theorem θ_mul_le (a b : Lim k D) : θ k D (a * b) ≤ θ k D b := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k D a b
  rw [← map_mul, θ_ιL, θ_ιL]
  exact ιω_mono v (rs_mul_le A B)

variable [Fact (∀ v, 0 < k v)]

theorem dist_ιω (v : ℕ) (a b : L k D v) :
    dist (ιω k D v a) (ιω k D v b) =
      ((finrank D ↥(a ⊔ b) : ℝ) - finrank D ↥(a ⊓ b)) / nv k v := by
  rw [R_161.dist_eq, ← ιω_sup, ← ιω_inf, dimω_ιω, dimω_ιω, dimL, dimL, sub_div]

theorem dist_θ_le (a b : Lim k D) : dist (θ k D a) (θ k D b) ≤ 2 * Nlim k D (a - b) := by
  obtain ⟨v, A, B, rfl, rfl⟩ := exists_ιL₂ k D a b
  rw [← map_sub, θ_ιL, θ_ιL, Nlim_ιL, dist_ιω, Nm, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := finrank_sup_le_inf_add A B
  have : (finrank D ↥(rs A ⊔ rs B) : ℝ) ≤ finrank D ↥(rs A ⊓ rs B) + 2 * rk (A - B) := by
    exact_mod_cast this
  linarith

theorem lipschitz_θ : LipschitzWith 2 (θ k D) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [RankCompletion.dist_eq]
  exact_mod_cast dist_θ_le a b

theorem Nlim_sub_mul_add_le (x f : Lim k D) (hf : IsIdempotentElem f) :
    Nlim k D (x - x * f) + dimω k D (θ k D f) ≤ dimω k D (θ k D x ⊔ θ k D f) := by
  obtain ⟨v, X, F, rfl, rfl⟩ := exists_ιL₂ k D x f
  have hF : IsIdempotentElem F := ιL_injective k D v (by rw [map_mul]; exact hf)
  rw [← map_mul, ← map_sub, θ_ιL, θ_ιL, ← ιω_sup, dimω_ιω, dimω_ιω, Nlim_ιL, Nm, dimL, dimL,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast rk_sub_mul_add_le X F hF

/-- Given an idempotent `x` of the direct limit and a point `b` of `L^(ω)`, an idempotent `y`
with `θ y = b` and `N(x - y) ≤ δ(θ x, b)`. -/
theorem exists_idem_θ_near (x : Lim k D) (hx : IsIdempotentElem x) (b : Lω k D) :
    ∃ y : Lim k D, IsIdempotentElem y ∧ θ k D y = b ∧ Nlim k D (x - y) ≤ dist (θ k D x) b := by
  obtain ⟨v, A, rfl⟩ := exists_ιL k D x
  obtain ⟨w, c, rfl⟩ := exists_ιω b
  set u := max v w
  rw [← ιL_trans k D v u (le_max_left v w) A, ← ιω_transL w u (le_max_right v w) c]
  set A' := trans k D v u (le_max_left v w) A
  set c' := transL k D w u (le_max_right v w) c
  have hA' : IsIdempotentElem A' := ιL_injective k D u (by
    rw [map_mul, ιL_trans]; exact hx)
  obtain ⟨B, hB, hBc, hBr⟩ := exists_idem_near A' hA' c'
  refine ⟨ιL k D u B, ?_, ?_, ?_⟩
  · change ιL k D u B * ιL k D u B = ιL k D u B
    rw [← map_mul, hB.eq]
  · rw [θ_ιL, hBc]
  · rw [← map_sub, θ_ιL, Nlim_ιL, dist_ιω, Nm]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : ((rk (A' - B) : ℕ) : ℝ) + finrank D ↥(rs A' ⊓ c') ≤ finrank D ↥(rs A' ⊔ c') := by
      exact_mod_cast hBr
    linarith

end Lim

/-! ## The completion -/

section Completion

variable (k : ℕ → ℕ) (D : Type u) [DivisionRing D] [Fact (∀ v, 0 < k v)]

open UniformSpace

/-- The row-space map on the completion, `Θ : RC k D → L^(∞)[D]`. -/
noncomputable def Θ : RC k D → vNGeometry k D := Completion.map (θ k D)

variable {k D}

theorem Θ_coe (a : Lim k D) : Θ k D a = (θ k D a : vNGeometry k D) :=
  Completion.map_coe lipschitz_θ.uniformContinuous a

theorem continuous_Θ : Continuous (Θ k D) := Completion.continuous_map

theorem Θ_mul_le (r x : RC k D) : Θ k D (r * x) ≤ Θ k D x := by
  rw [vNGeometry.le_iff_sup_eq]
  induction r, x using Completion.induction_on₂ with
  | hp =>
      exact isClosed_eq
        (vNGeometry.continuous_sup (continuous_Θ.comp (continuous_fst.mul continuous_snd))
          (continuous_Θ.comp continuous_snd)) (continuous_Θ.comp continuous_snd)
  | ih a b =>
      rw [← Completion.coe_mul, Θ_coe, Θ_coe, ← vNGeometry.coe_sup, sup_eq_right.mpr
        (θ_mul_le a b)]

/-- The rank inequality in the completion: for an idempotent `f`,
`NC (x - x f) + dimC (Θ f) ≤ dimC (Θ x ⊔ Θ f)`. -/
theorem NC_sub_mul_add_le (x f : RC k D) (hf : IsIdempotentElem f) :
    NC k D (x - x * f) + vNGeometry.dimC k D (Θ k D f) ≤
      vNGeometry.dimC k D (Θ k D x ⊔ Θ k D f) := by
  obtain ⟨a, ha⟩ := exists_seq_tendsto_coe k D x
  obtain ⟨g, hg, hgl⟩ := exists_idempotent_seq k D hf
  have hlim := ha.prodMk_nhds hgl
  have hL : Continuous fun p : RC k D × RC k D ↦
      NC k D (p.1 - p.1 * p.2) + vNGeometry.dimC k D (Θ k D p.2) :=
    ((continuous_NC k D).comp (continuous_fst.sub (continuous_fst.mul continuous_snd))).add
      (vNGeometry.continuous_dimC.comp (continuous_Θ.comp continuous_snd))
  have hR : Continuous fun p : RC k D × RC k D ↦
      vNGeometry.dimC k D (Θ k D p.1 ⊔ Θ k D p.2) :=
    vNGeometry.continuous_dimC.comp (vNGeometry.continuous_sup (continuous_Θ.comp continuous_fst)
      (continuous_Θ.comp continuous_snd))
  refine le_of_tendsto_of_tendsto' ((hL.tendsto _).comp hlim) ((hR.tendsto _).comp hlim)
    fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [← Completion.coe_mul, ← Completion.coe_sub, NC_coe, Θ_coe, Θ_coe, ← vNGeometry.coe_sup,
    vNGeometry.dimC_coe, vNGeometry.dimC_coe]
  exact Nlim_sub_mul_add_le (a n) (g n) (hg n)

/-- **Order embedding**: `Θ x ≤ Θ y` iff `x` lies in the principal left ideal `RC · y`. -/
theorem Θ_le_iff (x y : RC k D) : Θ k D x ≤ Θ k D y ↔ ∃ r, r * y = x := by
  constructor
  · intro hxy
    obtain ⟨g, hg⟩ := isVonNeumannRegular_RC k D y
    set f := g * y with hfdef
    have hf : IsIdempotentElem f := by
      change g * y * (g * y) = g * y
      rw [show g * y * (g * y) = g * (y * g * y) by noncomm_ring, ← hg]
    have hyf : y * f = y := by rw [hfdef, ← mul_assoc, ← hg]
    have hΘ : Θ k D f = Θ k D y :=
      le_antisymm (Θ_mul_le g y) (hyf ▸ Θ_mul_le y f)
    have key := NC_sub_mul_add_le x f hf
    rw [hΘ, sup_eq_right.mpr hxy, ← hΘ, add_le_iff_nonpos_left] at key
    have h0 : x - x * f = 0 :=
      (NC_eq_zero_iff k D _).mp (le_antisymm key (NC_nonneg k D _))
    refine ⟨x * g, ?_⟩
    rw [mul_assoc, ← hfdef]
    exact (sub_eq_zero.mp h0).symm
  · rintro ⟨r, rfl⟩
    exact Θ_mul_le r y

/-- **Surjectivity**: every point of von Neumann's `L^(∞)[D]` is the "row space" `Θ x` of some
element (indeed of a limit of idempotents) of `RC k D`. -/
theorem Θ_surjective : Function.Surjective (Θ k D) := by
  intro p
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / 4 / 2 ^ n := fun n ↦ by positivity
  choose a ha using fun n : ℕ ↦
    (Completion.denseRange_coe (α := Lω k D)).exists_dist_lt p (hε n)
  have hstep : ∀ n, dist (a n) (a (n + 1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    rw [← Completion.dist_eq]
    have h1 := ha n
    have h2 := ha (n + 1)
    have h3 := dist_triangle_left ((a n : vNGeometry k D)) (a (n + 1) : vNGeometry k D) p
    rw [pow_succ] at h2
    have : (1 : ℝ) / 4 / (2 ^ n * 2) = 1 / 8 / 2 ^ n := by field_simp; norm_num
    have h4 : (1 : ℝ) / 4 / 2 ^ n + 1 / 8 / 2 ^ n ≤ 1 / 2 / 2 ^ n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  choose F hF1 hF2 hF3 using fun (x : Lim k D) (hx : IsIdempotentElem x) (b : Lω k D) ↦
    exists_idem_θ_near x hx b
  let s : (n : ℕ) → {e : Lim k D // IsIdempotentElem e ∧ θ k D e = a n} := fun n ↦
    Nat.rec ⟨F 0 IsIdempotentElem.zero (a 0), hF1 _ _ _, hF2 _ _ _⟩
      (fun n q ↦ ⟨F q.val q.property.1 (a (n + 1)), hF1 _ _ _, hF2 _ _ _⟩) n
  have hs : ∀ n, (s (n + 1)).val = F (s n).val (s n).property.1 (a (n + 1)) := fun n ↦ rfl
  have hcauchy : CauchySeq (fun n ↦ (s n).val) := by
    refine cauchySeq_of_le_geometric_two (C := 1) fun n ↦ ?_
    rw [RankCompletion.dist_eq, hs]
    refine (hF3 _ _ _).trans ?_
    rw [(s n).property.2]
    have := hstep n
    linarith
  have hcauchy' : CauchySeq (fun n ↦ ((s n).val : RC k D)) :=
    hcauchy.map (Completion.uniformContinuous_coe _)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy'
  have hp : Filter.Tendsto (fun n ↦ ((a n : Lω k D) : vNGeometry k D)) Filter.atTop (nhds p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (ha n).le) ?_
    have : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / 4 * (1 / 2) ^ n) Filter.atTop
        (nhds (1 / 4 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at this
    refine this.congr fun n ↦ ?_
    field_simp
    rw [← mul_pow]; norm_num
  refine ⟨y, tendsto_nhds_unique ((continuous_Θ.tendsto y).comp hy) (hp.congr fun n ↦ ?_)⟩
  simp only [Function.comp_apply]
  rw [Θ_coe, (s n).property.2]

end Completion

end R_161
end DartLean
