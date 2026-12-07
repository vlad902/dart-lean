module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Algebra.Module.Torsion.Basic
public import DartLean.Slop.RingProperties.P_138.Def

@[expose] public section

namespace DartLean

/-! # `C([0,1], ℝ)` is not universally Japanese (lemma CONV)

A finite-type domain algebra over `C = C([0,1], ℝ)` that is not even N-1, following lemma CONV, set up directly on `[0,1]`.

**Data.**  Index set `J = ℕ × ℕ`.  Put `θᵢ = 1/(i+2)`, `wᵢ = 3/2 + sin(θᵢ)/2 ∈ [1,2]` (pairwise
distinct), `κ(t) = 3/2 + sin(1/t)/2` and `x_{ij} = 1/(θᵢ + 2π(i+j+1)) ∈ (0,1)`, so that
`κ(x_{ij}) = wᵢ` and `x_{ij} → 0` along every column (`j → ∞`).  Let `U` be an ultrafilter on `J`
all of whose members have infinitely many infinite columns (it exists since the sets with only
finitely many infinite columns form a proper ideal).  `F = ℝ^J/U` is an ordered field and
`φ : C → F`, `f ↦ [f(x_{ij})]`, a ring hom.

**The algebra.**  `bₘ = [w_i^{1/m}] ∈ F`, `z = b₁`, `A = C[z] ⊆ F` (finite type, a domain).
In `K = Frac A`, `βₘ = φ(gₘ)/φ(e)` with `e(t) = t` and `gₘ(t) = t·κ(t)^{1/m}` (both continuous on
`[0,1]`) maps to `bₘ` under `ι : K ↪ F`, so `βₘ^m = z` and every `βₘ` is integral over `A`.

**Not N-1.**  Suppose the integral closure `N` of `A` in `K` is a finite `A`-module.
* Every element of `A` is bounded in `F` (`|a| ≤ C`), hence so is every element integral over `A`
  (Cauchy's root bound), so `ι(N)` is bounded.
* `m = M₀·A` (`M₀ = {f | f 0 = 0}`): every `a ∈ m` has `|a| ≤ φ(H)` with `H ∈ C`, `H(0) = 0`;
  `A/m` is a quotient of `ℝ[X]`, hence Noetherian; so `N/mN` is a Noetherian `A`-module.
* The chain `A[β_{k!}] + mN` stabilizes: `β_{(M+1)!} = y + ε` with `y ∈ A[β_{M!}]` and `ε ∈ mN`.
  Mapping to `F`: on a set `S ∈ U`, `wᵢ^{1/(M+1)!} = Σₗ Qₗ(x_{ij}) wᵢ^{l/M!} + εᵢⱼ` with
  `|εᵢⱼ| ≤ H(x_{ij})`.  Letting `j → ∞` in each of the infinitely many infinite columns of `S`
  gives `u = q(u^{M+1})` for infinitely many `u = wᵢ^{1/(M+1)!}`, where `q = Σ Qₗ(0) Xˡ`.  So
  `X = q(X^{M+1})` in `ℝ[X]`, impossible (no `X¹` term on the right).
-/

open Filter Topology Set
open scoped unitInterval

namespace R_130.UnitIntervalUJ

/-! ### The data -/

/-- The index set. -/
abbrev J := ℕ × ℕ

/-- `θᵢ = 1/(i+2)`. -/
noncomputable def θ (i : ℕ) : ℝ := 1 / ((i : ℝ) + 2)

/-- The column values `wᵢ = 3/2 + sin(θᵢ)/2`. -/
noncomputable def w (i : ℕ) : ℝ := 3 / 2 + Real.sin (θ i) / 2

/-- `κ(t) = 3/2 + sin(1/t)/2`. -/
noncomputable def κ (t : ℝ) : ℝ := 3 / 2 + Real.sin (1 / t) / 2

theorem θ_pos (i : ℕ) : 0 < θ i := by unfold θ; positivity

theorem θ_le (i : ℕ) : θ i ≤ 1 / 2 := by
  unfold θ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem θ_injective : Function.Injective θ := by
  intro i j h
  unfold θ at h
  have h' : (i : ℝ) + 2 = (j : ℝ) + 2 := by
    have hi : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    field_simp at h
    linarith
  exact_mod_cast (add_right_cancel h')

theorem w_injective : Function.Injective w := by
  intro i j h
  unfold w at h
  have hs : Real.sin (θ i) = Real.sin (θ j) := by linarith
  have hmem : ∀ k, θ k ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k =>
    ⟨by linarith [θ_pos k, Real.pi_pos], by linarith [θ_le k, Real.two_le_pi]⟩
  exact θ_injective (Real.strictMonoOn_sin.injOn (hmem i) (hmem j) hs)

theorem one_le_κ (t : ℝ) : 1 ≤ κ t := by
  unfold κ; linarith [Real.neg_one_le_sin (1 / t)]

theorem κ_le_two (t : ℝ) : κ t ≤ 2 := by
  unfold κ; linarith [Real.sin_le_one (1 / t)]

theorem one_le_w (i : ℕ) : 1 ≤ w i := by
  unfold w; linarith [Real.neg_one_le_sin (θ i)]

theorem w_le_two (i : ℕ) : w i ≤ 2 := by
  unfold w; linarith [Real.sin_le_one (θ i)]

/-- The real points `x_{ij} = 1/(θᵢ + 2π(i+j+1))`. -/
noncomputable def xr (ij : J) : ℝ := 1 / (θ ij.1 + ((ij.1 + ij.2 + 1 : ℕ) : ℝ) * (2 * Real.pi))

theorem xr_pos (ij : J) : 0 < xr ij := by
  unfold xr
  have := θ_pos ij.1
  positivity

theorem xr_le_one (ij : J) : xr ij ≤ 1 := by
  unfold xr
  rw [div_le_one (by have := θ_pos ij.1; positivity)]
  have h1 : (1 : ℝ) ≤ ((ij.1 + ij.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  nlinarith [θ_pos ij.1, Real.two_le_pi]

/-- `κ(x_{ij}) = wᵢ`. -/
theorem κ_xr (ij : J) : κ (xr ij) = w ij.1 := by
  unfold κ w xr
  rw [one_div_one_div, Real.sin_add_nat_mul_two_pi]

/-- Along a column, `x_{ij} → 0`. -/
theorem tendsto_xr (i : ℕ) : Tendsto (fun j : ℕ => xr (i, j)) atTop (𝓝 0) := by
  have hden : Tendsto (fun j : ℕ => θ i + ((i + j + 1 : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    refine Tendsto.atTop_mul_const (by positivity) ?_
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun j => show id j ≤ i + j + 1 by simp only [id]; omega) tendsto_id)
  refine hden.inv_tendsto_atTop.congr fun j => ?_
  simp [xr]

/-- The points of `[0,1]`. -/
noncomputable def x (ij : J) : I := ⟨xr ij, (xr_pos ij).le, xr_le_one ij⟩

/-! ### The ultrafilter -/

/-- A set is *small* if only finitely many of its columns are infinite. -/
def Small (S : Set J) : Prop := {i | {j | (i, j) ∈ S}.Infinite}.Finite

theorem Small.mono {S T : Set J} (h : Small T) (hST : S ⊆ T) : Small S :=
  Set.Finite.subset h fun _ hi => hi.mono fun _ hj => hST hj

theorem Small.union {S T : Set J} (hS : Small S) (hT : Small T) : Small (S ∪ T) := by
  refine (Set.Finite.union hS hT).subset fun i hi => ?_
  by_contra hc
  have h1 : {j | (i, j) ∈ S}.Finite := Set.not_infinite.mp fun h => hc (Or.inl h)
  have h2 : {j | (i, j) ∈ T}.Finite := Set.not_infinite.mp fun h => hc (Or.inr h)
  exact hi ((h1.union h2).subset fun j hj => hj)

theorem not_small_univ : ¬ Small (univ : Set J) := by
  intro h
  refine Set.infinite_univ (α := ℕ) (h.subset fun _ _ => ?_)
  simpa using Set.infinite_univ (α := ℕ)

/-- The filter of sets with small complement. -/
def bigFilter : Filter J where
  sets := {S | Small Sᶜ}
  univ_sets := by
    change Small univᶜ
    rw [compl_univ]
    simp [Small]
  sets_of_superset := fun hS hST => Small.mono hS (compl_subset_compl.mpr hST)
  inter_sets := fun hS hT => by
    change Small (_ ∩ _)ᶜ
    rw [compl_inter]
    exact hS.union hT

instance : NeBot bigFilter := by
  rw [neBot_iff]
  intro h
  have : (∅ : Set J) ∈ bigFilter := h ▸ Filter.mem_bot
  change Small ∅ᶜ at this
  rw [compl_empty] at this
  exact not_small_univ this

/-- The ultrafilter. -/
noncomputable def U : Ultrafilter J := Ultrafilter.of bigFilter

/-- **Every member of `U` has infinitely many infinite columns.** -/
theorem not_small_of_mem {S : Set J} (hS : S ∈ U) : ¬ Small S := by
  intro hsmall
  have hc : Sᶜ ∈ U := Ultrafilter.of_le bigFilter (show Small Sᶜᶜ by rwa [compl_compl])
  exact (Ultrafilter.compl_notMem_iff.mpr hS) hc

/-! ### The ultrapower field and the algebra `A` -/

/-- The ultrapower field `ℝ^J/U`. -/
abbrev F := Germ (U : Filter J) ℝ

/-- Evaluation at the points `x_{ij}`. -/
noncomputable def evx : C(I, ℝ) →+* (J → ℝ) where
  toFun f ij := f (x ij)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `φ : C → F`, `f ↦ [f(x_{ij})]`. -/
noncomputable def φ : C(I, ℝ) →+* F := (Germ.coeRingHom (U : Filter J)).comp evx

theorem φ_apply (f : C(I, ℝ)) : φ f = ((fun ij => f (x ij) : J → ℝ) : F) := rfl

noncomputable instance algF : Algebra C(I, ℝ) F := φ.toAlgebra

theorem algebraMap_eq : algebraMap C(I, ℝ) F = φ := rfl

/-- `bₘ = [wᵢ^{1/m}]`. -/
noncomputable def bfun (m : ℕ) (ij : J) : ℝ := w ij.1 ^ ((m : ℝ)⁻¹)

/-- `bₘ = [wᵢ^{1/m}]`. -/
noncomputable def b (m : ℕ) : F := ((bfun m : J → ℝ) : F)

/-- `z = b₁ = [wᵢ]`. -/
noncomputable def z : F := b 1

/-- The finite-type `C`-algebra `A = C[z] ⊆ F`. -/
noncomputable def A : Subalgebra C(I, ℝ) F := Algebra.adjoin C(I, ℝ) {z}

instance : Algebra.FiniteType C(I, ℝ) A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton z)

theorem bfun_pow (m : ℕ) (hm : m ≠ 0) (ij : J) : bfun m ij ^ m = w ij.1 := by
  unfold bfun
  exact Real.rpow_inv_natCast_pow (by linarith [one_le_w ij.1]) hm

theorem b_pow (m : ℕ) (hm : m ≠ 0) : b m ^ m = z := by
  unfold z b
  rw [← Germ.coe_pow]
  congr 1
  funext ij
  rw [Pi.pow_apply, bfun_pow m hm, bfun, Nat.cast_one, inv_one, Real.rpow_one]

theorem bfun_fact_succ (k : ℕ) (ij : J) :
    bfun (k + 1).factorial ij ^ (k + 1) = bfun k.factorial ij := by
  unfold bfun
  have hw : 0 ≤ w ij.1 := by linarith [one_le_w ij.1]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

theorem b_fact_succ (k : ℕ) : b (k + 1).factorial ^ (k + 1) = b k.factorial := by
  unfold b
  rw [← Germ.coe_pow]
  congr 1
  funext ij
  rw [Pi.pow_apply, bfun_fact_succ]

/-! ### The functions `e`, `gₘ` -/

theorem rpow_κ_le (m : ℕ) (s : ℝ) : κ s ^ ((m : ℝ)⁻¹) ≤ 2 := by
  have h0 : 0 ≤ (m : ℝ)⁻¹ := by positivity
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  calc κ s ^ ((m : ℝ)⁻¹) ≤ 2 ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by linarith [one_le_κ s]) (κ_le_two s) h0
    _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 := Real.rpow_one 2

/-- `Gₘ(s) = s·κ(s)^{1/m}`. -/
noncomputable def Gm (m : ℕ) (s : ℝ) : ℝ := s * κ s ^ ((m : ℝ)⁻¹)

theorem continuous_Gm (m : ℕ) : Continuous (Gm m) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · have h0 : Gm m 0 = 0 := by simp [Gm]
    rw [ContinuousAt, h0]
    have hb : ∀ t, ‖Gm m t‖ ≤ 2 * ‖t‖ := by
      intro t
      rw [Gm, norm_mul, mul_comm]
      have hp : 0 ≤ κ t ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg (by linarith [one_le_κ t]) _
      rw [Real.norm_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (rpow_κ_le m t) (norm_nonneg _)
    refine squeeze_zero_norm hb ?_
    simpa using ((continuous_norm (E := ℝ)).const_mul (2 : ℝ)).tendsto 0
  · have hinv : ContinuousAt (fun t : ℝ => 1 / t) s := continuousAt_const.div continuousAt_id hs
    have hκ : ContinuousAt κ s :=
      continuousAt_const.add ((Real.continuous_sin.continuousAt.comp hinv).div_const 2)
    exact continuousAt_id.mul
      (hκ.rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (one_le_κ s)))))

/-- `gₘ(t) = t·κ(t)^{1/m}` on `[0,1]`. -/
noncomputable def g (m : ℕ) : C(I, ℝ) := ⟨fun t => Gm m t, (continuous_Gm m).comp continuous_subtypeVal⟩

/-- `e(t) = t`. -/
noncomputable def e : C(I, ℝ) := ⟨fun t => (t : ℝ), continuous_subtypeVal⟩

theorem φ_g (m : ℕ) : φ (g m) = φ e * b m := by
  rw [φ_apply, φ_apply, b, ← Germ.coe_mul]
  congr 1
  funext ij
  simp only [g, e, ContinuousMap.coe_mk, Gm, Pi.mul_apply, bfun]
  rw [show ((x ij : I) : ℝ) = xr ij from rfl, κ_xr]

theorem φ_e_ne_zero : φ e ≠ 0 := by
  intro h
  rw [φ_apply, ← Germ.coe_zero, Germ.coe_eq] at h
  obtain ⟨ij, hij⟩ := h.exists
  exact (xr_pos ij).ne' hij

/-! ### The fraction field `K` and the integral elements `βₘ` -/

/-- The fraction field of `A`. -/
abbrev K := FractionRing A

/-- The embedding `ι : K → F`. -/
noncomputable def ι : K →ₐ[A] F :=
  IsFractionRing.liftAlgHom (g := Algebra.ofId A F) Subtype.val_injective

theorem ι_algebraMap (a : A) : ι (algebraMap A K a) = (a : F) :=
  IsFractionRing.lift_algebraMap (g := (Algebra.ofId A F).toRingHom) Subtype.val_injective _

theorem ι_injective : Function.Injective ι := ι.toRingHom.injective

/-- `z` as an element of `A`. -/
noncomputable def zA : A := ⟨z, Algebra.subset_adjoin rfl⟩

/-- `βₘ = gₘ/e ∈ K`. -/
noncomputable def β (m : ℕ) : K :=
  algebraMap A K (algebraMap C(I, ℝ) A (g m)) / algebraMap A K (algebraMap C(I, ℝ) A e)

theorem ι_β (m : ℕ) : ι (β m) = b m := by
  rw [β, map_div₀, ι_algebraMap, ι_algebraMap]
  change φ (g m) / φ e = b m
  rw [φ_g, mul_div_cancel_left₀ _ φ_e_ne_zero]

theorem β_pow (m : ℕ) (hm : m ≠ 0) : β m ^ m = algebraMap A K zA := by
  apply ι_injective
  rw [map_pow, ι_β, ι_algebraMap, b_pow m hm]
  rfl

theorem β_fact_succ (k : ℕ) : β (k + 1).factorial ^ (k + 1) = β k.factorial := by
  apply ι_injective
  rw [map_pow, ι_β, ι_β, b_fact_succ]

theorem isIntegral_β (m : ℕ) (hm : m ≠ 0) : IsIntegral A (β m) :=
  IsIntegral.of_pow (Nat.pos_of_ne_zero hm) (β_pow m hm ▸ isIntegral_algebraMap)

/-! ### Bounded elements of `F` -/

/-- Cauchy's root bound in an ordered field. -/
theorem abs_le_of_pow_add_sum_eq_zero {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (v : L) (n : ℕ) (c : ℕ → L) (C : L) (hC0 : 0 ≤ C) (hC : ∀ i < n, |c i| ≤ C)
    (h : v ^ n + ∑ i ∈ Finset.range n, c i * v ^ i = 0) : |v| ≤ 1 + n * C := by
  by_contra hlt
  push Not at hlt
  have hv1 : 1 < |v| := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  have hsum : |v| ^ n ≤ n * C * |v| ^ (n - 1) := by
    have h1 : |v| ^ n = |∑ i ∈ Finset.range n, c i * v ^ i| := by
      rw [← abs_pow, eq_neg_of_add_eq_zero_left h, abs_neg]
    rw [h1]
    calc |∑ i ∈ Finset.range n, c i * v ^ i| ≤ ∑ i ∈ Finset.range n, |c i * v ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, C * |v| ^ (n - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hi' := Finset.mem_range.mp hi
          exact mul_le_mul (hC i hi') (pow_le_pow_right₀ hv1.le (by omega)) (by positivity) hC0
      _ = n * C * |v| ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < |v| ^ (n - 1) := by positivity
  have : |v| ^ n = |v| * |v| ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [this] at hsum
  have h2 : |v| ≤ n * C := le_of_mul_le_mul_right hsum hpos
  linarith

/-- An element of `F` bounded by a natural number. -/
def Bdd (v : F) : Prop := ∃ n : ℕ, |v| ≤ n

theorem Bdd.add {u v : F} (hu : Bdd u) (hv : Bdd v) : Bdd (u + v) := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hv
  exact ⟨n + m, by push_cast; exact (abs_add_le u v).trans (add_le_add hn hm)⟩

theorem Bdd.mul {u v : F} (hu : Bdd u) (hv : Bdd v) : Bdd (u * v) := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨m, hm⟩ := hv
  exact ⟨n * m, by rw [abs_mul]; push_cast; exact mul_le_mul hn hm (abs_nonneg _) (by positivity)⟩

theorem abs_coe (f : J → ℝ) : |(f : F)| = ((fun ij => |f ij|) : J → ℝ) := by
  rw [Germ.abs_def, Germ.map_coe]
  rfl

theorem coe_le_coe {f f' : J → ℝ} (h : ∀ ij, f ij ≤ f' ij) : (f : F) ≤ (f' : F) :=
  Germ.coe_le.mpr (Eventually.of_forall h)

theorem bdd_coe (f : J → ℝ) (n : ℕ) (h : ∀ ij, |f ij| ≤ n) : Bdd (f : F) :=
  ⟨n, by rw [abs_coe]; exact coe_le_coe h⟩

theorem bdd_φ (c : C(I, ℝ)) : Bdd (φ c) :=
  bdd_coe _ ⌈‖c‖⌉₊ fun ij => (by
    rw [← Real.norm_eq_abs]
    exact (c.norm_coe_le_norm (x ij)).trans (Nat.le_ceil _))

theorem bdd_z : Bdd z :=
  bdd_coe _ 2 fun ij => by
    rw [bfun, Nat.cast_one, inv_one, Real.rpow_one, abs_of_nonneg (by linarith [one_le_w ij.1])]
    exact_mod_cast w_le_two ij.1

theorem bdd_of_mem_A (a : A) : Bdd (a : F) := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem v hv => change Bdd v; rw [Set.mem_singleton_iff.mp hv]; exact bdd_z
  | algebraMap c => exact bdd_φ c
  | add u v _ _ hu hv => exact hu.add hv
  | mul u v _ _ hu hv => exact hu.mul hv

/-- **Elements integral over `A` are bounded.** -/
theorem bdd_of_isIntegral {v : F} (hv : IsIntegral A v) : Bdd v := by
  obtain ⟨p, hp, hpv⟩ := hv
  set n := p.natDegree
  choose B hB using fun i => bdd_of_mem_A (p.coeff i)
  set C : ℕ := ∑ i ∈ Finset.range n, B i
  have hsum : v ^ n + ∑ i ∈ Finset.range n, ((p.coeff i : A) : F) * v ^ i = 0 := by
    have := hpv
    rw [hp.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at this
    simpa [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] using this
  refine ⟨1 + n * C, ?_⟩
  have hle := abs_le_of_pow_add_sum_eq_zero v n (fun i => ((p.coeff i : A) : F)) (C : F)
    (by positivity) (fun i hi => (hB i).trans (by
      exact_mod_cast Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi))) hsum
  push_cast
  exact hle

/-! ### The ideal `m = M₀·A` -/

/-- The maximal ideal `M₀ = {f | f 0 = 0}` of `C`. -/
noncomputable def M0 : Ideal C(I, ℝ) := RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ (0 : I)).toRingHom

theorem mem_M0 {f : C(I, ℝ)} : f ∈ M0 ↔ f 0 = 0 := Iff.rfl

/-- `m = M₀·A`. -/
noncomputable def m : Ideal A := Ideal.map (algebraMap C(I, ℝ) A) M0

/-- `v` is dominated by `φ(H)` for some `H ∈ M₀`. -/
def Nul (v : F) : Prop := ∃ H : C(I, ℝ), H 0 = 0 ∧ |v| ≤ φ H

theorem Nul.zero : Nul 0 := ⟨0, rfl, by rw [abs_zero, map_zero]⟩

theorem Nul.add {u v : F} (hu : Nul u) (hv : Nul v) : Nul (u + v) := by
  obtain ⟨H, hH, hu⟩ := hu
  obtain ⟨H', hH', hv⟩ := hv
  exact ⟨H + H', by simp [hH, hH'], by rw [map_add]; exact (abs_add_le u v).trans (add_le_add hu hv)⟩

theorem Nul.bdd_mul {u v : F} (hu : Bdd u) (hv : Nul v) : Nul (u * v) := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨H, hH, hv⟩ := hv
  refine ⟨(n : C(I, ℝ)) * H, by simp [hH], ?_⟩
  rw [abs_mul, map_mul, map_natCast]
  exact mul_le_mul hn hv (abs_nonneg _) (by positivity)

theorem nul_φ {h : C(I, ℝ)} (hh : h ∈ M0) : Nul (φ h) := by
  refine ⟨⟨fun t => |h t|, h.continuous.abs⟩, by simp [mem_M0.mp hh], ?_⟩
  rw [φ_apply, φ_apply, abs_coe]
  rfl

theorem nul_of_mem_m {a : A} (ha : a ∈ m) : Nul (a : F) := by
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨h, hh, rfl⟩ := hv
    exact nul_φ hh
  | zero => exact Nul.zero
  | add u v _ _ hu hv => exact hu.add hv
  | smul c v _ hv => exact Nul.bdd_mul (bdd_of_mem_A c) hv

/-- **`A/m` is Noetherian**: it is a quotient of `ℝ[X]` (`f ≡ f(0)` mod `M₀`, `X ↦ z`). -/
theorem isNoetherianRing_quot : IsNoetherianRing (A ⧸ m) := by
  let : CommRing (A ⧸ m) := Ideal.Quotient.commRing m
  set ψ : Polynomial ℝ →+* A ⧸ m := Polynomial.eval₂RingHom
    ((Ideal.Quotient.mk m).comp ((algebraMap C(I, ℝ) A).comp (algebraMap ℝ C(I, ℝ))))
    (Ideal.Quotient.mk m zA)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨a⟩
    obtain ⟨a, ha⟩ := a
    induction ha using Algebra.adjoin_induction with
    | mem v hv =>
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨Polynomial.X, by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; rfl⟩
    | algebraMap c =>
      refine ⟨Polynomial.C (c 0), ?_⟩
      simp only [ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.coe_comp,
        Function.comp_apply]
      change Ideal.Quotient.mk m _ = Ideal.Quotient.mk m _
      rw [Ideal.Quotient.eq]
      have hmem : algebraMap ℝ C(I, ℝ) (c 0) - c ∈ M0 := by
        rw [mem_M0]
        simp only [ContinuousMap.sub_apply, ContinuousMap.algebraMap_apply, smul_eq_mul, mul_one, sub_self]
      have := Ideal.mem_map_of_mem (algebraMap C(I, ℝ) A) hmem
      rw [RingHom.map_sub] at this
      exact this
    | add u v hu hv ihu ihv =>
      obtain ⟨p, hp⟩ := ihu
      obtain ⟨q, hq⟩ := ihv
      exact ⟨p + q, by rw [ψ.map_add, hp, hq]; rfl⟩
    | mul u v hu hv ihu ihv =>
      obtain ⟨p, hp⟩ := ihu
      obtain ⟨q, hq⟩ := ihv
      exact ⟨p * q, by rw [ψ.map_mul, hp, hq]; rfl⟩
  exact isNoetherianRing_of_surjective _ _ ψ hsurj

/-! ### `A` is not N-1 -/

theorem Nul.mul_bdd {u v : F} (hu : Nul u) (hv : Bdd v) : Nul (u * v) := by
  rw [mul_comm]
  exact Nul.bdd_mul hv hu

/-- Polynomial evaluation in coordinates. -/
theorem eval₂_φ_coe (Q : Polynomial C(I, ℝ)) (f : J → ℝ) :
    Q.eval₂ φ (f : F) = ((fun ij => ∑ l ∈ Finset.range (Q.natDegree + 1),
      Q.coeff l (x ij) * f ij ^ l : J → ℝ) : F) := by
  have hfun : (fun ij => ∑ l ∈ Finset.range (Q.natDegree + 1), Q.coeff l (x ij) * f ij ^ l) =
      ∑ l ∈ Finset.range (Q.natDegree + 1), evx (Q.coeff l) * f ^ l := by
    funext ij
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rfl
  rw [Polynomial.eval₂_eq_sum_range, hfun]
  change _ = Germ.coeRingHom (U : Filter J) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_pow]
  rfl

/-- `ι` maps `A[βₙ]` into `C[bₙ]`. -/
theorem ι_mem_adjoin (n : ℕ) (hn : n ≠ 0) {v : K} (hv : v ∈ Algebra.adjoin A {β n}) :
    ι v ∈ Algebra.adjoin C(I, ℝ) ({b n} : Set F) := by
  have hz : z ∈ Algebra.adjoin C(I, ℝ) ({b n} : Set F) := by
    have h1 : b n ∈ Algebra.adjoin C(I, ℝ) ({b n} : Set F) := Algebra.subset_adjoin rfl
    have h2 := Subalgebra.pow_mem _ h1 n
    rwa [b_pow n hn] at h2
  have hle : Algebra.adjoin C(I, ℝ) ({z} : Set F) ≤ Algebra.adjoin C(I, ℝ) ({b n} : Set F) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hz)
  have hA : ∀ a : A, (a : F) ∈ Algebra.adjoin C(I, ℝ) ({b n} : Set F) := fun a => hle a.property
  induction hv using Algebra.adjoin_induction with
  | mem v hv =>
    rw [Set.mem_singleton_iff.mp hv, ι_β]
    exact Algebra.subset_adjoin rfl
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact hA a
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

/-- Noetherianity descends along a surjective `π : R → S` acting compatibly on `M`. -/
theorem isNoetherian_of_surjective_compat {R S M : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (hsur : Function.Surjective π) [AddCommGroup M] [Module R M]
    [Module S M] (hc : ∀ (r : R) (x : M), π r • x = r • x) [IsNoetherian S M] :
    IsNoetherian R M := by
  refine ⟨fun p => ?_⟩
  let p' : Submodule S M :=
    { carrier := p
      add_mem' := p.add_mem
      zero_mem' := p.zero_mem
      smul_mem' := fun c x hx => by
        obtain ⟨r, rfl⟩ := hsur c
        rw [hc]
        exact p.smul_mem r hx }
  obtain ⟨X, hX⟩ := IsNoetherian.noetherian p'
  refine ⟨X, le_antisymm (Submodule.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
  · have : x ∈ p' := hX ▸ Submodule.subset_span hx
    exact this
  · have hx' : x ∈ Submodule.span S X := hX ▸ hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ => add_mem) (fun c y _ hy => ?_) hx'
    obtain ⟨r, rfl⟩ := hsur c
    rw [hc]
    exact Submodule.smul_mem _ r hy

/-- **Abstract stabilization.**  If `N` is a finite `A`-subalgebra of `L` containing a sequence
`βₖ` with `βₖ ∈ A[βₖ₊₁]`, and `A/m` is Noetherian, then for some `k ≥ 1`,
`βₖ₊₁ = y + ε` with `y ∈ A[βₖ]` and `ε ∈ m·N`. -/
theorem exists_approx_general {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    (m : Ideal R) [IsNoetherianRing (R ⧸ m)] (N : Subalgebra R L) [Module.Finite R N]
    (β : ℕ → L) (hβN : ∀ k, β k ∈ N) (hmono : ∀ k, β k ∈ Algebra.adjoin R {β (k + 1)}) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ y ∈ Algebra.adjoin R {β k}, ∃ e ∈ (m • ⊤ : Submodule R N),
      β (k + 1) = y + (e : L) := by
  have : Module.Finite (R ⧸ m) (N ⧸ (m • ⊤ : Submodule R N)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  have : IsNoetherian R (N ⧸ (m • ⊤ : Submodule R N)) := by
    refine isNoetherian_of_surjective_compat (S := R ⧸ m) (Ideal.Quotient.mk m)
      Ideal.Quotient.mk_surjective fun r v => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact Module.Quotient.mk_smul_mk _ _ r v
  let S : ℕ → Submodule R N := fun k =>
    Submodule.comap N.val.toLinearMap (Subalgebra.toSubmodule (Algebra.adjoin R {β k}))
  have hSmono : Monotone S := by
    refine monotone_nat_of_le_succ fun k => Submodule.comap_mono ?_
    change Algebra.adjoin R {β k} ≤ Algebra.adjoin R {β (k + 1)}
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hmono k))
  let c : ℕ →o Submodule R (N ⧸ (m • ⊤ : Submodule R N)) :=
    ⟨fun k => (S k).map (m • ⊤ : Submodule R N).mkQ, fun _ _ h => Submodule.map_mono (hSmono h)⟩
  obtain ⟨M, hM⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) c
  have hck : c (M + 1 + 1) = c (M + 1) := (hM _ (by omega)).symm.trans (hM _ (by omega))
  let β' : N := ⟨β (M + 1 + 1), hβN _⟩
  have hβ'S : β' ∈ S (M + 1 + 1) := Algebra.subset_adjoin rfl
  have hmem : (m • ⊤ : Submodule R N).mkQ β' ∈ c (M + 1) := hck ▸ Submodule.mem_map_of_mem hβ'S
  obtain ⟨y, hyS, hy⟩ := Submodule.mem_map.mp hmem
  have hε : β' - y ∈ (m • ⊤ : Submodule R N) := by
    rw [← Submodule.neg_mem_iff, neg_sub]
    exact (Submodule.Quotient.eq _).mp hy
  refine ⟨M + 1, by omega, y, hyS, β' - y, hε, ?_⟩
  change β (M + 1 + 1) = (y : L) + ((β' : L) - y)
  rw [add_sub_cancel]

/-- `exists_approx_general` with the error term pushed along `ι : L → E`, where it is controlled
by predicates `Bd`, `Nl` on `E` (stated generically to keep elaboration cheap). -/
private theorem exists_approx_abstract {R L E : Type*} [CommRing R] [CommRing L] [Algebra R L]
    [CommRing E] [Algebra R E] (m : Ideal R) [IsNoetherianRing (R ⧸ m)]
    (hfin : Module.Finite R (integralClosure R L)) (ι : L →ₐ[R] E) (Bd Nl : E → Prop)
    (hadd : ∀ u v, Nl u → Nl v → Nl (u + v))
    (hmul : ∀ a ∈ m, ∀ v, Bd v → Nl (algebraMap R E a * v))
    (hbdd : ∀ v : L, IsIntegral R v → Bd (ι v))
    (β : ℕ → L) (hβ : ∀ k, IsIntegral R (β k))
    (hmono : ∀ k, β k ∈ Algebra.adjoin R {β (k + 1)}) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ y : L, y ∈ Algebra.adjoin R {β k} ∧ Nl (ι (β (k + 1) - y)) := by
  have hnul : ∀ v ∈ (m • ⊤ : Submodule R (integralClosure R L)), Nl (ι (v : L)) := by
    intro v hv
    refine Submodule.smul_induction_on hv (fun a ha v _ => ?_) (fun u v hu hv => ?_)
    · change Nl (ι (a • (v : L)))
      rw [map_smul, Algebra.smul_def]
      exact hmul a ha _ (hbdd _ v.property)
    · change Nl (ι ((u : L) + v))
      rw [map_add]
      exact hadd _ _ hu hv
  obtain ⟨k, hk, y, hy, e, he, hβ'⟩ := exists_approx_general m (integralClosure R L) β hβ hmono
  refine ⟨k, hk, y, hy, ?_⟩
  change β (k + 1) = y + (e : L) at hβ'
  rw [hβ', add_sub_cancel_left]
  exact hnul e he

/-- The approximation step for `A`. -/
theorem exists_approx (hfin : Module.Finite A (integralClosure A K)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ y : K, y ∈ Algebra.adjoin A {β k.factorial} ∧
      Nul (ι (β (k + 1).factorial - y)) := by
  have := isNoetherianRing_quot
  exact exists_approx_abstract m hfin ι Bdd Nul (fun _ _ => Nul.add)
    (fun _ ha _ hv => Nul.mul_bdd (nul_of_mem_m ha) hv)
    (fun _ hv => bdd_of_isIntegral (hv.map ι))
    (fun k => β k.factorial) (fun k => isIntegral_β _ (Nat.factorial_ne_zero k)) fun k => by
      change β k.factorial ∈ Algebra.adjoin A {β (k + 1).factorial}
      rw [← β_fact_succ k]
      exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton A _) _

/-- Column limit: along an infinite set of `j`, the identity passes to the limit `j → ∞`, giving
`u = q(u^{k+1})` with `q = Q(0)`. -/
theorem isRoot_of_column (k : ℕ) (Q : Polynomial C(I, ℝ)) (H : C(I, ℝ)) (hH0 : H 0 = 0)
    (εf : J → ℝ) (i : ℕ) (T : Set ℕ) (hT : T.Infinite)
    (hTeq : ∀ j ∈ T, w i ^ (((k + 1).factorial : ℕ) : ℝ)⁻¹ =
      (∑ l ∈ Finset.range (Q.natDegree + 1),
        Q.coeff l (x (i, j)) * (w i ^ ((k.factorial : ℕ) : ℝ)⁻¹) ^ l) + εf (i, j))
    (hTle : ∀ j ∈ T, |εf (i, j)| ≤ H (x (i, j))) :
    (Polynomial.X - Polynomial.expand ℝ (k + 1)
      (Q.map (ContinuousMap.evalAlgHom ℝ ℝ (0 : I)).toRingHom)).IsRoot
      (w i ^ (((k + 1).factorial : ℕ) : ℝ)⁻¹) := by
  have hne : NeBot (atTop ⊓ 𝓟 T) :=
    frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hT)
  have hinS : ∀ᶠ j in atTop ⊓ 𝓟 T, j ∈ T := mem_inf_of_right (mem_principal_self T)
  have hx : Tendsto (fun j : ℕ => x (i, j)) (atTop ⊓ 𝓟 T) (𝓝 0) :=
    (tendsto_subtype_rng.mpr (tendsto_xr i)).mono_left inf_le_left
  have hε0 : Tendsto (fun j : ℕ => εf (i, j)) (atTop ⊓ 𝓟 T) (𝓝 0) := by
    have hH : Tendsto (fun j : ℕ => H (x (i, j))) (atTop ⊓ 𝓟 T) (𝓝 0) := by
      have := (H.continuous.tendsto 0).comp hx
      rw [hH0] at this
      exact this
    refine squeeze_zero_norm' ?_ hH
    filter_upwards [hinS] with j hj
    exact hTle j hj
  set c0 : ℝ := w i ^ ((k.factorial : ℕ) : ℝ)⁻¹
  set u : ℝ := w i ^ (((k + 1).factorial : ℕ) : ℝ)⁻¹
  have hsum : Tendsto (fun j : ℕ => (∑ l ∈ Finset.range (Q.natDegree + 1),
      Q.coeff l (x (i, j)) * c0 ^ l) + εf (i, j)) (atTop ⊓ 𝓟 T)
      (𝓝 ((∑ l ∈ Finset.range (Q.natDegree + 1), Q.coeff l 0 * c0 ^ l) + 0)) :=
    (tendsto_finsetSum _ fun l _ =>
      (((Q.coeff l).continuous.tendsto 0).comp hx).mul tendsto_const_nhds).add hε0
  have hconst : Tendsto (fun j : ℕ => (∑ l ∈ Finset.range (Q.natDegree + 1),
      Q.coeff l (x (i, j)) * c0 ^ l) + εf (i, j)) (atTop ⊓ 𝓟 T) (𝓝 u) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinS] with j hj
    exact hTeq j hj
  have heq := tendsto_nhds_unique hconst hsum
  rw [add_zero] at heq
  have hc0 : u ^ (k + 1) = c0 := bfun_fact_succ k (i, 0)
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.expand_eval, hc0,
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, sub_eq_zero]
  exact heq

/-- **The integral closure of `A` in its fraction field is not a finite `A`-module.** -/
theorem not_finite_integralClosure : ¬ Module.Finite A (integralClosure A K) := by
  intro hfin
  obtain ⟨k, hk, y, hy, H, hH0, hHε⟩ := exists_approx hfin
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial C(I, ℝ), Q.eval₂ φ (b k.factorial) = ι y := by
    have h := ι_mem_adjoin k.factorial (Nat.factorial_ne_zero k) hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨Q, hQ⟩ := h
    exact ⟨Q, hQ⟩
  obtain ⟨εf, hεf⟩ := Quotient.exists_rep (ι (β (k + 1).factorial - y))
  have hεf' : ((εf : J → ℝ) : F) = ι (β (k + 1).factorial - y) := hεf
  have hid : b (k + 1).factorial = Q.eval₂ φ (b k.factorial) + ι (β (k + 1).factorial - y) := by
    rw [hQ, ← map_add, add_sub_cancel, ι_β]
  rw [b, b, eval₂_φ_coe, ← hεf', ← Germ.coe_add, Germ.coe_eq] at hid
  rw [← hεf', abs_coe, φ_apply, Germ.coe_le] at hHε
  have hT := not_small_of_mem (hid.and hHε)
  have hk0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  set q : Polynomial ℝ := Q.map (ContinuousMap.evalAlgHom ℝ ℝ (0 : I)).toRingHom
  set u : ℕ → ℝ := fun i => w i ^ (((k + 1).factorial : ℕ) : ℝ)⁻¹
  have hinj : Function.Injective u := by
    intro i i' h
    apply w_injective
    have h1 := bfun_pow (k + 1).factorial hk0 (i, 0)
    have h2 := bfun_pow (k + 1).factorial hk0 (i', 0)
    rw [← h1, ← h2]
    exact congrArg (· ^ (k + 1).factorial) h
  have hinf : Set.Infinite {r | (Polynomial.X - Polynomial.expand ℝ (k + 1) q).IsRoot r} :=
    ((Set.not_finite.mp hT).image hinj.injOn).mono (by
      rintro _ ⟨i, hi, rfl⟩
      exact isRoot_of_column k Q H hH0 εf i _ hi (fun j hj => hj.1) (fun j hj => hj.2))
  have hzero := Polynomial.eq_zero_of_infinite_isRoot _ hinf
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 1) hzero
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hcoeff
  rw [Polynomial.coeff_expand (Nat.succ_pos k)] at hcoeff
  split_ifs at hcoeff with hdvd
  · rw [Nat.dvd_one] at hdvd
    omega
  · norm_num at hcoeff

/-- **`A = C[z]` is a finite-type domain `C([0,1], ℝ)`-algebra that is not Japanese.** -/
theorem not_isJapanese_A : ¬ P138.IsJapanese A := fun h =>
  not_finite_integralClosure (h K inferInstance)

end R_130.UnitIntervalUJ

end DartLean
