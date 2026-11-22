module

public import DartLean.Slop.Rings.R_59.Letters
public import DartLean.Slop.Rings.R_59.P_71
public import DartLean.Slop.Rings.R_59.P_87
public import DartLean.Slop.Dimension.GlobalDimensionBounds
public import DartLean.Slop.Modules.FlatKernelNoncomm
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Global dimension of `RING_000059` (Malcev's domain `ℚ[M]`)

`A = ℚ[M] = ℚ⟨a,b,c,d,x,y,u,v⟩/(ax - by, cx - dy, au - bv)`.  For every left `A`-module `N` the
sequence of left `A`-modules

  `0 → A ⊗_ℚ N³ →ᵈ² A ⊗_ℚ N⁸ →ᵈ¹ A ⊗_ℚ N →ᵉ N → 0`,
  `ε(s ⊗ n) = s n`,   `d₁(s ⊗ e_g n) = s g ⊗ n - s ⊗ g n`,
  `d₂(s ⊗ e_ρ n) = ∂(ij)(n) - ∂(kl)(n)` for the relation `ρ : ij = kl`,
  `∂(ij)(n) = s ⊗ e_i (j n) + s i ⊗ e_j n` (the Fox derivative of the word `ij`),

is exact: this is the bimodule resolution `0 → A⊗R⊗A → A⊗V⊗A → A⊗A → A → 0` of G. M. Bergman and
W. Dicks, *Universal derivations and universal ring constructions*, Pacific J. Math. **79** (1978)
293–337, §3, for a presentation whose relations are "strongly free" (Anick): the leading words
`by, dy, bv` have no overlaps.  We verify it directly:

* `ker ε = im d₁`: `s ⊗ n ≡ 1 ⊗ s n` modulo `im d₁` (induction on `s`);
* `ker d₁ = im d₂`: `d₁ ∘ d₂ = 0` by the relations; conversely the representation
  `s ↦ [[s, D_s], [0, s]]` of `A` on `(A ⊗ N⁸ / im d₂) × N`, sending the generator `g` to
  `(y, n) ↦ (g y + [1 ⊗ e_g n], g n)` (it respects the relations exactly because `im d₂` is
  divided out), gives `θ(s ⊗ n) = D_s(n)` with `θ ∘ d₁ = (quotient map)`;
* `d₂` is injective: reading off the `e_x`- and `e_u`-components, `d₂` becomes
  `(p, q, r) ↦ (pa + qc, ra)`, and stripping a trailing `a` or `c` (`M` is right cancellative,
  and the last letters `a`, `c` are invariants of `M`) is a left inverse.

Since every `A ⊗_ℚ W` is a free `A`-module, `pd N ≤ 2`, so `l.gl.dim A ≤ 2`.  Lower bound:
`A` is left coherent (`P_87_left_R_59`) but not left semihereditary (`not_P_71_left_R_59`), so
`w.gl.dim A ≥ 2`.
-/

namespace DartLean

namespace R_59

open TensorProduct

/-- `R_59 = ℚ[M_59]` is a `ℚ`-algebra. -/
noncomputable instance algebraRat : Algebra ℚ R_59 :=
  inferInstanceAs (Algebra ℚ (MonoidAlgebra ℚ M_59))

/-! ### Cancellation and stripping a trailing letter -/

theorem mul_right_cancel59 {a b c : M_59} (h : a * c = b * c) : a = b := by
  have h1 : (MonoidAlgebra.single a (1 : ℚ) : R_59) * MonoidAlgebra.single c 1 =
      (MonoidAlgebra.single b 1 : R_59) * MonoidAlgebra.single c 1 := by
    simp only [MonoidAlgebra.single_mul_single, h]
  have h2 := mul_right_cancel₀ (by simp : (MonoidAlgebra.single c (1 : ℚ) : R_59) ≠ 0) h1
  exact MonoidAlgebra.single_left_injective one_ne_zero h2

/-- `λ_g f = ∑ f_{w g} w`: strip a trailing letter `g`. -/
noncomputable def strip (g : Fin 8) : R_59 →ₗ[ℚ] R_59 :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (· * m59 g) (fun _ _ h => mul_right_cancel59 h) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem coeff_strip (g : Fin 8) (f : R_59) (w : M_59) :
    (strip g f : MonoidAlgebra ℚ M_59).coeff w = (f : MonoidAlgebra ℚ M_59).coeff (w * m59 g) :=
  rfl

theorem strip_mul_gen (g : Fin 8) (x : R_59) : strip g (x * gen59 g) = x := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
  rw [coeff_strip, gen59, MonoidAlgebra.coeff_mul_single_eq_coeff_mul w, mul_one]
  exact fun m' _ => ⟨mul_right_cancel59, fun h => h ▸ rfl⟩

theorem strip_mul_gen_of_ne (g h : Fin 8) (hgh : lastCls g ≠ lastCls h) (x : R_59) :
    strip g (x * gen59 h) = 0 := by
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun w => ?_)
  rw [coeff_strip, gen59, MonoidAlgebra.coeff_mul_single_of_forall_mul_ne]
  · rfl
  · intro d hd
    have := congrArg m59Last hd
    rw [map_mul, map_mul, m59Last_of, m59Last_of, LastM.mul_of, LastM.mul_of] at this
    exact hgh (LastM.of_injective this).symm

/-! ### An induction principle for `R_59` -/

theorem gen59_eq_of (i : Fin 8) : gen59 i = MonoidAlgebra.of ℚ M_59 (m59 i) := rfl

theorem induction_gen {p : R_59 → Prop} (s : R_59) (alg : ∀ c : ℚ, p (algebraMap ℚ R_59 c))
    (gen : ∀ i, p (gen59 i)) (add : ∀ x y, p x → p y → p (x + y))
    (mul : ∀ x y, p x → p y → p (x * y)) : p s := by
  have hof : ∀ w : M_59, p (MonoidAlgebra.of ℚ M_59 w) := by
    intro w
    induction w using PresentedMonoid.inductionOn with
    | h w =>
      induction w using FreeMonoid.inductionOn' with
      | one =>
        change p (MonoidAlgebra.of ℚ M_59 (1 : M_59))
        rw [map_one]
        simpa using alg 1
      | of_mul i w ih =>
        have e : (PresentedMonoid.mk Rel59 (FreeMonoid.of i * w) : M_59) =
            m59 i * (show M_59 from PresentedMonoid.mk Rel59 w) := rfl
        rw [e, map_mul]
        exact mul _ _ (gen i) ih
  induction s using MonoidAlgebra.induction_linear with
  | zero => simpa using alg 0
  | add x y hx hy => exact add x y hx hy
  | single m r =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of]
    exact mul _ _ (alg r) (hof m)

/-! ### The relations -/

/-- Left-hand words of the relations `ax = by`, `cx = dy`, `au = bv`. -/
def relL : Fin 3 → Fin 8 × Fin 8 := ![(0, 4), (2, 4), (0, 6)]

/-- Right-hand words of the relations. -/
def relR : Fin 3 → Fin 8 × Fin 8 := ![(1, 5), (3, 5), (1, 7)]

theorem gen_mul_gen (i j : Fin 8) : gen59 i * gen59 j = MonoidAlgebra.single (m59 i * m59 j) 1 := by
  rw [gen59, gen59, MonoidAlgebra.single_mul_single, one_mul]

theorem rel_gen (r : Fin 3) :
    gen59 (relL r).1 * gen59 (relL r).2 = gen59 (relR r).1 * gen59 (relR r).2 := by
  rw [gen_mul_gen, gen_mul_gen]
  fin_cases r
  · simp [relL, relR, m59_ax_by]
  · simp [relL, relR, m59_cx_dy]
  · simp [relL, relR, m59_au_bv]

variable {M : Type} [AddCommGroup M] [Module R_59 M] [Module ℚ M] [IsScalarTower ℚ R_59 M]
  [SMulCommClass R_59 ℚ M]

/-! ### `R_59`-linear maps out of `R_59 ⊗[ℚ] N` -/

/-- A `ℚ`-bilinear map `B` with `B (s x) n = s B(x, n)` gives an `R_59`-linear map on
`R_59 ⊗[ℚ] N`. -/
noncomputable def mkB {N P : Type} [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module R_59 P]
    [Module ℚ P] (B : R_59 →ₗ[ℚ] N →ₗ[ℚ] P) (h : ∀ (s x : R_59) (n : N), B (s * x) n = s • B x n) :
    R_59 ⊗[ℚ] N →ₗ[R_59] P where
  toFun := TensorProduct.lift B
  map_add' := map_add _
  map_smul' s z := by
    induction z with
    | tmul x n => rw [TensorProduct.smul_tmul', smul_eq_mul, lift.tmul, lift.tmul, h]; rfl
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]

theorem mkB_tmul {N P : Type} [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module R_59 P]
    [Module ℚ P] (B : R_59 →ₗ[ℚ] N →ₗ[ℚ] P) (h) (x : R_59) (n : N) : mkB B h (x ⊗ₜ n) = B x n :=
  rfl

/-! ### The augmentation `ε` -/

/-- `ε(x ⊗ m) = x m`. -/
noncomputable def ε : R_59 ⊗[ℚ] M →ₗ[R_59] M :=
  mkB (Algebra.lsmul ℚ ℚ M).toLinearMap fun s x n => by
    simp only [AlgHom.toLinearMap_apply, Algebra.lsmul_apply, mul_smul]

theorem ε_tmul (x : R_59) (m : M) : ε (x ⊗ₜ m) = x • m := rfl

theorem ε_surjective : Function.Surjective (ε (M := M)) :=
  fun m => ⟨(1 : R_59) ⊗ₜ m, by rw [ε_tmul, one_smul]⟩

/-! ### The map `d₁` -/

/-- The bilinear map behind `d₁`. -/
noncomputable def d1B : R_59 →ₗ[ℚ] (Fin 8 → M) →ₗ[ℚ] R_59 ⊗[ℚ] M :=
  LinearMap.mk₂ ℚ (fun x v => ∑ g, ((x * gen59 g) ⊗ₜ v g - x ⊗ₜ (gen59 g • v g)))
    (fun x x' v => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [add_mul, add_tmul, add_tmul]; abel)
    (fun c x v => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_sub, smul_mul_assoc, TensorProduct.smul_tmul', TensorProduct.smul_tmul'])
    (fun x v v' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.add_apply, smul_add, tmul_add, tmul_add]; abel)
    (fun c x v => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_sub, Pi.smul_apply, smul_comm, ← TensorProduct.tmul_smul,
        ← TensorProduct.tmul_smul])

omit [IsScalarTower ℚ R_59 M] in
theorem d1B_apply (x : R_59) (v : Fin 8 → M) :
    d1B x v = ∑ g, ((x * gen59 g) ⊗ₜ v g - x ⊗ₜ (gen59 g • v g)) := rfl

/-- `d₁(x ⊗ v) = ∑_g (x g ⊗ v_g - x ⊗ g v_g)`. -/
noncomputable def d1 : R_59 ⊗[ℚ] (Fin 8 → M) →ₗ[R_59] R_59 ⊗[ℚ] M :=
  mkB d1B fun s x v => by
    rw [d1B_apply, d1B_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_assoc]

omit [IsScalarTower ℚ R_59 M] in
theorem d1_tmul (x : R_59) (v : Fin 8 → M) :
    d1 (x ⊗ₜ v) = ∑ g, ((x * gen59 g) ⊗ₜ v g - x ⊗ₜ (gen59 g • v g)) := d1B_apply x v

omit [IsScalarTower ℚ R_59 M] in
theorem d1_tmul_single (x : R_59) (g : Fin 8) (m : M) :
    d1 (x ⊗ₜ Pi.single g m) = (x * gen59 g) ⊗ₜ m - x ⊗ₜ (gen59 g • m) := by
  classical
  rw [d1_tmul, Finset.sum_eq_single g]
  · rw [Pi.single_eq_same]
  · intro g' _ hg'
    rw [Pi.single_eq_of_ne hg', smul_zero, tmul_zero, tmul_zero, sub_zero]
  · simp

theorem ε_comp_d1 : (ε (M := M)).comp d1 = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z with
  | tmul x v =>
    rw [LinearMap.comp_apply, d1_tmul, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_sub, ε_tmul, ε_tmul, mul_smul, sub_self]
  | add z z' hz hz' =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_add] at hz hz' ⊢
    rw [hz, hz', add_zero]

/-! ### `ker ε ⊆ im d₁` -/

/-- `δ s m = s ⊗ m - 1 ⊗ s m`. -/
noncomputable def δ (s : R_59) (m : M) : R_59 ⊗[ℚ] M := s ⊗ₜ m - (1 : R_59) ⊗ₜ (s • m)

omit [IsScalarTower ℚ R_59 M] [SMulCommClass R_59 ℚ M] in
theorem δ_add_left (s t : R_59) (m : M) : δ (s + t) m = δ s m + δ t m := by
  simp only [δ, add_tmul, add_smul, tmul_add]; abel

omit [IsScalarTower ℚ R_59 M] [SMulCommClass R_59 ℚ M] in
theorem δ_mul (s t : R_59) (m : M) : δ (s * t) m = s • δ t m + δ s (t • m) := by
  simp only [δ, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_smul]; abel

omit [SMulCommClass R_59 ℚ M] in
theorem δ_algebraMap (c : ℚ) (m : M) : δ (algebraMap ℚ R_59 c) m = 0 := by
  rw [δ, sub_eq_zero, algebraMap_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem δ_mem (s : R_59) (m : M) : δ s m ∈ LinearMap.range (d1 (M := M)) := by
  induction s using induction_gen generalizing m with
  | alg c => rw [δ_algebraMap]; exact Submodule.zero_mem _
  | gen g => exact ⟨(1 : R_59) ⊗ₜ Pi.single g m, by rw [d1_tmul_single, one_mul, δ]⟩
  | add x y hx hy => rw [δ_add_left]; exact add_mem (hx m) (hy m)
  | mul x y hx hy => rw [δ_mul]; exact add_mem (Submodule.smul_mem _ _ (hy m)) (hx _)

theorem exact_d1_ε : Function.Exact (d1 (M := M)) ε := by
  have h : ∀ z : R_59 ⊗[ℚ] M, z - (1 : R_59) ⊗ₜ ε z ∈ LinearMap.range (d1 (M := M)) := by
    intro z
    induction z with
    | tmul x m => exact δ_mem x m
    | add z z' hz hz' =>
      have : z + z' - (1 : R_59) ⊗ₜ ε (z + z') =
          (z - (1 : R_59) ⊗ₜ ε z) + (z' - (1 : R_59) ⊗ₜ ε z') := by
        rw [map_add, tmul_add]; abel
      rw [this]; exact add_mem hz hz'
  intro z
  constructor
  · intro hz
    have := h z
    rwa [hz, tmul_zero, sub_zero] at this
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun ε_comp_d1 w

/-! ### The map `d₂` -/

/-- The Fox derivative of the word `p.1 p.2`, as a bilinear map:
`(x, m) ↦ x ⊗ e_{p.1} (p.2 m) + x p.1 ⊗ e_{p.2} m`. -/
noncomputable def foxB (p : Fin 8 × Fin 8) : R_59 →ₗ[ℚ] M →ₗ[ℚ] R_59 ⊗[ℚ] (Fin 8 → M) :=
  (TensorProduct.mk ℚ R_59 (Fin 8 → M)).compl₂
      (LinearMap.single ℚ (fun _ : Fin 8 => M) p.1 ∘ₗ Algebra.lsmul ℚ ℚ M (gen59 p.2)) +
    ((TensorProduct.mk ℚ R_59 (Fin 8 → M)) ∘ₗ LinearMap.mulRight ℚ (gen59 p.1)).compl₂
      (LinearMap.single ℚ (fun _ : Fin 8 => M) p.2)

theorem foxB_apply (p : Fin 8 × Fin 8) (x : R_59) (m : M) :
    foxB p x m = x ⊗ₜ Pi.single p.1 (gen59 p.2 • m) + (x * gen59 p.1) ⊗ₜ Pi.single p.2 m := by
  simp [foxB]

/-- The bilinear map behind `d₂`. -/
noncomputable def d2B : R_59 →ₗ[ℚ] (Fin 3 → M) →ₗ[ℚ] R_59 ⊗[ℚ] (Fin 8 → M) :=
  LinearMap.mk₂ ℚ (fun x w => ∑ r, (foxB (relL r) x (w r) - foxB (relR r) x (w r)))
    (fun x x' w => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_add, LinearMap.add_apply]; abel)
    (fun c x w => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_sub])
    (fun x w w' => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Pi.add_apply, map_add]; abel)
    (fun c x w => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Pi.smul_apply, map_smul, smul_sub])

theorem d2B_apply (x : R_59) (w : Fin 3 → M) :
    d2B x w = ∑ r, (foxB (relL r) x (w r) - foxB (relR r) x (w r)) := rfl

theorem foxB_mul (p : Fin 8 × Fin 8) (s x : R_59) (m : M) :
    foxB p (s * x) m = s • foxB p x m := by
  rw [foxB_apply, foxB_apply, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- `d₂(x ⊗ w) = ∑_ρ (∂(lhs ρ) - ∂(rhs ρ))(x, w_ρ)`. -/
noncomputable def d2 : R_59 ⊗[ℚ] (Fin 3 → M) →ₗ[R_59] R_59 ⊗[ℚ] (Fin 8 → M) :=
  mkB d2B fun s x w => by
    rw [d2B_apply, d2B_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_sub, foxB_mul, foxB_mul]

theorem d2_tmul (x : R_59) (w : Fin 3 → M) :
    d2 (x ⊗ₜ w) = ∑ r, (foxB (relL r) x (w r) - foxB (relR r) x (w r)) := d2B_apply x w

theorem d2_tmul_single (x : R_59) (r : Fin 3) (m : M) :
    d2 (x ⊗ₜ Pi.single r m) = foxB (relL r) x m - foxB (relR r) x m := by
  classical
  rw [d2_tmul, Finset.sum_eq_single r]
  · rw [Pi.single_eq_same]
  · intro r' _ hr'
    rw [Pi.single_eq_of_ne hr', map_zero, map_zero, sub_zero]
  · simp

theorem d1_foxB (p : Fin 8 × Fin 8) (x : R_59) (m : M) :
    d1 (foxB p x m) = (x * (gen59 p.1 * gen59 p.2)) ⊗ₜ m - x ⊗ₜ ((gen59 p.1 * gen59 p.2) • m) := by
  rw [foxB_apply, map_add, d1_tmul_single, d1_tmul_single, mul_smul, ← mul_assoc]
  abel

theorem d1_comp_d2 : (d1 (M := M)).comp d2 = 0 := by
  refine LinearMap.ext fun z => ?_
  induction z with
  | tmul x w =>
    rw [LinearMap.comp_apply, d2_tmul, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_sub, d1_foxB, d1_foxB, rel_gen, sub_self]
  | add z z' hz hz' =>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_add] at hz hz' ⊢
    rw [hz, hz', add_zero]

/-! ### `d₂` is injective -/

/-- The left inverse of `d₂`: read off the `e_x`-component (stripping `a` resp. `c`) and the
`e_u`-component (stripping `a`). -/
noncomputable def π2 : R_59 ⊗[ℚ] (Fin 8 → M) →ₗ[ℚ] R_59 ⊗[ℚ] (Fin 3 → M) :=
  TensorProduct.map (strip 0) (LinearMap.single ℚ (fun _ : Fin 3 => M) 0 ∘ₗ LinearMap.proj 4) +
  TensorProduct.map (strip 2) (LinearMap.single ℚ (fun _ : Fin 3 => M) 1 ∘ₗ LinearMap.proj 4) +
  TensorProduct.map (strip 0) (LinearMap.single ℚ (fun _ : Fin 3 => M) 2 ∘ₗ LinearMap.proj 6)

omit [Module R_59 M] [IsScalarTower ℚ R_59 M] [SMulCommClass R_59 ℚ M] in
theorem π2_tmul (y : R_59) (v : Fin 8 → M) :
    π2 (y ⊗ₜ v) = strip 0 y ⊗ₜ Pi.single 0 (v 4) + strip 2 y ⊗ₜ Pi.single 1 (v 4) +
      strip 0 y ⊗ₜ Pi.single 2 (v 6) := by
  simp [π2]

omit [Module R_59 M] [IsScalarTower ℚ R_59 M] [SMulCommClass R_59 ℚ M] in
theorem π2_single_of_lt (y : R_59) (i : Fin 8) (hi : i.val < 4) (m : M) :
    π2 (y ⊗ₜ (Pi.single i m : Fin 8 → M)) = 0 := by
  have h4 : (Pi.single i m : Fin 8 → M) 4 = 0 := Pi.single_eq_of_ne (by omega) _
  have h6 : (Pi.single i m : Fin 8 → M) 6 = 0 := Pi.single_eq_of_ne (by omega) _
  rw [π2_tmul, h4, h6]
  simp

theorem π2_d2 (z : R_59 ⊗[ℚ] (Fin 3 → M)) : π2 (d2 z) = z := by
  induction z with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul x w =>
    rw [d2_tmul, map_sum]
    have h : ∀ r, π2 (foxB (relL r) x (w r) - foxB (relR r) x (w r)) =
        x ⊗ₜ (Pi.single r (w r) : Fin 3 → M) := by
      intro r
      rw [map_sub, foxB_apply, foxB_apply, map_add, map_add]
      fin_cases r <;>
        simp [relL, relR, π2_tmul, strip_mul_gen,
          strip_mul_gen_of_ne 2 0 (by decide), strip_mul_gen_of_ne 0 2 (by decide)]
    simp_rw [h, ← TensorProduct.tmul_sum, Finset.univ_sum_single]

theorem d2_injective : Function.Injective (d2 (M := M)) :=
  Function.LeftInverse.injective (g := π2) π2_d2

/-! ### `ker d₁ ⊆ im d₂`: the universal derivation -/

/-- `Ω = (R_59 ⊗ M⁸) / im d₂`. -/
abbrev Ω (M : Type) [AddCommGroup M] [Module R_59 M] [Module ℚ M] [IsScalarTower ℚ R_59 M]
    [SMulCommClass R_59 ℚ M] : Type :=
  (R_59 ⊗[ℚ] (Fin 8 → M)) ⧸ LinearMap.range (d2 (M := M))

/-- The `ℚ`-module `Ω × M` on which `R_59` acts by `[[s, D_s], [0, s]]`. -/
abbrev X (M : Type) [AddCommGroup M] [Module R_59 M] [Module ℚ M] [IsScalarTower ℚ R_59 M]
    [SMulCommClass R_59 ℚ M] : Type := Ω M × M

/-- `m ↦ [1 ⊗ e_g m]`. -/
noncomputable def E (g : Fin 8) : M →ₗ[ℚ] Ω M :=
  ((LinearMap.range (d2 (M := M))).mkQ.restrictScalars ℚ) ∘ₗ
    (TensorProduct.mk ℚ R_59 (Fin 8 → M) 1) ∘ₗ LinearMap.single ℚ (fun _ : Fin 8 => M) g

theorem E_apply (g : Fin 8) (m : M) :
    E g m = Submodule.Quotient.mk ((1 : R_59) ⊗ₜ Pi.single g m) := rfl

/-- A generator acting on `X`, given its action on `Ω`, on `M` and its derivation. -/
noncomputable def gAct (s : R_59) (D : M →ₗ[ℚ] Ω M) : Module.End ℚ (X M) where
  toFun p := (s • p.1 + D p.2, s • p.2)
  map_add' p q := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]; abel
    · simp only [Prod.snd_add, smul_add]
  map_smul' c p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
        smul_comm s c]
    · simp only [Prod.smul_snd, RingHom.id_apply, smul_comm s c]

theorem gAct_apply (s : R_59) (D : M →ₗ[ℚ] Ω M) (y : Ω M) (m : M) :
    gAct s D (y, m) = (s • y + D m, s • m) := rfl

theorem fox_act (p : Fin 8 × Fin 8) (m : M) :
    gen59 p.1 • E p.2 m + E p.1 (gen59 p.2 • m) =
      Submodule.Quotient.mk (foxB p (1 : R_59) m) := by
  rw [E_apply, E_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one, ← Submodule.Quotient.mk_add, foxB_apply, one_mul, add_comm]

theorem act_mul (p : Fin 8 × Fin 8) (y : Ω M) (m : M) :
    ((gAct (gen59 p.1) (E p.1) * gAct (gen59 p.2) (E p.2) : Module.End ℚ (X M))) (y, m) =
      ((gen59 p.1 * gen59 p.2) • y + Submodule.Quotient.mk (foxB p (1 : R_59) m),
        (gen59 p.1 * gen59 p.2) • m) := by
  rw [mul_apply_eq_comp, gAct_apply, gAct_apply, smul_add, ← fox_act, mul_smul, mul_smul]
  ext
  · simp only; abel
  · rfl

theorem rel_act (r : Fin 3) :
    gAct (M := M) (gen59 (relL r).1) (E (relL r).1) * gAct (gen59 (relL r).2) (E (relL r).2) =
      gAct (gen59 (relR r).1) (E (relR r).1) * gAct (gen59 (relR r).2) (E (relR r).2) := by
  refine LinearMap.ext fun ⟨y, m⟩ => ?_
  rw [act_mul, act_mul, rel_gen]
  congr 2
  rw [Submodule.Quotient.eq]
  exact ⟨(1 : R_59) ⊗ₜ Pi.single r m, d2_tmul_single 1 r m⟩

/-- The images of the generators. -/
noncomputable def ψgen (i : Fin 8) : Module.End ℚ (X M) := gAct (gen59 i) (E i)

theorem relOK (a b : FreeMonoid (Fin 8)) (h : Rel59 a b) :
    FreeMonoid.lift (ψgen (M := M)) a = FreeMonoid.lift ψgen b := by
  cases h
  · simpa [g59, ψgen, relL, relR] using rel_act (M := M) 0
  · simpa [g59, ψgen, relL, relR] using rel_act (M := M) 1
  · simpa [g59, ψgen, relL, relR] using rel_act (M := M) 2

/-- The monoid representation of `M_59` on `X`. -/
noncomputable def ψM : M_59 →* Module.End ℚ (X M) :=
  PresentedMonoid.lift (rels := Rel59) ψgen relOK

/-- The representation `s ↦ [[s, D_s], [0, s]]` of `R_59` on `X`. -/
noncomputable def Ψ : R_59 →ₐ[ℚ] Module.End ℚ (X M) :=
  MonoidAlgebra.lift ℚ (Module.End ℚ (X M)) M_59 ψM

theorem Ψ_gen (i : Fin 8) : Ψ (M := M) (gen59 i) = gAct (gen59 i) (E i) := by
  rw [Ψ, gen59, MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The shape invariant: `Ψ s (y, m) = (s y + D_s m, s m)`. -/
theorem Ψ_apply (s : R_59) (y : Ω M) (m : M) :
    Ψ s (y, m) = (s • y + (Ψ s (0, m)).1, s • m) := by
  induction s using induction_gen generalizing y m with
  | alg c =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    simp [algebraMap_smul]
  | gen i =>
    rw [Ψ_gen, gAct_apply, gAct_apply, smul_zero, zero_add]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, ha 0, hb 0]
    simp only [Prod.mk_add_mk, add_smul, smul_zero, zero_add]
    ext
    · simp only; abel
    · rfl
  | mul a b ha hb =>
    rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hb, hb 0, ha, ha (b • 0 + _)]
    simp only [mul_smul, smul_add, smul_zero, zero_add, add_assoc]

/-- `θ(s ⊗ m) = D_s m`. -/
noncomputable def θ : R_59 ⊗[ℚ] M →ₗ[ℚ] Ω M :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (s : R_59) (m : M) => (Ψ s (0, m)).1)
    (fun s s' m => by rw [map_add, LinearMap.add_apply, Prod.fst_add])
    (fun c s m => by rw [map_smul, LinearMap.smul_apply, Prod.smul_fst])
    (fun s m m' => by
      rw [show ((0 : Ω M), m + m') = (0, m) + (0, m') by simp, map_add, Prod.fst_add])
    (fun c s m => by
      rw [show ((0 : Ω M), c • m) = c • (0, m) by simp, map_smul, Prod.smul_fst]))

theorem θ_tmul (s : R_59) (m : M) : θ (s ⊗ₜ m) = (Ψ s (0, m)).1 := rfl

theorem θ_d1 (z : R_59 ⊗[ℚ] (Fin 8 → M)) : θ (d1 z) = Submodule.Quotient.mk z := by
  induction z with
  | tmul x v =>
    rw [d1_tmul, map_sum]
    have h : ∀ g, θ ((x * gen59 g) ⊗ₜ v g - x ⊗ₜ (gen59 g • v g)) =
        Submodule.Quotient.mk (x ⊗ₜ (Pi.single g (v g) : Fin 8 → M)) := by
      intro g
      rw [map_sub, θ_tmul, θ_tmul, map_mul, mul_apply_eq_comp, Ψ_gen, gAct_apply, smul_zero,
        zero_add, Ψ_apply, E_apply, ← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
      exact add_sub_cancel_right _ _
    rw [Finset.sum_congr rfl fun g _ => h g]
    change ∑ g, (LinearMap.range (d2 (M := M))).mkQ _ = (LinearMap.range (d2 (M := M))).mkQ _
    rw [← map_sum, ← TensorProduct.tmul_sum, Finset.univ_sum_single]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', Submodule.Quotient.mk_add]

theorem exact_d2_d1 : Function.Exact (d2 (M := M)) d1 := by
  intro z
  constructor
  · intro hz
    have := θ_d1 z
    rw [hz, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at this
    exact this
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun d1_comp_d2 w

/-! ### Projective dimensions -/

open CategoryTheory

theorem projective_tensor (N : Type) [AddCommGroup N] [Module ℚ N] :
    HasProjectiveDimensionLT (ModuleCat.of R_59 (R_59 ⊗[ℚ] N)) 1 :=
  projective_iff_hasProjectiveDimensionLT_one.mp
    ((IsProjective.iff_projective (R := R_59) (R_59 ⊗[ℚ] N)).mp inferInstance)

/-- `d₁` corestricted to `ker ε`. -/
noncomputable def d1K : R_59 ⊗[ℚ] (Fin 8 → M) →ₗ[R_59] LinearMap.ker (ε (M := M)) :=
  LinearMap.codRestrict _ d1 fun z => LinearMap.congr_fun ε_comp_d1 z

/-- **`pd M ≤ 2`** for every left `R_59`-module with a compatible `ℚ`-structure. -/
theorem hasProjectiveDimensionLT_three :
    HasProjectiveDimensionLT (ModuleCat.of R_59 M) 3 := by
  -- `0 → R ⊗ M³ → R ⊗ M⁸ → ker ε → 0`
  have h0 : (d1K (M := M)).comp d2 = 0 :=
    LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun d1_comp_d2 z)
  have hex : Function.Exact (d2 (M := M)) (d1K (M := M)) := by
    intro z
    rw [← exact_d2_d1 z]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hsurj : Function.Surjective (d1K (M := M)) := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw⟩ := (exact_d1_ε z).mp hz
    exact ⟨w, Subtype.ext hw⟩
  have hSa := ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero (R := R_59) (M := R_59 ⊗[ℚ] (Fin 3 → M))
      (N := R_59 ⊗[ℚ] (Fin 8 → M)) (L := LinearMap.ker (ε (M := M))) d2 d1K h0)
    hex d2_injective hsurj
  have hK : HasProjectiveDimensionLT (ModuleCat.of R_59 (LinearMap.ker (ε (M := M)))) 2 :=
    have := projective_tensor (Fin 8 → M)
    hSa.hasProjectiveDimensionLT_X₃ 1 (projective_tensor _)
      (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))
  -- `0 → ker ε → R ⊗ M → M → 0`
  have hSb := LinearMap.shortExact_shortComplexKer (ε_surjective (M := M))
  have := projective_tensor M
  exact hSb.hasProjectiveDimensionLT_X₃ 2 hK (hasProjectiveDimensionLT_of_ge _ 1 3 (by omega))

end R_59

/-- **`l.gl.dim R_59 ≤ 2`** (Bergman–Dicks resolution). -/
theorem R_59.globalDimension_le_two : globalDimension.{0} R_59 ≤ 2 := by
  have := (globalDimension_le_iff R_59 2).mpr fun M => by
    let : Module ℚ M := Module.compHom M (algebraMap ℚ R_59)
    have : IsScalarTower ℚ R_59 M := ⟨fun c x m => by
      change (c • x) • m = algebraMap ℚ R_59 c • (x • m)
      rw [Algebra.smul_def, mul_smul]⟩
    have : SMulCommClass R_59 ℚ M := ⟨fun x c m => by
      change x • (algebraMap ℚ R_59 c • m) = algebraMap ℚ R_59 c • (x • m)
      rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩
    exact R_59.hasProjectiveDimensionLT_three (M := M)
  exact_mod_cast this

/-- `w.gl.dim R_59 ≥ 2`: `R_59` is left coherent but not left semihereditary. -/
theorem R_59.two_le_weakGlobalDim : 2 ≤ weakGlobalDim R_59 := by
  refine DartLean.two_le_of_not_le_one fun h => not_P_71_left_R_59 fun I hI => ?_
  have : Module.FinitePresentation R_59 I := P_87_left_R_59 I hI
  exact projective_of_isFlat_of_finitePresentation (isFlat_ideal_of_weakGlobalDim_le_one h I)

end DartLean
