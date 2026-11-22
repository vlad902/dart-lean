module

public import DartLean.Slop.FreeAlgebra.TensorRing
public import DartLean.Slop.Rings.R_56.RescoVDomain
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Batteries.Tactic.Lint.Basic
public import Batteries.Tactic.Lint.Misc

@[expose] public section

/-! # Matrix HNN extensions: totally transcendental matrices become conjugate

**Theorem** (`DartLean.exists_matrix_conj`; cf. P. M. Cohn, *Skew Fields: Theory of General
Division Rings*, CUP 1995, Lemma 5.5.4 and Theorem 5.5.5). Let `D` be a skew field with central
subfield `F`, and let `α, β ∈ Mₙ(D)` be totally transcendental over `F`. Then there are a skew field
`L ⊇ D` over `F` and `γ ∈ GLₙ(L)` with `γ α = β γ`.

This proof avoids Cohn's coproduct `Mₙ(K) *_E E'`. Write `P = F(x)`. Evaluation at `α` and at `β`
gives `P → Mₙ(D)`, because `α` and `β` are totally transcendental. Then

* `V = D^{1×n}` is a `(D, P)`-bimodule, with `P` acting on the right through `β`;
* `W = D^{n×1}` is a `(P, D)`-bimodule, with `P` acting on the left through `α`;
* `N = V ⊗_P W` is a `D`-bimodule. It is free as a right `D`-module on `v_c ⊗ e_l`, where `(v_c)`
  is a `P`-basis of `V`, so the tensor ring `G = D[N]` is a fir and has a universal field of
  fractions `L` (`DartLean.TensorRing.hasUniversalFieldOfFractions`).
* `Γ_{ij} = e_iᵀ ⊗ e_j ∈ N` satisfies `β Γ = Γ α`, and `u Γ w = u ⊗ w` for a row `u` and a column
  `w` over `D`.
* **`Γ` is full over `G`.** Suppose `Γ = P Q` through `r < n`, and let `P₀, Q₀` be the constant
  terms (augmentation `G → D`). Since `r < n`, there are `u ≠ 0` with `u P₀ = 0` and `w ≠ 0`
  with `Q₀ w = 0`. Then `u Γ w = ∑_k (u P)_k (Q w)_k` is a sum of products of elements with zero
  constant term, so it has no degree-one part. But its degree-one part is `u ⊗ w ≠ 0`.
* So `Γ` is invertible over `L`. The same centralizer argument as in `DartLean.exists_hnn` shows
  that `F` is central in `L`.

Here `N` is presented directly as a `DartLean.RightFreeBimod`, without Mathlib tensor products:
`δ d (b, j) (c, l) = (φ_α (coord_c (d · v_b)))_{l j}`. The element `u ⊗ w` is `τ u w`.
-/

open Polynomial Matrix

namespace DartLean

universe u

namespace MatrixHNN

/-! ### Evaluating rational functions at a totally transcendental element -/

section RatEval

variable {F : Type u} [Field F] {A : Type u} [Ring A] [Algebra F A]

/-- The bicommutant of `a`. It is commutative and closed under inverses. -/
abbrev bicomm (a : A) : Subalgebra F A :=
  Subalgebra.centralizer F (Subalgebra.centralizer F ({a} : Set A) : Set A)

theorem self_mem_bicomm (a : A) : a ∈ bicomm (F := F) a :=
  (Subalgebra.mem_centralizer_iff F).2 fun _ hg =>
    ((Subalgebra.mem_centralizer_iff F).1 hg a rfl).symm

theorem self_mem_centralizer (a : A) : a ∈ Subalgebra.centralizer F ({a} : Set A) :=
  (Subalgebra.mem_centralizer_iff F).2 fun _ hg => by rw [Set.mem_singleton_iff.1 hg]

theorem bicomm_comm (a : A) (x y : bicomm (F := F) a) : x * y = y * x := by
  have hx : (x : A) ∈ Subalgebra.centralizer F ({a} : Set A) :=
    (Subalgebra.mem_centralizer_iff F).2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg]
      exact ((Subalgebra.mem_centralizer_iff F).1 x.property a (self_mem_centralizer a))
  exact Subtype.ext (show (x : A) * y = y * x from
    ((Subalgebra.mem_centralizer_iff F).1 y.property _ hx))

/-- The bicommutant as a commutative ring. -/
noncomputable instance bicommCommRing (a : A) : CommRing (bicomm (F := F) a) :=
  { (inferInstance : Ring (bicomm (F := F) a)) with mul_comm := bicomm_comm a }

theorem isUnit_bicomm {a : A} {x : bicomm (F := F) a} (hx : IsUnit (x : A)) : IsUnit x := by
  obtain ⟨v, hv⟩ := hx
  have hmem : (↑v⁻¹ : A) ∈ bicomm (F := F) a :=
    (Subalgebra.mem_centralizer_iff F).2 fun g hg => by
      have h : Commute g (v : A) := by
        rw [hv]; exact (Subalgebra.mem_centralizer_iff F).1 x.property g hg
      exact h.units_inv_right.eq
  refine IsUnit.of_mul_eq_one (b := ⟨_, hmem⟩) (Subtype.ext ?_)
  change (x : A) * ↑v⁻¹ = 1
  rw [← hv, Units.mul_inv]

variable (F) in
/-- Evaluation `F(x) → A`, `x ↦ a`, for a totally transcendental `a`. -/
noncomputable def ratEval (a : A) (ha : IsTotallyTranscendental F a) : RatFunc F →+* A :=
  (bicomm (F := F) a).val.toRingHom.comp
    (IsLocalization.lift (M := nonZeroDivisors F[X]) (S := RatFunc F)
      (g := (aeval (⟨a, self_mem_bicomm a⟩ : bicomm (F := F) a)).toRingHom) fun y => by
        refine isUnit_bicomm ?_
        change IsUnit ((bicomm (F := F) a).val (aeval (⟨a, self_mem_bicomm a⟩ :
          bicomm (F := F) a) (y : F[X])))
        rw [← Polynomial.aeval_algHom_apply]
        exact ha _ (nonZeroDivisors.ne_zero y.property))

theorem ratEval_algebraMap_poly (a : A) (ha : IsTotallyTranscendental F a) (p : F[X]) :
    ratEval F a ha (algebraMap F[X] (RatFunc F) p) = aeval a p := by
  simp only [ratEval, RingHom.comp_apply, IsLocalization.lift_eq]
  change (bicomm (F := F) a).val (aeval (⟨a, self_mem_bicomm a⟩ : bicomm (F := F) a) p) = _
  rw [← Polynomial.aeval_algHom_apply]
  rfl

theorem ratEval_X (a : A) (ha : IsTotallyTranscendental F a) :
    ratEval F a ha RatFunc.X = a := by
  rw [← RatFunc.algebraMap_X, ratEval_algebraMap_poly, aeval_X]

theorem ratEval_algebraMap (a : A) (ha : IsTotallyTranscendental F a) (c : F) :
    ratEval F a ha (algebraMap F (RatFunc F) c) = algebraMap F A c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F), ratEval_algebraMap_poly,
    Polynomial.algebraMap_eq, aeval_C]

theorem isUnit_ratEval (a : A) (ha : IsTotallyTranscendental F a) {p : RatFunc F} (hp : p ≠ 0) :
    IsUnit (ratEval F a ha p) :=
  ⟨⟨_, ratEval F a ha p⁻¹, by rw [← map_mul, mul_inv_cancel₀ hp, map_one],
    by rw [← map_mul, inv_mul_cancel₀ hp, map_one]⟩, rfl⟩

end RatEval

/-! ### Row vectors as a vector space over `F(x)` -/

section Row

variable {F : Type u} [Field F] {D : Type u} [DivisionRing D] [Algebra F D] {n : ℕ}

/-- Row vectors `D^{1×n}`, a right `F(x)`-module via `β` (written on the left, as `F(x)` is
commutative). -/
@[nolint unusedArguments]
def RowV (β : Matrix (Fin n) (Fin n) D) (_hβ : IsTotallyTranscendental F β) : Type u := Fin n → D

variable (β : Matrix (Fin n) (Fin n) D) (hβ : IsTotallyTranscendental F β)

instance : AddCommGroup (RowV β hβ) := inferInstanceAs (AddCommGroup (Fin n → D))

/-- The identification `D^{1×n} → RowV`. -/
def toRow : (Fin n → D) ≃+ RowV β hβ := AddEquiv.refl _

noncomputable instance : Module (RatFunc F) (RowV β hβ) where
  smul p v := toRow β hβ ((toRow β hβ).symm v ᵥ* ratEval F β hβ p)
  one_smul v := by
    change toRow β hβ (_ ᵥ* _) = v
    rw [map_one, vecMul_one]; rfl
  mul_smul p q v := by
    change toRow β hβ (_ ᵥ* _) = toRow β hβ ((toRow β hβ).symm (toRow β hβ (_ ᵥ* _)) ᵥ* _)
    rw [AddEquiv.symm_apply_apply, vecMul_vecMul, ← map_mul, mul_comm]
  smul_zero p := by
    change toRow β hβ (_ ᵥ* _) = 0
    rw [map_zero, zero_vecMul]; rfl
  smul_add p v w := by
    change toRow β hβ (_ ᵥ* _) = toRow β hβ (_ ᵥ* _) + toRow β hβ (_ ᵥ* _)
    rw [map_add, add_vecMul, map_add]
  add_smul p q v := by
    change toRow β hβ (_ ᵥ* _) = toRow β hβ (_ ᵥ* _) + toRow β hβ (_ ᵥ* _)
    rw [map_add, vecMul_add, map_add]
  zero_smul v := by
    change toRow β hβ (_ ᵥ* _) = 0
    rw [map_zero, vecMul_zero]; rfl

theorem toRow_symm_smul (p : RatFunc F) (v : RowV β hβ) :
    (toRow β hβ).symm (p • v) = (toRow β hβ).symm v ᵥ* ratEval F β hβ p := rfl

/-- The `F(x)`-basis of `RowV`. -/
noncomputable abbrev bV : Module.Basis (Module.Basis.ofVectorSpaceIndex (RatFunc F) (RowV β hβ))
    (RatFunc F) (RowV β hβ) :=
  Module.Basis.ofVectorSpace (RatFunc F) (RowV β hβ)

/-- The index type of the basis. -/
abbrev Idx : Type u := Module.Basis.ofVectorSpaceIndex (RatFunc F) (RowV β hβ)

/-- Coordinates of a row vector. -/
noncomputable def coord (v : Fin n → D) : Idx β hβ →₀ RatFunc F := (bV β hβ).repr (toRow β hβ v)

theorem coord_add (v w : Fin n → D) : coord β hβ (v + w) = coord β hβ v + coord β hβ w := by
  simp [coord, map_add]

/-- The basis vectors as row vectors. -/
noncomputable def vb (b : Idx β hβ) : Fin n → D := (toRow β hβ).symm (bV β hβ b)

theorem coord_vb (b : Idx β hβ) : coord β hβ (vb β hβ b) = Finsupp.single b 1 := by
  rw [coord, vb, AddEquiv.apply_symm_apply, Module.Basis.repr_self]

theorem coord_vecMul_ratEval (v : Fin n → D) (p : RatFunc F) :
    coord β hβ (v ᵥ* ratEval F β hβ p) = p • coord β hβ v := by
  change (bV β hβ).repr (p • toRow β hβ v) = _
  rw [map_smul]; rfl

/-- **Key lemma**: coordinates of `d · v` in terms of those of `d · v_b`. -/
theorem coord_smul (d : D) (v : Fin n → D) (c : Idx β hβ) :
    coord β hβ (d • v) c =
      ∑ b ∈ (coord β hβ v).support, coord β hβ (d • vb β hβ b) c * coord β hβ v b := by
  have hv : v = ∑ b ∈ (coord β hβ v).support, vb β hβ b ᵥ* ratEval F β hβ (coord β hβ v b) := by
    have h := (bV β hβ).linearCombination_repr (toRow β hβ v)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    have h' := congrArg (toRow β hβ).symm h
    rw [map_sum] at h'
    exact h'.symm.trans (Finset.sum_congr rfl fun b _ => rfl)
  conv_lhs => rw [hv, Finset.smul_sum]
  simp_rw [← smul_vecMul, coord, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← coord, coord_vecMul_ratEval, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

end Row

/-! ### The bimodule `N = V ⊗_{F(x)} W` -/

section Bimod

variable {F : Type u} [Field F] {D : Type u} [DivisionRing D] [Algebra F D] {n : ℕ}
  (α β : Matrix (Fin n) (Fin n) D) (hα : IsTotallyTranscendental F α)
  (hβ : IsTotallyTranscendental F β)

/-- The right `D`-basis of `N`: `m_{(c, l)} = v_c ⊗ e_l`. -/
abbrev B : Type u := Idx β hβ × Fin n

/-- The left action on `N`: `d · m_{(b, j)} = ∑_{(c, l)} m_{(c, l)} φ_α(coord_c(d v_b))_{l j}`. -/
noncomputable def δ (d : D) (bj : B β hβ) : B β hβ →₀ D :=
  Finsupp.onFinset ((coord β hβ (d • vb β hβ bj.1)).support ×ˢ Finset.univ)
    (fun cl => ratEval F α hα (coord β hβ (d • vb β hβ bj.1) cl.1) cl.2 bj.2) (by
      rintro ⟨c, l⟩ h
      refine Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 fun h0 => h ?_, Finset.mem_univ _⟩
      simp only [h0, map_zero, Matrix.zero_apply])

theorem δ_apply (d : D) (b : Idx β hβ) (j : Fin n) (c : Idx β hβ) (l : Fin n) :
    δ α β hα hβ d (b, j) (c, l) = ratEval F α hα (coord β hβ (d • vb β hβ b) c) l j := rfl

/-- `N` as a `DartLean.RightFreeBimod`. -/
noncomputable def bimod : RightFreeBimod D (B β hβ) where
  δ := δ α β hα hβ
  δ_add k k' bj := by
    obtain ⟨b, j⟩ := bj
    ext ⟨c, l⟩
    rw [Finsupp.add_apply, δ_apply, δ_apply, δ_apply, add_smul, coord_add, Finsupp.add_apply,
      map_add, Matrix.add_apply]
  δ_one bj := by
    classical
    obtain ⟨b, j⟩ := bj
    ext ⟨c, l⟩
    rw [δ_apply, one_smul, coord_vb, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hcb : b = c
    · subst hcb
      by_cases hjl : j = l
      · subst hjl; simp
      · simp [hjl, Ne.symm hjl]
    · simp [hcb]
  δ_mul k k' bj cl := by
    obtain ⟨b, j⟩ := bj
    obtain ⟨c, l⟩ := cl
    rw [δ_apply, mul_smul, coord_smul, map_sum, Matrix.sum_apply, δ,
      Finsupp.onFinset_sum _ (fun _ => mul_zero _), Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, Matrix.mul_apply]
    rfl

end Bimod

/-! ### Degree-one elements of a tensor ring -/

section Deg1

open TensorRing

variable {K : Type u} [DivisionRing K] {B : Type u} (M : RightFreeBimod K B)

/-- The degree-one element `∑_γ m_γ f_γ` of `K[M]`. -/
noncomputable def ι₁ : (B →₀ K) →+ T M :=
  Finsupp.liftAddHom fun γ => (AddMonoidHom.mulLeft (preT M γ)).comp (lamT M).toAddMonoidHom

theorem ι₁_single (γ : B) (x : K) : ι₁ M (Finsupp.single γ x) = preT M γ * lamT M x := by
  simp [ι₁]

/-- Left multiplication by `d` on degree-one coefficients. -/
noncomputable def lmulN (d : K) : (B →₀ K) →+ (B →₀ K) :=
  Finsupp.liftAddHom fun β => AddMonoidHom.mk' (fun x => Finsupp.mapRange (· * x) (zero_mul x)
    (M.δ d β)) fun x y => by ext γ; simp [mul_add]

theorem lmulN_apply (d : K) (f : B →₀ K) (γ : B) :
    lmulN M d f γ = f.sum fun β x => M.δ d β γ * x := by
  rw [lmulN, Finsupp.liftAddHom_apply, Finsupp.sum_apply]
  rfl

theorem lamT_mul_ι₁ (d : K) (f : B →₀ K) : lamT M d * ι₁ M f = ι₁ M (lmulN M d f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add, hf, hg, map_add, map_add]
  | single β x =>
    rw [ι₁_single, ← mul_assoc, lamT_mul_preT, lmulN, Finsupp.liftAddHom_apply_single]
    change _ = ι₁ M (Finsupp.mapRange (· * x) (zero_mul x) (M.δ d β))
    rw [Finsupp.sum_mul, ι₁, Finsupp.liftAddHom_apply, Finsupp.sum_mapRange_index (by simp)]
    refine Finsupp.sum_congr fun γ _ => ?_
    simp [mul_assoc]

theorem ι₁_mul_lamT (d : K) (f : B →₀ K) :
    ι₁ M f * lamT M d = ι₁ M (Finsupp.mapRange (· * d) (zero_mul d) f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_mul, hf, hg, ← map_add]
    congr 1
    ext γ; simp [add_mul]
  | single β x =>
    rw [ι₁_single, Finsupp.mapRange_single, ι₁_single, mul_assoc, ← map_mul]

theorem toV_ι₁ (f : B →₀ K) : toV M (ι₁ M f) = f.sum fun γ x => Finsupp.single [γ] x := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, Finsupp.sum_add_index' (by simp) (by simp)]
  | single β x =>
    rw [ι₁_single, toV_preT_mul_lamT, Finsupp.sum_single_index (by simp)]

theorem toV_ι₁_single (f : B →₀ K) (γ : B) : toV M (ι₁ M f) [γ] = f γ := by
  classical
  rw [toV_ι₁, Finsupp.sum_apply]
  simp_rw [Finsupp.single_apply, List.singleton_inj]
  rw [Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

theorem aug_ι₁ (f : B →₀ K) : aug M (ι₁ M f) = 0 := by
  change toV M (ι₁ M f) [] = 0
  rw [toV_ι₁, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun γ _ => Finsupp.single_eq_of_ne (by simp)

/-- A product of two elements with zero constant term has no degree-one part. -/
theorem toV_mul_single_eq_zero {x y : T M} (hx : aug M x = 0) (hy : aug M y = 0) (γ : B) :
    toV M (x * y) [γ] = 0 := by
  classical
  have hx' : toV M x [] = 0 := hx
  have hy' : toV M y [] = 0 := hy
  rw [toV_mul, ρ_apply, Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun w hw => ?_
  have hw0 : w ≠ [] := by
    rintro rfl
    exact Finsupp.mem_support_iff.1 hw hx'
  change (preW w (lam M _ (toV M y))) [γ] = 0
  rw [preW_apply]
  by_cases h : ∃ z, w ++ z = [γ]
  · obtain ⟨z, hz⟩ := h
    have hz0 : z = [] := by
      have hl := congrArg List.length hz
      rw [List.length_append, List.length_singleton] at hl
      have : w.length ≠ 0 := by simpa using hw0
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    rw [← hz, Finsupp.mapDomain_apply_of_injective (f := fun t => w ++ t) (List.append_right_injective w),
      lam_apply_nil, hy', mul_zero]
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨z, hz⟩; exact h ⟨z, hz⟩)

end Deg1

/-! ### The elements `u ⊗ w` and the matrix `Γ` -/

section Gamma

open TensorRing

variable {F : Type u} [Field F] {D : Type u} [DivisionRing D] [Algebra F D] {n : ℕ}
  (α β : Matrix (Fin n) (Fin n) D) (hα : IsTotallyTranscendental F α)
  (hβ : IsTotallyTranscendental F β)

/-- The coordinates of `u ⊗ w ∈ N`: `(c, l) ↦ (φ_α(coord_c u) w)_l`. -/
noncomputable def nv (u w : Fin n → D) : B β hβ →₀ D :=
  Finsupp.onFinset ((coord β hβ u).support ×ˢ Finset.univ)
    (fun cl => (ratEval F α hα (coord β hβ u cl.1) *ᵥ w) cl.2) (by
      rintro ⟨c, l⟩ h
      refine Finset.mem_product.2 ⟨Finsupp.mem_support_iff.2 fun h0 => h ?_, Finset.mem_univ _⟩
      simp only [h0, map_zero, Matrix.zero_mulVec, Pi.zero_apply])

theorem nv_apply (u w : Fin n → D) (c : Idx β hβ) (l : Fin n) :
    nv α β hα hβ u w (c, l) = (ratEval F α hα (coord β hβ u c) *ᵥ w) l := rfl

theorem nv_add_left (u u' w : Fin n → D) :
    nv α β hα hβ (u + u') w = nv α β hα hβ u w + nv α β hα hβ u' w := by
  ext ⟨c, l⟩
  simp only [Finsupp.add_apply, nv_apply, coord_add, map_add, Matrix.add_mulVec, Pi.add_apply]

theorem nv_add_right (u w w' : Fin n → D) :
    nv α β hα hβ u (w + w') = nv α β hα hβ u w + nv α β hα hβ u w' := by
  ext ⟨c, l⟩
  simp only [Finsupp.add_apply, nv_apply, Matrix.mulVec_add, Pi.add_apply]

theorem nv_sum_left {ι : Type*} (s : Finset ι) (u : ι → Fin n → D) (w : Fin n → D) :
    nv α β hα hβ (∑ i ∈ s, u i) w = ∑ i ∈ s, nv α β hα hβ (u i) w :=
  map_sum (AddMonoidHom.mk' (fun u => nv α β hα hβ u w) fun u u' => nv_add_left α β hα hβ u u' w)
    u s

theorem nv_sum_right {ι : Type*} (s : Finset ι) (u : Fin n → D) (w : ι → Fin n → D) :
    nv α β hα hβ u (∑ i ∈ s, w i) = ∑ i ∈ s, nv α β hα hβ u (w i) :=
  map_sum (AddMonoidHom.mk' (fun w => nv α β hα hβ u w) fun w w' => nv_add_right α β hα hβ u w w')
    w s

theorem nv_sum {N : Type*} [AddCommMonoid N] (u w : Fin n → D) (g : B β hβ → D → N)
    (hg : ∀ x, g x 0 = 0) :
    (nv α β hα hβ u w).sum g = ∑ x ∈ (coord β hβ u).support ×ˢ Finset.univ, g x (nv α β hα hβ u w x) :=
  Finsupp.onFinset_sum _ hg

theorem lmulN_nv (d : D) (u w : Fin n → D) :
    lmulN (bimod α β hα hβ) d (nv α β hα hβ u w) = nv α β hα hβ (d • u) w := by
  ext ⟨c, l⟩
  rw [lmulN_apply, nv_sum _ _ _ _ _ _ _ (fun _ => mul_zero _), Finset.sum_product,
    nv_apply, coord_smul, map_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem mapRange_nv (d : D) (u w : Fin n → D) :
    Finsupp.mapRange (· * d) (zero_mul d) (nv α β hα hβ u w) =
      nv α β hα hβ u (fun j => w j * d) := by
  ext ⟨c, l⟩
  rw [Finsupp.mapRange_apply, nv_apply, nv_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem nv_vecMul (u w : Fin n → D) :
    nv α β hα hβ (u ᵥ* β) w = nv α β hα hβ u (α *ᵥ w) := by
  ext ⟨c, l⟩
  have h := coord_vecMul_ratEval β hβ u RatFunc.X
  rw [ratEval_X] at h
  rw [nv_apply, nv_apply, h, Finsupp.smul_apply, smul_eq_mul, mul_comm, map_mul, ratEval_X,
    Matrix.mulVec_mulVec]

theorem nv_ne_zero {u w : Fin n → D} (hu : u ≠ 0) (hw : w ≠ 0) : nv α β hα hβ u w ≠ 0 := by
  have hcu : coord β hβ u ≠ 0 := by
    intro h
    apply hu
    have := congrArg (toRow β hβ).symm ((bV β hβ).repr.injective (h.trans (map_zero _).symm))
    simpa using this
  obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hcu
  obtain ⟨v, hv⟩ := isUnit_ratEval α hα hc
  intro h0
  apply hw
  have hmv : ratEval F α hα (coord β hβ u c) *ᵥ w = 0 := by
    funext l
    have := congrArg (fun f => f (c, l)) h0
    simpa [nv_apply] using this
  rw [← hv] at hmv
  have := congrArg (fun x => (↑v⁻¹ : Matrix (Fin n) (Fin n) D) *ᵥ x) hmv
  simpa [Matrix.mulVec_mulVec] using this

/-- `u ⊗ w` in the tensor ring. -/
noncomputable def τ (u w : Fin n → D) : T (bimod α β hα hβ) :=
  ι₁ (bimod α β hα hβ) (nv α β hα hβ u w)

/-- The matrix `Γ_{ij} = e_iᵀ ⊗ e_j`. -/
noncomputable def Γ : Matrix (Fin n) (Fin n) (T (bimod α β hα hβ)) :=
  Matrix.of fun i j => τ α β hα hβ (Pi.single i 1) (Pi.single j 1)

theorem sum_single_smul (u : Fin n → D) : ∑ i, u i • (Pi.single i 1 : Fin n → D) = u := by
  funext m
  simp [Finset.sum_apply, Pi.single_apply]

theorem sum_single_mul (w : Fin n → D) : ∑ j, (fun m => (Pi.single j 1 : Fin n → D) m * w j) = w := by
  funext m
  simp [Finset.sum_apply, Pi.single_apply]

/-- **`β Γ = Γ α`** over the tensor ring. -/
theorem Γ_rel : β.map (lamT (bimod α β hα hβ)) * Γ α β hα hβ =
    Γ α β hα hβ * α.map (lamT (bimod α β hα hβ)) := by
  ext i j
  have h1 : ∑ k, β i k • (Pi.single k 1 : Fin n → D) = Pi.single i 1 ᵥ* β := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
  have h2 : ∑ k, (fun m => (Pi.single k 1 : Fin n → D) m * α k j) = α *ᵥ Pi.single j 1 := by
    funext m
    simp [Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.mul_apply, Matrix.map_apply, Γ, Matrix.of_apply, τ, lamT_mul_ι₁,
    ι₁_mul_lamT, lmulN_nv, mapRange_nv, ← map_sum, ← nv_sum_left, ← nv_sum_right, h1, h2,
    nv_vecMul]

end Gamma

/-! ### `Γ` is full -/

section Full

open TensorRing

theorem exists_vecMul_eq_zero {K : Type*} [DivisionRing K] {n r : ℕ} (hr : r < n)
    (A : Matrix (Fin n) (Fin r) K) : ∃ u : Fin n → K, u ≠ 0 ∧ u ᵥ* A = 0 := by
  have h := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.vecMulLinear A)
    (by simpa [Module.finrank_fin_fun] using hr)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨u, hu0, hu⟩

theorem exists_mulVec_eq_zero {K : Type*} [DivisionRing K] {n r : ℕ} (hr : r < n)
    (A : Matrix (Fin r) (Fin n) K) : ∃ w : Fin n → K, w ≠ 0 ∧ A *ᵥ w = 0 := by
  obtain ⟨u, hu0, hu⟩ := exists_vecMul_eq_zero (K := Kᵐᵒᵖ) hr
    (Matrix.of fun i k => MulOpposite.op (A k i))
  refine ⟨fun i => MulOpposite.unop (u i), fun h => hu0 ?_, ?_⟩
  · funext i
    exact MulOpposite.unop_injective (congrFun h i)
  · funext k
    apply MulOpposite.op_injective
    have := congrFun hu k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, MulOpposite.op_zero]
    rw [← MulOpposite.opAddEquiv_apply, map_sum]
    simpa [MulOpposite.op_mul] using this

variable {F : Type u} [Field F] {D : Type u} [DivisionRing D] [Algebra F D] {n : ℕ}
  (α β : Matrix (Fin n) (Fin n) D) (hα : IsTotallyTranscendental F α)
  (hβ : IsTotallyTranscendental F β)

theorem τ_eq_sum (u w : Fin n → D) : τ α β hα hβ u w =
    ∑ i, ∑ j, lamT (bimod α β hα hβ) (u i) * Γ α β hα hβ i j * lamT (bimod α β hα hβ) (w j) := by
  simp only [Γ, Matrix.of_apply, τ, lamT_mul_ι₁, ι₁_mul_lamT, lmulN_nv, mapRange_nv, ← map_sum,
    ← nv_sum_left, ← nv_sum_right, sum_single_mul, sum_single_smul]

/-- **`Γ` is full over the tensor ring.** -/
theorem Γ_isFull : FreeField.IsFull (Γ α β hα hβ) := by
  intro r hr P Q hPQ
  obtain ⟨u, hu0, hu⟩ := exists_vecMul_eq_zero hr (P.map (aug (bimod α β hα hβ)))
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero hr (Q.map (aug (bimod α β hα hβ)))
  have key : τ α β hα hβ u w = ∑ k, (∑ i, lamT (bimod α β hα hβ) (u i) * P i k) * (∑ j, Q k j * lamT (bimod α β hα hβ) (w j)) := by
    rw [τ_eq_sum, ← hPQ]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 (nv_ne_zero α β hα hβ hu0 hw0)
  apply hx
  have h1 := toV_ι₁_single (bimod α β hα hβ) (nv α β hα hβ u w) x
  change toV (bimod α β hα hβ) (τ α β hα hβ u w) [x] = _ at h1
  rw [← h1, key, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.zero_apply]
  refine Finset.sum_eq_zero fun k _ => toV_mul_single_eq_zero (bimod α β hα hβ) ?_ ?_ x
  · rw [map_sum]
    simp only [map_mul, aug_lamT]
    exact congrFun hu k
  · rw [map_sum]
    simp only [map_mul, aug_lamT]
    exact congrFun hw k

end Full

theorem δ_algebraMap {F : Type u} [Field F] {D : Type u} [DivisionRing D] [Algebra F D] {n : ℕ}
    (α β : Matrix (Fin n) (Fin n) D) (hα : IsTotallyTranscendental F α)
    (hβ : IsTotallyTranscendental F β) (f : F) (bj : B β hβ) :
    (bimod α β hα hβ).δ (algebraMap F D f) bj = Finsupp.single bj (algebraMap F D f) := by
  classical
  obtain ⟨b, j⟩ := bj
  have hsm : algebraMap F D f • vb β hβ b =
      vb β hβ b ᵥ* ratEval F β hβ (algebraMap F (RatFunc F) f) := by
    rw [ratEval_algebraMap, Matrix.algebraMap_eq_diagonal]
    funext i
    rw [Matrix.vecMul_diagonal]
    simp [Algebra.commutes]
  ext ⟨c, l⟩
  change δ α β hα hβ _ _ _ = _
  rw [δ_apply, hsm, coord_vecMul_ratEval, coord_vb, Finsupp.smul_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hbc : b = c
  · subst hbc
    by_cases hjl : j = l
    · subst hjl
      simp only [smul_eq_mul, ite_true, mul_one, ratEval_algebraMap,
        Matrix.algebraMap_matrix_apply]
    · simp only [smul_eq_mul, ite_true, mul_one, ratEval_algebraMap,
        Matrix.algebraMap_matrix_apply, Prod.mk.injEq, true_and]
      simp [hjl, Ne.symm hjl]
  · simp [hbc]

end MatrixHNN

open MatrixHNN in
/-- **Matrix HNN extension** (cf. Cohn, *Skew Fields*, Lemma 5.5.4 / Th. 5.5.5). Two totally
transcendental `n × n` matrices over a skew field `D` (over a central subfield `F`) become
conjugate over some skew field `L ⊇ D` (over `F`). -/
theorem exists_matrix_conj {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] {n : ℕ}
    (α β : Matrix (Fin n) (Fin n) D) (hα : IsTotallyTranscendental F α)
    (hβ : IsTotallyTranscendental F β) :
    ∃ (L : Type u) (_ : DivisionRing L) (_ : Algebra F L) (e : D →ₐ[F] L)
      (γ : Matrix (Fin n) (Fin n) L), IsUnit γ ∧ γ * α.map e = β.map e * γ := by
  classical
  obtain ⟨L, _, ι, hι⟩ := TensorRing.hasUniversalFieldOfFractions (bimod α β hα hβ)
  let φ : F →+* L := (ι.comp (TensorRing.lamT (bimod α β hα hβ))).comp (algebraMap F D)
  have hcentT : ∀ f (r : TensorRing.T (bimod α β hα hβ)),
      Commute (TensorRing.lamT (bimod α β hα hβ) (algebraMap F D f)) r := fun f r =>
    TensorRing.commute_lamT _ _ (δ_algebraMap α β hα hβ f) (fun k => Algebra.commutes f k) r
  have hφ : ∀ f z, φ f * z = z * φ f := by
    intro f
    let S : Subfield L :=
      { Subring.centralizer ({φ f} : Set L) with
        inv_mem' := fun z hz => by
          have hz' : φ f * z = z * φ f :=
            (Subring.mem_centralizer_iff.1 hz (φ f) (Set.mem_singleton _))
          refine Subring.mem_centralizer_iff.2 fun g hg => ?_
          rw [Set.mem_singleton_iff.1 hg]
          exact (Commute.inv_right₀ hz') }
    have hS : S = ⊤ := hι.subfield_eq_top fun r => by
      refine Subring.mem_centralizer_iff.2 fun g hg => ?_
      rw [Set.mem_singleton_iff.1 hg]
      change ι (TensorRing.lamT _ (algebraMap F D f)) * ι r = ι r * ι (TensorRing.lamT _ _)
      rw [← map_mul, ← map_mul, (hcentT f r).eq]
    intro z
    have hz : z ∈ S := hS ▸ Subfield.mem_top z
    exact Subring.mem_centralizer_iff.1 hz (φ f) (Set.mem_singleton _)
  let _ : Algebra F L := φ.toAlgebra' hφ
  refine ⟨L, inferInstance, inferInstance,
    { ι.comp (TensorRing.lamT (bimod α β hα hβ)) with commutes' := fun f => rfl },
    (Γ α β hα hβ).map ι, hι.fullInverting n _ (Γ_isFull α β hα hβ), ?_⟩
  have h := congrArg (fun m => m.map ι) (Γ_rel α β hα hβ)
  simp only [Matrix.map_mul, Matrix.map_map] at h
  exact h.symm

end DartLean
