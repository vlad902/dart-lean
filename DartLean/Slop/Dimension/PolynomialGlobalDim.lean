module

public import DartLean.Slop.Modules.RestrictScalarsProjective
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import Mathlib.RingTheory.Polynomial.Opposites
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! # `gl.dim S[X] ≤ gl.dim S + 1` for an arbitrary (noncommutative) ring `S`

The upper half of the Eilenberg–Rosenberg–Zelinsky theorem (S. Eilenberg, A. Rosenberg,
D. Zelinsky, *On the dimension of modules and algebras VIII*, Nagoya Math. J. **12** (1957)
71–93; also McConnell–Robson, *Noncommutative Noetherian Rings*, 7.5.3, and Lam, *Lectures on
Modules and Rings*, (5.36) for the commutative case).

For an `S`-module `N`, `Ind N = ℕ →₀ N` is the induced module `S[X] ⊗_S N` (`Xⁱ ⊗ m` is
`single i m`); its `S[X]`-module structure is `Polynomial.eval₂RingHom'` of the coordinatewise
`S`-action and the shift.  The proof:

* `PolyInd.lift` — the adjunction: an additive `φ : N → B` into an `S[X]`-module with
  `φ (a • m) = C a • φ m` extends to an `S[X]`-linear `Ind N → B`, `single i m ↦ Xⁱ • φ m`.
* `PolyInd.projective` — `Ind` of a projective `S`-module is a projective `S[X]`-module, and
  `PolyInd.map` is exact, so `pd_{S[X]} (Ind N) ≤ pd_S N` (`hasProjectiveDimensionLT_ind`).
* for an `S[X]`-module `M`, `0 → Ind M → Ind M → M → 0` with
  `δ (single i m) = single (i+1) m − single i (X • m)` and `ε (single i m) = Xⁱ • m` is exact
  (`PolyInd.delta_injective`, `PolyInd.exact_delta_eps`), so `pd_{S[X]} M ≤ pd_S M + 1`.
* `globalDimension_polynomial_le` — `gl.dim S ≤ n → gl.dim S[X] ≤ n + 1`.
-/

universe u

open CategoryTheory Polynomial

namespace DartLean

namespace PolyInd

variable {S : Type u} [Ring S]

section Ind

variable (N : Type u) [AddCommGroup N] [Module S N]

/-- `Ind N = ℕ →₀ N`, the induced `S[X]`-module `S[X] ⊗_S N`. -/
def Ind : Type u := ℕ →₀ N

noncomputable instance : AddCommGroup (Ind N) := inferInstanceAs (AddCommGroup (ℕ →₀ N))

/-- The shift `single i m ↦ single (i + 1) m`, i.e. multiplication by `X`. -/
noncomputable def shiftEnd : AddMonoid.End (ℕ →₀ N) := Finsupp.mapDomain.addMonoidHom (· + 1)

theorem commute_shiftEnd (a : S) :
    Commute (Module.toAddMonoidEnd S (ℕ →₀ N) a) (shiftEnd N) := by
  refine Finsupp.addHom_ext fun i m => ?_
  change a • Finsupp.mapDomain (· + 1) (Finsupp.single i m) =
    Finsupp.mapDomain (· + 1) (a • Finsupp.single i m)
  simp [Finsupp.mapDomain_single, Finsupp.smul_single]

/-- The action of `S[X]` on `ℕ →₀ N`. -/
noncomputable def indHom : S[X] →+* AddMonoid.End (ℕ →₀ N) :=
  eval₂RingHom' (Module.toAddMonoidEnd S (ℕ →₀ N)) (shiftEnd N) (commute_shiftEnd N)

noncomputable instance : Module S[X] (Ind N) := Module.compHom (ℕ →₀ N) (indHom N)

variable {N}

/-- `Xⁱ ⊗ m`. -/
noncomputable def single (i : ℕ) (m : N) : Ind N := Finsupp.single i m

theorem smul_def (p : S[X]) (v : Ind N) :
    p • v = (indHom N p (show ℕ →₀ N from v) : Ind N) := rfl

theorem C_smul_single (a : S) (i : ℕ) (m : N) :
    (C a : S[X]) • single i m = single i (a • m) := by
  change eval₂ (Module.toAddMonoidEnd S (ℕ →₀ N)) (shiftEnd N) (C a)
    (Finsupp.single i m) = Finsupp.single i (a • m)
  rw [eval₂_C]
  exact Finsupp.smul_single a i m

theorem X_smul_single (i : ℕ) (m : N) : (X : S[X]) • single i m = single (i + 1) m := by
  change eval₂ (Module.toAddMonoidEnd S (ℕ →₀ N)) (shiftEnd N) X
    (Finsupp.single i m) = Finsupp.single (i + 1) m
  rw [eval₂_X]
  exact Finsupp.mapDomain_single

theorem X_pow_smul_single (i j : ℕ) (m : N) :
    (X ^ i : S[X]) • single j m = single (j + i) m := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_smul, ih, X_smul_single, add_assoc]

theorem single_add (i : ℕ) (m m' : N) : single i (m + m') = single i m + single i m' :=
  Finsupp.single_add i m m'

theorem single_zero (i : ℕ) : single i (0 : N) = 0 := Finsupp.single_zero i

theorem single_sub (i : ℕ) (m m' : N) : single i (m - m') = single i m - single i m' :=
  Finsupp.single_sub i m m'

theorem single_eq_X_pow_smul (i : ℕ) (m : N) :
    single i m = (X ^ i : S[X]) • single 0 m := by
  rw [X_pow_smul_single, zero_add]

/-- Induction principle for `Ind N`. -/
theorem induction {motive : Ind N → Prop} (v : Ind N) (h0 : motive 0)
    (hadd : ∀ v w, motive v → motive w → motive (v + w))
    (hsingle : ∀ i m, motive (single i m)) : motive v :=
  Finsupp.induction_linear (motive := motive) v h0 hadd hsingle

/-- `S[X]`-linear maps out of `Ind N` are determined by their values on `single 0 m`. -/
theorem ext {B : Type*} [AddCommGroup B] [Module S[X] B] {f g : Ind N →ₗ[S[X]] B}
    (h : ∀ m, f (single 0 m) = g (single 0 m)) : f = g := by
  refine LinearMap.ext fun v => induction (motive := fun v => f v = g v) v (by rw [map_zero, map_zero])
    (fun v w hv hw => by rw [map_add, map_add, hv, hw]) fun i m => ?_
  rw [single_eq_X_pow_smul (S := S), map_smul, map_smul, h]

end Ind

section Lift

variable {N : Type u} [AddCommGroup N] [Module S N] {B : Type*} [AddCommGroup B] [Module S[X] B]

/-- The additive map `Ind N → B`, `single i m ↦ Xⁱ • φ m`. -/
noncomputable def liftAdd (S : Type u) [Ring S] {N : Type u} [AddCommGroup N] [Module S[X] B]
    (φ : N →+ B) : Ind N →+ B :=
  Finsupp.liftAddHom fun i => (DistribSMul.toAddMonoidHom B (X ^ i : S[X])).comp φ

omit [Module S N] in
theorem liftAdd_single (φ : N →+ B) (i : ℕ) (m : N) :
    liftAdd S φ (single i m) = (X ^ i : S[X]) • φ m :=
  Finsupp.liftAddHom_apply_single
    (fun i => (DistribSMul.toAddMonoidHom B (X ^ i : S[X])).comp φ) i m

/-- **The adjunction `Ind ⊣ restriction`**: `φ : N → B` with `φ (a • m) = C a • φ m` extends to
an `S[X]`-linear map `Ind N → B`. -/
noncomputable def lift (φ : N →+ B) (hφ : ∀ (a : S) (m : N), φ (a • m) = (C a : S[X]) • φ m) :
    Ind N →ₗ[S[X]] B where
  toFun := liftAdd S φ
  map_add' := map_add _
  map_smul' p v := by
    have hC : ∀ (a : S) (v : Ind N), liftAdd S φ ((C a : S[X]) • v) = (C a : S[X]) • liftAdd S φ v :=
      fun a v => induction (motive := fun v =>
        liftAdd S φ ((C a : S[X]) • v) = (C a : S[X]) • liftAdd S φ v) v (by rw [smul_zero, map_zero, smul_zero])
        (fun v w hv hw => by rw [smul_add, map_add, hv, hw, map_add, smul_add]) fun i m => by
          rw [C_smul_single, liftAdd_single, liftAdd_single, hφ, smul_smul, smul_smul,
            X_pow_mul]
    have hX : ∀ v : Ind N, liftAdd S φ ((X : S[X]) • v) = (X : S[X]) • liftAdd S φ v :=
      fun v => induction (motive := fun v =>
        liftAdd S φ ((X : S[X]) • v) = (X : S[X]) • liftAdd S φ v) v (by rw [smul_zero, map_zero, smul_zero])
        (fun v w hv hw => by rw [smul_add, map_add, hv, hw, map_add, smul_add]) fun i m => by
          rw [X_smul_single, liftAdd_single, liftAdd_single, smul_smul, pow_succ']
    rw [RingHom.id_apply]
    induction p using Polynomial.induction_on generalizing v with
    | C a => exact hC a v
    | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, mul_smul, ih, hX]
      simp only [mul_smul]

@[simp]
theorem lift_single (φ : N →+ B) (hφ : ∀ (a : S) (m : N), φ (a • m) = (C a : S[X]) • φ m)
    (i : ℕ) (m : N) :
    lift φ hφ (single i m) = (X ^ i : S[X]) • φ m :=
  liftAdd_single φ i m

end Lift

section Map

variable {N N' N'' : Type u} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
  [AddCommGroup N''] [Module S N'']

omit [Module S N] in
/-- The underlying finitely supported function. -/
def toF (v : Ind N) : ℕ →₀ N := v

omit [Module S N] in
/-- An element of `Ind N` from a finitely supported function. -/
def ofF (v : ℕ →₀ N) : Ind N := v

omit [Module S N] in
@[simp] theorem toF_ofF (v : ℕ →₀ N) : toF (ofF v) = v := rfl

omit [Module S N] in
theorem toF_injective : Function.Injective (toF : Ind N → ℕ →₀ N) := fun _ _ h => h

omit [Module S N] in
@[simp] theorem toF_zero : toF (0 : Ind N) = 0 := rfl

omit [Module S N] in
@[simp] theorem toF_add (v w : Ind N) : toF (v + w) = toF v + toF w := rfl

omit [Module S N] in
@[simp] theorem toF_single (i : ℕ) (m : N) : toF (single i m) = Finsupp.single i m := rfl

omit [Module S N] in
/-- `single i` as an additive map. -/
noncomputable def singleHom (i : ℕ) : N →+ Ind N := Finsupp.singleAddHom i

omit [Module S N] in
@[simp] theorem singleHom_apply (i : ℕ) (m : N) : singleHom i m = single i m := rfl

variable (S) in
/-- `Ind` on morphisms: `Xⁱ ⊗ m ↦ Xⁱ ⊗ f m`. -/
noncomputable def map (f : N →ₗ[S] N') : Ind N →ₗ[S[X]] Ind N' :=
  lift (S := S) ((singleHom 0).comp f.toAddMonoidHom) fun a m => by
    change single 0 (f (a • m)) = (C a : S[X]) • single 0 (f m)
    rw [map_smul, C_smul_single]

theorem map_single (f : N →ₗ[S] N') (i : ℕ) (m : N) :
    map S f (single i m) = single i (f m) := by
  rw [map, lift_single]
  change (X ^ i : S[X]) • single 0 (f m) = _
  rw [X_pow_smul_single, zero_add]

theorem map_apply (f : N →ₗ[S] N') (v : Ind N) :
    toF (map S f v) = Finsupp.mapRange f f.map_zero (toF v) := by
  induction v using induction with
  | h0 => rw [map_zero, toF_zero, toF_zero, Finsupp.mapRange_zero]
  | hadd v w hv hw =>
    rw [map_add, toF_add, toF_add, hv, hw]
    exact (Finsupp.mapRange_add (fun _ _ => f.map_add _ _) _ _).symm
  | hsingle i m =>
    rw [map_single, toF_single, toF_single]
    exact (Finsupp.mapRange_single).symm

theorem map_injective {f : N →ₗ[S] N'} (hf : Function.Injective f) :
    Function.Injective (map S f) := fun v w h => by
  have := congrArg toF h
  rw [map_apply, map_apply] at this
  exact toF_injective (Finsupp.mapRange_injective _ _ hf this)

theorem map_surjective {f : N →ₗ[S] N'} (hf : Function.Surjective f) :
    Function.Surjective (map S f) := fun w => by
  obtain ⟨v, hv⟩ := Finsupp.mapRange_surjective _ f.map_zero hf (toF w)
  exact ⟨ofF v, toF_injective (by rw [map_apply, toF_ofF]; exact hv)⟩

theorem map_exact {f : N →ₗ[S] N'} {g : N' →ₗ[S] N''} (h : Function.Exact f g) :
    Function.Exact (map S f) (map S g) := by
  classical
  intro y
  constructor
  · intro hy
    have hy' : ∀ i, g (toF y i) = 0 := fun i => by
      have := congrArg (fun v : Ind N'' => toF v i) hy
      simpa [map_apply] using this
    have hex : ∀ i, ∃ x, f x = toF y i := fun i => (h _).mp (hy' i)
    let x : ℕ →₀ N := Finsupp.onFinset (toF y).support
      (fun i => if toF y i = 0 then 0 else (hex i).choose)
      (fun i hi => by
        rw [Finsupp.mem_support_iff]
        intro h0; exact hi (by simp [h0]))
    refine ⟨ofF x, toF_injective (Finsupp.ext fun i => ?_)⟩
    rw [map_apply, Finsupp.mapRange_apply, toF_ofF]
    rw [Finsupp.onFinset_apply]
    split_ifs with h0
    · rw [h0, map_zero]
    · exact (hex i).choose_spec
  · rintro ⟨x, rfl⟩
    refine toF_injective (Finsupp.ext fun i => ?_)
    rw [map_apply, Finsupp.mapRange_apply, map_apply, Finsupp.mapRange_apply]
    exact (h _).mpr ⟨_, rfl⟩

end Map

section Projective

variable {N : Type u} [AddCommGroup N] [Module S N]

/-- **`Ind` of a projective module is projective.** -/
theorem projective [Module.Projective S N] : Module.Projective S[X] (Ind N) := by
  classical
  obtain ⟨s₀, hs₀⟩ := Module.projective_def'.mp (inferInstance : Module.Projective S N)
  let τ : (N →₀ S) →+ (Ind N →₀ S[X]) :=
    Finsupp.liftAddHom fun n => (Finsupp.singleAddHom (single 0 n)).comp
      (C : S →+* S[X]).toAddMonoidHom
  have hτ : ∀ (a : S) (f : N →₀ S), τ (a • f) = (C a : S[X]) • τ f := fun a f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]
    | single n b =>
      simp only [τ, Finsupp.smul_single, smul_eq_mul, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.singleAddHom_apply,
        RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_mul]
  have hτs : ∀ f : N →₀ S, Finsupp.linearCombination S[X] id (τ f) =
      single 0 (Finsupp.linearCombination S id f) := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => simp [single_zero]
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, single_add]
    | single n b =>
      simp only [τ, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_comp, Function.comp_apply,
        Finsupp.singleAddHom_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
        Finsupp.linearCombination_single, id_eq]
      exact C_smul_single b 0 n
  let i : Ind N →ₗ[S[X]] (Ind N →₀ S[X]) :=
    lift (S := S) (τ.comp s₀.toAddMonoidHom) fun a m => by
      change τ (s₀ (a • m)) = _
      rw [map_smul]; exact hτ a (s₀ m)
  refine Module.Projective.of_split i (Finsupp.linearCombination S[X] id) (ext fun m => ?_)
  change Finsupp.linearCombination S[X] id (i (single 0 m)) = single 0 m
  rw [lift_single, pow_zero, one_smul]
  change Finsupp.linearCombination S[X] id (τ (s₀ m)) = single 0 m
  rw [hτs]
  exact congrArg (single 0) (LinearMap.congr_fun hs₀ m)

end Projective

/-- **`Ind` does not raise projective dimension**: `pd_{S[X]} (Ind N) ≤ pd_S N`. -/
theorem hasProjectiveDimensionLT_ind :
    ∀ (n : ℕ) (N : ModuleCat.{u} S), HasProjectiveDimensionLT N n →
      HasProjectiveDimensionLT (ModuleCat.of S[X] (Ind N)) n
  | 0, N, h => by
    rw [hasProjectiveDimensionLT_zero_iff_isZero] at h ⊢
    have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp h
    have : Subsingleton (Ind N) := inferInstanceAs (Subsingleton (ℕ →₀ N))
    exact ModuleCat.isZero_of_subsingleton _
  | 1, N, h => by
    have hN : Projective N := projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective S N := (IsProjective.iff_projective N).mpr hN
    have : Module.Projective S[X] (Ind N) := projective
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (ModuleCat.of S[X] (Ind N))).mp this)
  | n + 2, N, h => by
    let C₀ := freePres N
    have hC₀ := freePres_shortExact N
    have h₁ : HasProjectiveDimensionLT C₀.X₁ (n + 1) :=
      (hC₀.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp h
    let C₁ : ShortComplex (ModuleCat.{u} S[X]) :=
      { X₁ := ModuleCat.of S[X] (Ind C₀.X₁)
        X₂ := ModuleCat.of S[X] (Ind C₀.X₂)
        X₃ := ModuleCat.of S[X] (Ind N)
        f := ModuleCat.ofHom (map S C₀.f.hom)
        g := ModuleCat.ofHom (map S C₀.g.hom)
        zero := by
          ext v
          exact ((map_exact (S := S) (LinearMap.exact_subtype_ker_map _)) _).mpr ⟨v, rfl⟩ }
    have hC₁ : C₁.ShortExact :=
      ModuleCat.shortComplex_shortExact C₁ (map_exact (LinearMap.exact_subtype_ker_map _))
        (map_injective Subtype.val_injective)
        (map_surjective (Finsupp.linearCombination_surjective (M := (N : Type u)) S
          Function.surjective_id))
    have : Module.Projective S[X] (Ind C₀.X₂) := projective
    have hP : Projective C₁.X₂ :=
      (IsProjective.iff_projective (ModuleCat.of S[X] (Ind C₀.X₂))).mp this
    exact (hC₁.hasProjectiveDimensionLT_X₃_iff n hP).mpr
      (hasProjectiveDimensionLT_ind (n + 1) _ h₁)

section Resolution

variable (M : ModuleCat.{u} S[X])

/-- An `S[X]`-module regarded as an `S`-module. -/
noncomputable abbrev res : ModuleCat.{u} S := (ModuleCat.restrictScalars (C : S →+* S[X])).obj M

/-- Multiplication by `X`, as an additive endomorphism of `res M`. -/
noncomputable def Xres : res M →+ res M := DistribSMul.toAddMonoidHom M (X : S[X])

/-- The augmentation `ε : S[X] ⊗_S M → M`, `Xⁱ ⊗ m ↦ Xⁱ • m`. -/
noncomputable def eps : Ind (res M) →ₗ[S[X]] M :=
  lift (S := S) (AddMonoidHom.id M) fun _ _ => rfl

/-- `δ : S[X] ⊗_S M → S[X] ⊗_S M`, `Xⁱ ⊗ m ↦ Xⁱ⁺¹ ⊗ m − Xⁱ ⊗ X m`. -/
noncomputable def delta : Ind (res M) →ₗ[S[X]] Ind (res M) :=
  lift (S := S) (singleHom 1 - (singleHom 0).comp (Xres M)) fun a m => by
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
      singleHom_apply, smul_sub, C_smul_single]
    congr 2
    change (X : S[X]) • (C a • (show M from m)) = C a • ((X : S[X]) • (show M from m))
    rw [smul_smul, smul_smul, X_mul_C]

/-- `m ↦ 1 ⊗ m`, as an additive map `M → Ind (res M)`. -/
noncomputable def ι0 : M →+ Ind (res M) := singleHom (N := res M) 0

variable {M}

theorem eps_single (i : ℕ) (m : res M) :
    eps M (single i m) = (X ^ i : S[X]) • (show M from m) :=
  lift_single _ _ i m

theorem delta_single (i : ℕ) (m : res M) :
    delta M (single i m) = single (i + 1) m - single i (Xres M m) := by
  rw [delta, lift_single]
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    singleHom_apply, smul_sub, X_pow_smul_single]
  rw [add_comm 1 i, zero_add]

/-- The contracting homotopy on single terms: `hh (i + 1) m = Xⁱ ⊗ m + hh i (X m)`. -/
noncomputable def hh : ℕ → (res M →+ Ind (res M))
  | 0 => 0
  | i + 1 => singleHom i + (hh i).comp (Xres M)

/-- The contracting homotopy `H : Ind M → Ind M`. -/
noncomputable def H (v : Ind (res M)) : Ind (res M) := Finsupp.liftAddHom hh (toF v)

theorem H_add (v w : Ind (res M)) : H (v + w) = H v + H w := by
  simp [H]

theorem H_sub (v w : Ind (res M)) : H (v - w) = H v - H w :=
  eq_sub_of_add_eq (by rw [← H_add, sub_add_cancel])

theorem hh_succ (i : ℕ) (m : res M) : hh (i + 1) m = single i m + hh i (Xres M m) := rfl

theorem H_single (i : ℕ) (m : res M) : H (single i m) = hh i m :=
  Finsupp.liftAddHom_apply_single _ i m

theorem H_delta (v : Ind (res M)) : H (delta M v) = v := by
  induction v using induction with
  | h0 => rw [map_zero]; rfl
  | hadd v w hv hw => rw [map_add, H_add, hv, hw]
  | hsingle i m =>
    rw [delta_single, H_sub, H_single, H_single, hh_succ, add_sub_cancel_right]

theorem delta_H_add (v : Ind (res M)) :
    delta M (H v) + ι0 M (eps M v) = v := by
  induction v using induction with
  | h0 =>
    rw [show H (0 : Ind (res M)) = 0 from rfl, map_zero, map_zero, map_zero, add_zero]
  | hadd v w hv hw =>
    rw [H_add, map_add, map_add]
    rw [map_add (ι0 M)]
    nth_rewrite 3 [← hv]; nth_rewrite 3 [← hw]
    abel
  | hsingle i m =>
    rw [H_single, eps_single]
    induction i generalizing m with
    | zero =>
      change delta M 0 + _ = _
      rw [map_zero, zero_add, pow_zero, one_smul]
      rfl
    | succ i ih =>
      have h := ih (Xres M m)
      rw [hh_succ, map_add, delta_single]
      have hX : (X ^ (i + 1) : S[X]) • (show M from m) =
          (X ^ i : S[X]) • (show M from Xres M m) := by
        rw [pow_succ, mul_smul]; rfl
      rw [hX, ← sub_eq_iff_eq_add.mpr h.symm]
      abel

theorem eps_delta (v : Ind (res M)) : eps M (delta M v) = 0 := by
  have : (eps M).comp (delta M) = 0 := ext (S := S) fun m => by
    rw [LinearMap.comp_apply, delta_single, map_sub, eps_single, eps_single, LinearMap.zero_apply,
      zero_add, pow_one, pow_zero, one_smul]
    exact sub_self _
  exact LinearMap.congr_fun this v

theorem delta_injective : Function.Injective (delta M) := fun v w h => by
  rw [← H_delta v, ← H_delta w, h]

theorem eps_surjective : Function.Surjective (eps M) := fun m =>
  ⟨ι0 M m, (eps_single (M := M) 0 m).trans (by rw [pow_zero, one_smul])⟩

theorem exact_delta_eps : Function.Exact (delta M) (eps M) := fun y =>
  ⟨fun hy => ⟨H y, by have := delta_H_add y; rwa [hy, map_zero, add_zero] at this⟩,
    fun ⟨v, hv⟩ => hv ▸ eps_delta v⟩

/-- **`pd_{S[X]} M ≤ pd_{S[X]} (S[X] ⊗_S M) + 1`**, via `0 → Ind M → Ind M → M → 0`. -/
theorem hasProjectiveDimensionLT_succ_of_ind (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of S[X] (Ind (res M))) n) :
    HasProjectiveDimensionLT M (n + 1) := by
  let C₁ : ShortComplex (ModuleCat.{u} S[X]) :=
    { X₁ := ModuleCat.of S[X] (Ind (res M))
      X₂ := ModuleCat.of S[X] (Ind (res M))
      X₃ := M
      f := ModuleCat.ofHom (delta M)
      g := ModuleCat.ofHom (eps M)
      zero := by ext v; exact eps_delta v }
  have hC₁ : C₁.ShortExact :=
    ModuleCat.shortComplex_shortExact C₁ exact_delta_eps delta_injective eps_surjective
  have h₂ : HasProjectiveDimensionLT C₁.X₂ (n + 1) :=
    hasProjectiveDimensionLT_of_ge (X := C₁.X₂) n (n + 1) (Nat.le_succ n)
  exact hC₁.hasProjectiveDimensionLT_X₃ n h h₂

end Resolution

end PolyInd

open PolyInd in
/-- **`gl.dim S[X] ≤ gl.dim S + 1`** (Eilenberg–Rosenberg–Zelinsky), for an arbitrary ring `S`. -/
theorem globalDimension_polynomial_le {S : Type u} [Ring S] (n : ℕ)
    (h : globalDimension.{u} S ≤ n) : globalDimension.{u} S[X] ≤ (n + 1 : ℕ) := by
  rw [globalDimension_le_iff] at h ⊢
  intro M
  exact hasProjectiveDimensionLT_succ_of_ind (n + 1)
    (hasProjectiveDimensionLT_ind (n + 1) _ (h (res M)))

/-- The right-handed version: `r.gl.dim S[X] ≤ r.gl.dim S + 1`. -/
theorem globalDimension_polynomial_op_le {S : Type u} [Ring S] (n : ℕ)
    (h : globalDimension.{u} Sᵐᵒᵖ ≤ n) : globalDimension.{u} S[X]ᵐᵒᵖ ≤ (n + 1 : ℕ) := by
  rw [globalDimension_eq_of_ringEquiv (opRingEquiv S)]
  exact globalDimension_polynomial_le n h

end DartLean
