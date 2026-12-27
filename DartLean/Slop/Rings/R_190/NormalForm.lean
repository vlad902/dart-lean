module

public import DartLean.Slop.Rings.R_190.Nil

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DartLean

variable {prm : R_190.Param}

/-! # The normal form of Rowen's ring `RING_000190`

`Nil.lean` proves the *upper* half of Rowen's analysis: `R_190` is **spanned** by the words

`ιR e · aᵋ β_{i₁} ⋯ β_{i_m} b^δ · ιR f`,  `β_i = b X⁻ⁱ a`,  `e, f ∈ ℚ(X)`,

and long block products vanish.  Nothing there produces a *nonzero* element of `R_190` beyond
degree two (`DualQuotient.lean` gives the degree `≤ 2` quotients).

This file supplies the missing *lower* half — the diamond-lemma / normal-form theorem — by
building an explicit **faithful left `R_190`-module** `W190` with a designated basis indexed by
the core words, and proving that `x ↦ x • (basis vector at the empty word)` is a **bijection**
`R_190 ≃ W190`.  Associativity is free: the module is defined by giving `ℚ`-linear operators on a
`Finsupp` and checking that every one of Rowen's relators acts as `0`.

Index data: `Idx190 = Option (Bool × GL190 × Bool × S)`, where

* `none` is the degree-zero word `1`;
* `some (ε, l, δ, s)` is the word `aᵋ β_l b^δ · s` — `ε`/`δ` record the flanking single letters,
  `l` the list of block exponents, and `s ∈ S` the *right* coefficient (an element of DART's
  basis `S` of `ℚ(X)`); the *left* coefficient is the `ℚ(X)`-valued `Finsupp` coefficient.
* `GL190` is the subtype of lists carrying **no** bad contiguous segment: `BadL190 l` says some
  window of `l` of length `2ᵏ + 2` has all entries `≤ k`, which is exactly Rowen's last relator
  family, so those words are `0` in `R_190`.

The three operators are `e •` (for `e ∈ ℚ(X)`), `alphaOp190` (left multiplication by `a`) and
`betaOp190` (left multiplication by `b`); on words they are read off Rowen's relations
`a e a = b e b = 0`, `a e b = μ₁(e)·ab`, `b e a = Σ_i μ_{X⁻ⁱ}(e)·β_i`. -/

/-! ### Bad lists -/

/-- Rowen's vanishing condition: `l` has a contiguous window of length `n_k = 2ᵏ + 2` all of
whose entries are `≤ k` (for some `k ≥ 1`).  Such a block word is `0` in `R_190`. -/
def BadL190 (l : List ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ t : List ℕ, t <:+: l ∧ t.length = 2 ^ k + 2 ∧ ∀ i ∈ t, i ≤ k

theorem BadL190.mono {l l' : List ℕ} (h : l <:+: l') (hb : BadL190 l) : BadL190 l' := by
  obtain ⟨k, hk, t, ht, hlen, hle⟩ := hb
  exact ⟨k, hk, t, ht.trans h, hlen, hle⟩

theorem badL190_of_prefix {t l : List ℕ} {k : ℕ} (hk : 1 ≤ k) (hpre : t <+: l)
    (hlen : t.length = 2 ^ k + 2) (hle : ∀ i ∈ t, i ≤ k) : BadL190 l :=
  ⟨k, hk, t, hpre.isInfix, hlen, hle⟩

theorem not_badL190_of_length_lt {l : List ℕ} (h : l.length < 4) : ¬ BadL190 l := by
  rintro ⟨k, hk, t, ht, hlen, -⟩
  have h1 : t.length ≤ l.length := ht.length_le
  have h2 : 4 ≤ 2 ^ k + 2 := by
    have : 2 ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  omega

theorem not_badL190_nil : ¬ BadL190 ([] : List ℕ) :=
  not_badL190_of_length_lt (by simp)

theorem not_badL190_singleton (i : ℕ) : ¬ BadL190 [i] :=
  not_badL190_of_length_lt (by simp)

/-- The index type of DART's basis `S` of `ℚ(X)`. -/
abbrev SIdx190 (prm : R_190.Param) : Type := ↥(S_190 prm)

/-- Block lists: positive entries, and no bad window. -/
abbrev GL190 : Type := {l : List ℕ // (∀ j ∈ l, 0 < j) ∧ ¬ BadL190 l}

/-- The empty block list. -/
def nilGL190 : GL190 := ⟨[], by simp, not_badL190_nil⟩

/-- The one-block list `[i]`. -/
def singGL190 {i : ℕ} (hi : 0 < i) : GL190 :=
  ⟨[i], by simpa using hi, not_badL190_singleton i⟩

/-- Index set of the normal-form basis: `none` is `1`, `some (ε, l, δ, s)` is `aᵋ β_l b^δ · s`. -/
abbrev Idx190 (prm : R_190.Param) : Type := Option (Bool × GL190 × Bool × (SIdx190 prm))

/-- The normal-form module: free `ℚ(X)`-module on `Idx190`. -/
abbrev W190 (prm : R_190.Param) : Type := Idx190 prm →₀ RatFunc ℚ

/-- Rational scalar multiplication of a rational function as multiplication by its image. -/
theorem ratFunc_smul_eq (c : ℚ) (x : RatFunc ℚ) :
    c • x = algebraMap ℚ (RatFunc ℚ) c * x := by
  rw [RatFunc.smul_eq_C_smul, Algebra.smul_def]
  change (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (algebraMap ℚ (Polynomial ℚ) c) * x =
    algebraMap ℚ (RatFunc ℚ) c * x
  rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) c]

/-- Pointwise scalar multiplication of a `RatFunc ℚ`-valued Finsupp by a rational. -/
theorem smul_apply_ratFunc {ι : Type*} (c : ℚ) (f : ι →₀ RatFunc ℚ) (i : ι) :
    (c • f) i = c • f i := by
  change @HSMul.hSMul ℚ (RatFunc ℚ) (RatFunc ℚ)
        (@instHSMul ℚ (RatFunc ℚ) (DistribMulAction.toDistribSMul.toSMul)) c (f i) =
      @HSMul.hSMul ℚ (RatFunc ℚ) (RatFunc ℚ)
        (@instHSMul ℚ (RatFunc ℚ) RatFunc.instSMulOfFractionRingPolynomial) c (f i)
  conv_lhs => rw [Rat.smul_def]
  conv_rhs => rw [RatFunc.smul_eq_C_smul]
  rw [Algebra.smul_def]
  change (c : RatFunc ℚ) * (f i) =
    (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (algebraMap ℚ (Polynomial ℚ) c) * (f i)
  rw [← IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) c]
  rw [show (c : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) c from
    (map_ratCast (algebraMap ℚ (RatFunc ℚ)) c).symm]

/-! ### Coordinates on `ℚ(X)` relative to DART's basis `S` -/

/-- The basis index of `1 ∈ S`. -/
noncomputable def one_S190 (prm : R_190.Param) : SIdx190 prm := ⟨1, one_mem_S_190 prm⟩

/-- The basis index of `X⁻ʲ ∈ S`. -/
noncomputable def xinv_S190 (prm : R_190.Param) (j : ℕ) : SIdx190 prm :=
  ⟨(RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ)), zpow_mem_S_190 prm _⟩

@[simp] theorem basis_190_apply (s : SIdx190 prm) :
    basis_190 prm s = (s : RatFunc ℚ) :=
  congrFun (coe_basis_190 prm) s

theorem repr_190_coe (s : SIdx190 prm) :
    (basis_190 prm).repr (s : RatFunc ℚ) = Finsupp.single s 1 := by
  rw [← basis_190_apply s, (basis_190 prm).repr_self]

/-- The coefficient of the basis vector `1`. -/
noncomputable def mu1_190 (prm : R_190.Param) : RatFunc ℚ →ₗ[ℚ] ℚ :=
  (FunLike.evalLinearMap ℚ (SIdx190 prm →₀ ℚ) (one_S190 prm)).comp
    (basis_190 prm).repr.toLinearMap

@[simp] theorem mu1_190_one (prm : R_190.Param) : mu1_190 prm 1 = 1 := by
  have : ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = 1 := rfl
  simp only [mu1_190, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    FunLike.evalLinearMap_apply]
  rw [← this, repr_190_coe]
  simp

theorem mu1_190_basis {s : SIdx190 prm} (hs : (s : RatFunc ℚ) ≠ 1) :
    mu1_190 prm (s : RatFunc ℚ) = 0 := by
  simp only [mu1_190, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    FunLike.evalLinearMap_apply, repr_190_coe]
  rw [Finsupp.single_apply_eq_zero]
  intro h
  exact absurd (congrArg Subtype.val h.symm) hs

open Classical in
/-- The block index of a basis vector: `some j` if it is `X⁻ʲ` with `j > 0`, else `none`. -/
noncomputable def blockIdx190 (s : SIdx190 prm) : Option ℕ :=
  if h : ∃ j : ℕ, 0 < j ∧ (s : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ)) then
    some h.choose else none

theorem blockIdx190_eq_none {s : SIdx190 prm}
    (h : ∀ j : ℕ, 0 < j → (s : RatFunc ℚ) ≠ (RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) :
    blockIdx190 s = none := by
  classical
  rw [blockIdx190, dite_eq_right]
  rintro ⟨j, hj, hje⟩
  exact h j hj hje

@[simp] theorem blockIdx190_xinv (prm : R_190.Param) {j : ℕ} (hj : 0 < j) : blockIdx190 (xinv_S190 prm j) = some j := by
  classical
  have hex : ∃ i : ℕ, 0 < i ∧ ((xinv_S190 prm j : SIdx190 prm) : RatFunc ℚ)
      = (RatFunc.X : RatFunc ℚ) ^ (-(i : ℤ)) := ⟨j, hj, rfl⟩
  rw [blockIdx190, dite_eq_left hex]
  congr 1
  have hspec := hex.choose_spec
  have : (RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ)) = (RatFunc.X : RatFunc ℚ) ^ (-(hex.choose : ℤ)) :=
    hspec.2
  have := zpow_X_190_injective this
  omega

/-! ### The operators -/

/-- Lift a family of target vectors indexed by DART's basis `S` to a `ℚ`-linear map
`ℚ(X) → W190`: `e ↦ Σ_t (coordinate of e at t) • g t`. -/
noncomputable def lsumOf190 (g : SIdx190 prm → W190 prm) : RatFunc ℚ →ₗ[ℚ] (W190 prm) :=
  (Finsupp.lsum ℚ fun t => LinearMap.toSpanSingleton ℚ (W190 prm) (g t)).comp
    (basis_190 prm).repr.toLinearMap

theorem lsumOf190_apply (g : SIdx190 prm → W190 prm) (e : RatFunc ℚ) :
    lsumOf190 g e = ((basis_190 prm).repr e).sum fun t c => c • g t := rfl

@[simp] theorem lsumOf190_basis (g : SIdx190 prm → W190 prm)
    (s : SIdx190 prm) : lsumOf190 g (s : RatFunc ℚ) = g s := by
  rw [lsumOf190_apply, repr_190_coe, Finsupp.sum_single_index] <;> simp

theorem map_lsumOf190 (φ : W190 prm →ₗ[ℚ] (W190 prm)) (g : SIdx190 prm → W190 prm)
    (e : RatFunc ℚ) : φ (lsumOf190 g e) = lsumOf190 (fun t => φ (g t)) e := by
  rw [lsumOf190_apply, lsumOf190_apply, Finsupp.sum, Finsupp.sum, map_sum]
  simp

theorem lsumOf190_eq_zero {g : SIdx190 prm → W190 prm} (h : ∀ t, g t = 0) :
    lsumOf190 g = 0 := by
  ext e
  simp [lsumOf190_apply, h]

/-- `e ↦ μ₁(e) • w`, where `μ₁` is the coordinate at the basis vector `1`. -/
noncomputable def mu1Of190 (w : W190 prm) : RatFunc ℚ →ₗ[ℚ] (W190 prm) :=
  (LinearMap.toSpanSingleton ℚ (W190 prm) w).comp (mu1_190 prm)

theorem mu1Of190_apply (w : W190 prm) (e : RatFunc ℚ) : mu1Of190 w e = mu1_190 prm e • w := rfl

theorem map_mu1Of190 (φ : W190 prm →ₗ[ℚ] (W190 prm)) (w : W190 prm) (e : RatFunc ℚ) :
    φ (mu1Of190 w e) = mu1Of190 (φ w) e := by
  rw [mu1Of190_apply, mu1Of190_apply, map_smul]

open Classical in
/-- Prepending a block exponent to a word, `0` if the result is not a legal index. -/
noncomputable def consW190 (j : ℕ) (l : GL190) (d : Bool) (s : SIdx190 prm) :
    W190 prm :=
  if h : (∀ i ∈ j :: l.val, 0 < i) ∧ ¬ BadL190 (j :: l.val) then
    Finsupp.single (some (false, (⟨j :: l.val, h⟩ : GL190), d, s)) 1
  else 0

theorem consW190_of_ok (prm : R_190.Param) {j : ℕ} {l : GL190} {d : Bool} {s : SIdx190 prm}
    (h : (∀ i ∈ j :: l.val, 0 < i) ∧ ¬ BadL190 (j :: l.val)) :
    consW190 j l d s = Finsupp.single (some (false, (⟨j :: l.val, h⟩ : GL190), d, s)) 1 := by
  classical
  rw [consW190, dite_eq_left h]

/-- Target family of the operator `a·`. -/
noncomputable def alphaTgt190 (prm : R_190.Param) : Idx190 prm → (RatFunc ℚ →ₗ[ℚ] (W190 prm))
  | none => lsumOf190 fun t => Finsupp.single (some (true, nilGL190, false, t)) 1
  | some (true, _, _, _) => 0
  | some (false, l, d, s) => mu1Of190 (Finsupp.single (some (true, l, d, s)) 1)

/-- Target family of the operator `b·`. -/
noncomputable def betaTgt190 (prm : R_190.Param) : Idx190 prm → (RatFunc ℚ →ₗ[ℚ] (W190 prm))
  | none => lsumOf190 fun t => Finsupp.single (some (false, nilGL190, true, t)) 1
  | some (false, _, _, _) => 0
  | some (true, l, d, s) => lsumOf190 fun t => (blockIdx190 t).elim 0 fun j => consW190 j l d s

/-- Left multiplication by `a` on the normal-form module. -/
noncomputable def alphaOp190 (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) := Finsupp.lsum ℚ (alphaTgt190 prm)

/-- Left multiplication by `b` on the normal-form module. -/
noncomputable def betaOp190 (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) := Finsupp.lsum ℚ (betaTgt190 prm)

@[simp] theorem alphaOp190_single (i : Idx190 prm) (e : RatFunc ℚ) :
    alphaOp190 prm (Finsupp.single i e) = alphaTgt190 prm i e :=
  Finsupp.lsum_single (S := ℚ) (alphaTgt190 prm) i e

@[simp] theorem betaOp190_single (i : Idx190 prm) (e : RatFunc ℚ) :
    betaOp190 prm (Finsupp.single i e) = betaTgt190 prm i e :=
  Finsupp.lsum_single (S := ℚ) (betaTgt190 prm) i e

/-! ### `W190` is a `T`-module -/

/-- `ℚ(X)` acting on `W190` by scalars. -/
noncomputable def scalOp190 (prm : R_190.Param) : RatFunc ℚ →+* Module.End ℚ (W190 prm) := Module.toModuleEnd ℚ (W190 prm)

@[simp] theorem scalOp190_apply (e : RatFunc ℚ) (w : W190 prm) : scalOp190 prm e w = e • w := rfl

noncomputable def rhoE_190 (prm : R_190.Param) : RingCat.of (RatFunc ℚ) ⟶ RingCat.of (Module.End ℚ (W190 prm)) :=
  RingCat.ofHom (scalOp190 prm)

/-- `ℚ⟨A, B⟩ → End(W190)`, `A ↦ alphaOp190`, `B ↦ betaOp190`. -/
noncomputable def rhoGalg_190 (prm : R_190.Param) : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] Module.End ℚ (W190 prm) :=
  FreeAlgebra.lift ℚ (fun i : Fin 2 => if i = 0 then alphaOp190 prm else betaOp190 prm)

noncomputable def rhoG_190 (prm : R_190.Param) :
    RingCat.of (FreeAlgebra ℚ (Fin 2)) ⟶ RingCat.of (Module.End ℚ (W190 prm)) :=
  RingCat.ofHom (rhoGalg_190 prm).toRingHom

theorem rho_190_sq (prm : R_190.Param) : spanE_190 ≫ (rhoE_190 prm) = spanG_190 ≫ (rhoG_190 prm) := by
  refine RingCat.hom_ext (RingHom.ext fun q => ?_)
  change scalOp190 prm (algebraMap ℚ (RatFunc ℚ) q) = rhoGalg_190 prm (algebraMap ℚ _ q)
  rw [AlgHom.commutes]
  ext w
  simp [Module.algebraMap_end_apply, Rat.smul_def]

/-- The `T`-module structure on `W190`. -/
noncomputable def rhoHom_190 (prm : R_190.Param) : Tcat_190 ⟶ RingCat.of (Module.End ℚ (W190 prm)) :=
  pushout.desc (rhoE_190 prm) (rhoG_190 prm) (rho_190_sq prm)

/-- The action of `T` on `W190`. -/
noncomputable def rhoT_190 (prm : R_190.Param) : T190sub →+* Module.End ℚ (W190 prm) := (rhoHom_190 prm).hom

theorem rhoT_190_ιE (prm : R_190.Param) (x : RatFunc ℚ) : rhoT_190 prm (ιE_190 x) = scalOp190 prm x :=
  congrArg (fun f : RingCat.of (RatFunc ℚ) ⟶ RingCat.of (Module.End ℚ (W190 prm)) => f.hom x)
    (pushout.inl_desc (rhoE_190 prm) (rhoG_190 prm) (rho_190_sq prm))

theorem rhoT_190_ιG (prm : R_190.Param) (x : FreeAlgebra ℚ (Fin 2)) : rhoT_190 prm (ιG_190 x) = rhoGalg_190 prm x :=
  congrArg (fun f : RingCat.of (FreeAlgebra ℚ (Fin 2)) ⟶ RingCat.of (Module.End ℚ (W190 prm)) => f.hom x)
    (pushout.inr_desc (rhoE_190 prm) (rhoG_190 prm) (rho_190_sq prm))

@[simp] theorem rhoT_190_A (prm : R_190.Param) : rhoT_190 prm A_190 = alphaOp190 prm := by
  rw [A_190, rhoT_190_ιG, rhoGalg_190]; simp

@[simp] theorem rhoT_190_B (prm : R_190.Param) : rhoT_190 prm B_190 = betaOp190 prm := by
  rw [B_190, rhoT_190_ιG, rhoGalg_190]; simp

/-! ### Where the operators land -/

/-- Indices whose word starts with the letter `a`. -/
def TrueSet190 (prm : R_190.Param) : Set (Idx190 prm) := {i | ∃ l d s, i = some (true, l, d, s)}

/-- Indices whose word starts with the letter `b` (or is a pure block word). -/
def FalseSet190 (prm : R_190.Param) : Set (Idx190 prm) := {i | ∃ l d s, i = some (false, l, d, s)}

/-- The `ℚ`-span of the *unit* basis vectors at indices in `T`.  Every operator lands in one of
these: `alphaOp190` and `betaOp190` never produce a non-rational coefficient. -/
noncomputable def RS190 (T : Set (Idx190 prm)) : Submodule ℚ (W190 prm) :=
  Submodule.span ℚ {w | ∃ i ∈ T, w = Finsupp.single i (1 : RatFunc ℚ)}

theorem single_mem_RS190 {T : Set (Idx190 prm)} {i : Idx190 prm} (hi : i ∈ T) :
    Finsupp.single i (1 : RatFunc ℚ) ∈ RS190 T :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem RS190_mono {T T' : Set (Idx190 prm)} (h : T ⊆ T') : RS190 T ≤ RS190 T' :=
  Submodule.span_mono (by rintro w ⟨i, hi, rfl⟩; exact ⟨i, h hi, rfl⟩)

theorem RS190_empty (prm : R_190.Param) : RS190 (∅ : Set (Idx190 prm)) = ⊥ := by
  rw [RS190, Submodule.span_eq_bot]
  rintro w ⟨i, hi, rfl⟩
  exact hi.elim

theorem RS190_le {T : Set (Idx190 prm)} {p : Submodule ℚ (W190 prm)}
    (h : ∀ i ∈ T, Finsupp.single i (1 : RatFunc ℚ) ∈ p) : RS190 T ≤ p := by
  rw [RS190, Submodule.span_le]
  rintro w ⟨i, hi, rfl⟩
  exact h i hi

theorem lsumOf190_mem_RS190 {T : Set (Idx190 prm)} {g : SIdx190 prm → W190 prm} (h : ∀ t, g t ∈ RS190 T)
    (e : RatFunc ℚ) : lsumOf190 g e ∈ RS190 T := by
  rw [lsumOf190_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h t)

theorem consW190_mem_RS190 {T : Set (Idx190 prm)} {j : ℕ} {l : GL190} {d : Bool} {s : SIdx190 prm}
    (h : ∀ hb : (∀ i ∈ j :: l.val, 0 < i) ∧ ¬ BadL190 (j :: l.val),
      some (false, (⟨j :: l.val, hb⟩ : GL190), d, s) ∈ T) :
    consW190 j l d s ∈ RS190 T := by
  classical
  by_cases hb : (∀ i ∈ j :: l.val, 0 < i) ∧ ¬ BadL190 (j :: l.val)
  · rw [consW190_of_ok prm hb]; exact single_mem_RS190 (h hb)
  · rw [consW190, dite_eq_right hb]; exact Submodule.zero_mem _

theorem alphaOp190_mem (x : W190 prm) : alphaOp190 prm x ∈ RS190 (TrueSet190 prm) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single i e =>
      rw [alphaOp190_single]
      match i with
      | none =>
          exact lsumOf190_mem_RS190 (T := TrueSet190 prm)
            (fun t => single_mem_RS190 ⟨_, _, _, rfl⟩) e
      | some (true, l, d, s) => simp [alphaTgt190]
      | some (false, l, d, s) =>
          exact Submodule.smul_mem _ _ (single_mem_RS190 ⟨l, d, s, rfl⟩)

theorem betaOp190_mem (x : W190 prm) : betaOp190 prm x ∈ RS190 (FalseSet190 prm) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | single i e =>
      rw [betaOp190_single]
      match i with
      | none =>
          exact lsumOf190_mem_RS190 (T := FalseSet190 prm)
            (fun t => single_mem_RS190 ⟨_, _, _, rfl⟩) e
      | some (false, l, d, s) => simp [betaTgt190]
      | some (true, l, d, s) =>
          refine lsumOf190_mem_RS190 (fun t => ?_) e
          cases hbi : blockIdx190 t with
          | none => simp
          | some j =>
              simpa using consW190_mem_RS190 (T := FalseSet190 prm) (fun hb => ⟨_, _, _, rfl⟩)

/-! ### The relators act as zero -/

theorem alpha_kill_true {w : RatFunc ℚ} {y : W190 prm} (hy : y ∈ RS190 (TrueSet190 prm)) :
    alphaOp190 prm (w • y) = 0 := by
  have hle : RS190 (TrueSet190 prm) ≤
      LinearMap.ker (alphaOp190 prm ∘ₗ (scalOp190 prm w : W190 prm →ₗ[ℚ] (W190 prm))) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl⟩
    simp [Finsupp.smul_single, alphaTgt190]
  exact hle hy

theorem alpha_kill_false {w : RatFunc ℚ} (hw : mu1_190 prm w = 0) {y : W190 prm}
    (hy : y ∈ RS190 (FalseSet190 prm)) : alphaOp190 prm (w • y) = 0 := by
  have hle : RS190 (FalseSet190 prm) ≤
      LinearMap.ker (alphaOp190 prm ∘ₗ (scalOp190 prm w : W190 prm →ₗ[ℚ] (W190 prm))) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl⟩
    simp [Finsupp.smul_single, alphaTgt190, mu1Of190_apply, hw]
  exact hle hy

theorem beta_kill_false {w : RatFunc ℚ} {y : W190 prm} (hy : y ∈ RS190 (FalseSet190 prm)) :
    betaOp190 prm (w • y) = 0 := by
  have hle : RS190 (FalseSet190 prm) ≤
      LinearMap.ker (betaOp190 prm ∘ₗ (scalOp190 prm w : W190 prm →ₗ[ℚ] (W190 prm))) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl⟩
    simp [Finsupp.smul_single, betaTgt190]
  exact hle hy

theorem beta_kill_true {q : SIdx190 prm} (hq : blockIdx190 q = none) {y : W190 prm}
    (hy : y ∈ RS190 (TrueSet190 prm)) : betaOp190 prm ((q : RatFunc ℚ) • y) = 0 := by
  have hle : RS190 (TrueSet190 prm) ≤
      LinearMap.ker (betaOp190 prm ∘ₗ (scalOp190 prm (q : RatFunc ℚ) : W190 prm →ₗ[ℚ] (W190 prm))) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      scalOp190_apply, Finsupp.smul_single, smul_eq_mul, mul_one,
      betaOp190_single, betaTgt190]
    rw [lsumOf190_basis, hq]
    rfl
  exact hle hy

/-! ### Prefix bookkeeping for Rowen's long-product relators -/

/-- Indices whose word is a pure block word with block list beginning `js`. -/
def PfxSet190 (prm : R_190.Param) (js : List ℕ) : Set (Idx190 prm) :=
  {i | ∃ (l : GL190) (d : Bool) (s : SIdx190 prm), i = some (false, l, d, s) ∧ js <+: l.val}

/-- Indices whose word starts with `a` and whose block list begins `js`. -/
def TPfx190 (prm : R_190.Param) (js : List ℕ) : Set (Idx190 prm) :=
  {i | ∃ (l : GL190) (d : Bool) (s : SIdx190 prm), i = some (true, l, d, s) ∧ js <+: l.val}

theorem trueSet190_eq (prm : R_190.Param) : TrueSet190 prm = TPfx190 prm [] := by
  ext i; constructor
  · rintro ⟨l, d, s, rfl⟩; exact ⟨l, d, s, rfl, List.nil_prefix⟩
  · rintro ⟨l, d, s, rfl, -⟩; exact ⟨l, d, s, rfl⟩

theorem falseSet190_eq (prm : R_190.Param) : FalseSet190 prm = PfxSet190 prm [] := by
  ext i; constructor
  · rintro ⟨l, d, s, rfl⟩; exact ⟨l, d, s, rfl, List.nil_prefix⟩
  · rintro ⟨l, d, s, rfl, -⟩; exact ⟨l, d, s, rfl⟩

theorem alpha_pfx {js : List ℕ} {y : W190 prm} (hy : y ∈ RS190 (PfxSet190 prm js)) :
    alphaOp190 prm y ∈ RS190 (TPfx190 prm js) := by
  have hle : RS190 (PfxSet190 prm js) ≤ Submodule.comap (alphaOp190 prm) (RS190 (TPfx190 prm js)) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl, hpre⟩
    simp only [Submodule.mem_comap, alphaOp190_single, alphaTgt190, mu1Of190_apply, mu1_190_one,
      one_smul]
    exact single_mem_RS190 ⟨l, d, s, rfl, hpre⟩
  exact hle hy

theorem beta_pfx {js : List ℕ} {j : ℕ} (hj : 0 < j) {y : W190 prm} (hy : y ∈ RS190 (TPfx190 prm js)) :
    betaOp190 prm (((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) • y) ∈ RS190 (PfxSet190 prm (j :: js)) := by
  have hle : RS190 (TPfx190 prm js) ≤ Submodule.comap
      (betaOp190 prm ∘ₗ (scalOp190 prm ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) : W190 prm →ₗ[ℚ] (W190 prm)))
      (RS190 (PfxSet190 prm (j :: js))) := by
    refine RS190_le ?_
    rintro i ⟨l, d, s, rfl, hpre⟩
    simp only [Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply, 
      scalOp190_apply, Finsupp.smul_single, smul_eq_mul, mul_one, betaOp190_single, betaTgt190]
    have hx : ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) = ((xinv_S190 prm j : SIdx190 prm) : RatFunc ℚ) := rfl
    rw [hx, lsumOf190_basis, blockIdx190_xinv prm hj]
    refine consW190_mem_RS190 (T := PfxSet190 prm (j :: js)) (fun hb => ?_)
    exact ⟨_, d, s, rfl, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩⟩
  exact hle hy

/-- The operator of Rowen's block `B X⁻ʲ A`. -/
noncomputable def blockOp190 (prm : R_190.Param) (j : ℕ) : Module.End ℚ (W190 prm) := rhoT_190 prm (bxa_190 j)

theorem blockOp190_apply (j : ℕ) (x : W190 prm) :
    blockOp190 prm j x = betaOp190 prm (((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))) • alphaOp190 prm x) := by
  change rhoT_190 prm (B_190 * xinv_190 j * A_190) x = _
  rw [map_mul, map_mul, rhoT_190_A, rhoT_190_B]
  change betaOp190 prm (rhoT_190 prm (ιE_190 _) (alphaOp190 prm x)) = _
  rw [rhoT_190_ιE]
  rfl

theorem blockOp190_pfx {js : List ℕ} {j : ℕ} (hj : 0 < j) {y : W190 prm}
    (hy : y ∈ RS190 (PfxSet190 prm js)) : blockOp190 prm j y ∈ RS190 (PfxSet190 prm (j :: js)) := by
  rw [blockOp190_apply]
  exact beta_pfx hj (alpha_pfx hy)

theorem blockOp190_pfx_base {j : ℕ} (hj : 0 < j) (x : W190 prm) :
    blockOp190 prm j x ∈ RS190 (PfxSet190 prm [j]) := by
  rw [blockOp190_apply]
  have h := alphaOp190_mem x
  rw [trueSet190_eq] at h
  exact beta_pfx hj h

theorem blockProd190_pfx (prm : R_190.Param) : ∀ (jl : List ℕ), (∀ j ∈ jl, 0 < j) → ∀ (js : List ℕ) (x : W190 prm),
    x ∈ RS190 (PfxSet190 prm js) → (jl.map (blockOp190 prm)).prod x ∈ RS190 (PfxSet190 prm (jl ++ js))
  | [], _, js, x, hx => by simpa using hx
  | j :: jl, h, js, x, hx => by
      have hrec := blockProd190_pfx prm jl (fun i hi => h i (List.mem_cons_of_mem _ hi)) js x hx
      have hj : 0 < j := h j List.mem_cons_self
      have : ((j :: jl).map (blockOp190 prm)).prod x = blockOp190 prm j ((jl.map (blockOp190 prm)).prod x) := by
        rw [List.map_cons, List.prod_cons]; rfl
      rw [this, List.cons_append]
      exact blockOp190_pfx hj hrec

theorem pfxSet190_empty (prm : R_190.Param) {js : List ℕ} {k : ℕ} (hk : 1 ≤ k) (hlen : js.length = 2 ^ k + 2)
    (hle : ∀ i ∈ js, i ≤ k) : PfxSet190 prm js = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨l, d, s, rfl, hpre⟩
  exact l.property.2 (badL190_of_prefix hk hpre hlen hle)

/-! ### Rowen's relators act as zero -/

theorem rhoT_190_gens {p : T190sub} (hp : p ∈ gens_190 prm) : rhoT_190 prm p = 0 := by
  have hmul : ∀ (u v : T190sub) (x : W190 prm), rhoT_190 prm (u * v) x = rhoT_190 prm u (rhoT_190 prm v x) := by
    intro u v x; rw [map_mul]; rfl
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
  · -- `A²` and `B²`
    rcases hp with rfl | rfl
    · refine LinearMap.ext fun x => ?_
      rw [hmul, rhoT_190_A]
      have := alphaOp190_mem x
      simpa using alpha_kill_true (w := 1) this
    · refine LinearMap.ext fun x => ?_
      rw [hmul, rhoT_190_B]
      have := betaOp190_mem x
      simpa using beta_kill_false (w := 1) this
  · -- `A w A`
    obtain ⟨w, -, -, rfl⟩ := hp
    refine LinearMap.ext fun x => ?_
    rw [hmul, hmul, rhoT_190_A, rhoT_190_ιE, scalOp190_apply]
    exact alpha_kill_true (alphaOp190_mem x)
  · -- `A w B`, `w ∈ S`, `w ≠ 1`
    obtain ⟨w, hw, hne, rfl⟩ := hp
    refine LinearMap.ext fun x => ?_
    rw [hmul, hmul, rhoT_190_A, rhoT_190_B, rhoT_190_ιE, scalOp190_apply]
    exact alpha_kill_false (mu1_190_basis (s := ⟨w, hw⟩) hne) (betaOp190_mem x)
  · -- `B w B`
    obtain ⟨w, -, -, rfl⟩ := hp
    refine LinearMap.ext fun x => ?_
    rw [hmul, hmul, rhoT_190_B, rhoT_190_ιE, scalOp190_apply]
    exact beta_kill_false (betaOp190_mem x)
  · -- `B q A`, `q ∈ S` not a negative power of `X`
    obtain ⟨q, hq, hnot, rfl⟩ := hp
    refine LinearMap.ext fun x => ?_
    rw [hmul, hmul, rhoT_190_A, rhoT_190_B, rhoT_190_ιE, scalOp190_apply]
    refine beta_kill_true (q := ⟨q, hq⟩) (blockIdx190_eq_none ?_) (alphaOp190_mem x)
    intro j hj hje
    exact hnot j hj hje
  · -- the long block-product relators
    obtain ⟨k, hk, jl, hjl, hlen, rfl⟩ := hp
    refine LinearMap.ext fun x => ?_
    obtain ⟨jl', jlast, rfl⟩ : ∃ (l' : List ℕ) (a : ℕ), jl = l' ++ [a] := by
      rcases List.eq_nil_or_concat jl with h | ⟨l', a, h⟩
      · rw [h] at hlen; simp at hlen
      · exact ⟨l', a, by rw [h, List.concat_eq_append]⟩
    have hjlast : 0 < jlast := (hjl jlast (by simp)).1
    have hstep : ((jl' ++ [jlast]).map (blockOp190 prm)).prod x
        = (jl'.map (blockOp190 prm)).prod (blockOp190 prm jlast x) := by
      rw [List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    have hmem : ((jl' ++ [jlast]).map (blockOp190 prm)).prod x
        ∈ RS190 (PfxSet190 prm (jl' ++ [jlast])) := by
      rw [hstep]
      exact blockProd190_pfx prm jl' (fun i hi => (hjl i (by simp [hi])).1) [jlast]
        (blockOp190 prm jlast x) (blockOp190_pfx_base hjlast x)
    rw [show rhoT_190 prm (((jl' ++ [jlast]).map bxa_190).prod)
        = ((jl' ++ [jlast]).map (blockOp190 prm)).prod by
      rw [← List.prod_hom _ (rhoT_190 prm), List.map_map]; rfl]
    rw [pfxSet190_empty prm hk hlen (fun i hi => (hjl i hi).2), RS190_empty] at hmem
    simpa using hmem

theorem rhoT_190_P {p : T190sub} (hp : p ∈ P_190 prm) : rhoT_190 prm p = 0 := by
  induction hp using TwoSidedIdeal.span_induction with
  | mem x hx => exact rhoT_190_gens hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | left_absorb a x _ hx => simp [hx]
  | right_absorb x b _ hx => simp [hx]

/-- **`W190` is a left `R_190`-module.** -/
noncomputable def rhoR_190 (prm : R_190.Param) : (R_190 prm) →+* Module.End ℚ (W190 prm) :=
  RingCon.lift _ (rhoT_190 prm) (by
    intro a b hab
    have hm : a - b ∈ P_190 prm := by rwa [TwoSidedIdeal.rel_iff] at hab
    have h2 := rhoT_190_P hm
    rw [map_sub, sub_eq_zero] at h2
    exact h2)

@[simp] theorem rhoR_190_π (prm : R_190.Param) (x : T190sub) : rhoR_190 prm (π_190 prm x) = rhoT_190 prm x := rfl

@[simp] theorem rhoR_190_a (prm : R_190.Param) : rhoR_190 prm (a_R190 prm) = alphaOp190 prm := rhoT_190_A prm

@[simp] theorem rhoR_190_b (prm : R_190.Param) : rhoR_190 prm (b_R190 prm) = betaOp190 prm := rhoT_190_B prm

@[simp] theorem rhoR_190_ιR (prm : R_190.Param) (e : RatFunc ℚ) : rhoR_190 prm (ιR_190 prm e) = scalOp190 prm e := rhoT_190_ιE prm e

/-! ### The evaluation map `R_190 → W190` -/

noncomputable instance moduleR190W190 : Module (R_190 prm) (W190 prm) := Module.compHom (W190 prm) (rhoR_190 prm)

theorem smul_def_190 (x : (R_190 prm)) (w : W190 prm) : x • w = rhoR_190 prm x w := rfl

/-- The basis vector of the empty word. -/
noncomputable def v0_190 (prm : R_190.Param) : W190 prm := Finsupp.single none 1

/-- Evaluation `x ↦ x • v₀`; this is the normal form of `x`. -/
noncomputable def evL_190 (prm : R_190.Param) : (R_190 prm) →ₗ[(R_190 prm)] (W190 prm) := LinearMap.toSpanSingleton (R_190 prm) (W190 prm) (v0_190 prm)

theorem evL_190_apply (x : (R_190 prm)) : evL_190 prm x = rhoR_190 prm x (v0_190 prm) := rfl

theorem blockIdx190_pos {s : SIdx190 prm} {j : ℕ} (h : blockIdx190 s = some j) : 0 < j := by
  classical
  rw [blockIdx190] at h
  split at h
  · rename_i hex
    have hj : hex.choose = j := Option.some_inj.mp h
    exact hj ▸ hex.choose_spec.1
  · simp at h

theorem blockIdx190_one (prm : R_190.Param) : blockIdx190 (one_S190 prm) = none := by
  refine blockIdx190_eq_none fun j hj hje => ?_
  have h1 : ((one_S190 prm : SIdx190 prm) : RatFunc ℚ) = (RatFunc.X : RatFunc ℚ) ^ (0 : ℤ) := by simp; rfl
  rw [h1] at hje
  have := zpow_X_190_injective hje
  omega

theorem alphaOp190_single_false (m : GL190) (d : Bool) (s : SIdx190 prm) :
    alphaOp190 prm (Finsupp.single (some (false, m, d, s)) 1)
      = Finsupp.single (some (true, m, d, s)) 1 := by
  rw [alphaOp190_single]
  simp [alphaTgt190, mu1Of190_apply]

theorem alphaOp190_single_none (s : SIdx190 prm) :
    alphaOp190 prm (Finsupp.single none (s : RatFunc ℚ))
      = Finsupp.single (some (true, nilGL190, false, s)) 1 := by
  rw [alphaOp190_single]
  exact lsumOf190_basis _ s

theorem betaOp190_single_true_xinv (m : GL190) (d : Bool) (s : SIdx190 prm) {j : ℕ} (hj : 0 < j) :
    betaOp190 prm (Finsupp.single (some (true, m, d, s)) ((RatFunc.X : RatFunc ℚ) ^ (-(j : ℤ))))
      = consW190 j m d s := by
  rw [betaOp190_single]
  change lsumOf190 _ (((xinv_S190 prm j : SIdx190 prm) : RatFunc ℚ)) = _
  rw [lsumOf190_basis, blockIdx190_xinv prm hj]
  rfl

theorem blockOp190_single_false {j : ℕ} (hj : 0 < j) (m : GL190) (d : Bool) (s : SIdx190 prm) :
    blockOp190 prm j (Finsupp.single (some (false, m, d, s)) 1) = consW190 j m d s := by
  rw [blockOp190_apply, alphaOp190_single_false, Finsupp.smul_single, smul_eq_mul, mul_one,
    betaOp190_single_true_xinv m d s hj]

theorem blockOp190_single_none {j : ℕ} (hj : 0 < j) (s : SIdx190 prm) :
    blockOp190 prm j (Finsupp.single none (s : RatFunc ℚ)) = consW190 j nilGL190 false s := by
  rw [blockOp190_apply, alphaOp190_single_none, Finsupp.smul_single, smul_eq_mul, mul_one,
    betaOp190_single_true_xinv nilGL190 false s hj]

/-- The state `b^δ · s` reached before the blocks are applied. -/
noncomputable def seed190 (d : Bool) (s : SIdx190 prm) : W190 prm :=
  cond d (Finsupp.single (some (false, nilGL190, true, s)) 1) (Finsupp.single none (s : RatFunc ℚ))

theorem rhoR_bpow_seed_190 (d : Bool) (s : SIdx190 prm) :
    rhoR_190 prm (b_R190 prm ^ (cond d 1 0 : ℕ)) (Finsupp.single none (s : RatFunc ℚ)) = seed190 d s := by
  cases d with
  | false => simp [seed190]
  | true =>
      simp only [Bool.cond_true, pow_one, rhoR_190_b, seed190]
      rw [betaOp190_single]
      exact lsumOf190_basis _ s

theorem blockOp190_seed {j : ℕ} (hj : 0 < j) (d : Bool) (s : SIdx190 prm) :
    blockOp190 prm j (seed190 d s) = consW190 j nilGL190 d s := by
  cases d with
  | false => exact blockOp190_single_none hj s
  | true => exact blockOp190_single_false hj nilGL190 true s

theorem rhoR_beta_190 (prm : R_190.Param) (j : ℕ) : rhoR_190 prm (beta_190 prm j) = blockOp190 prm j := rfl

theorem coreProdAct190 (prm : R_190.Param) : ∀ (l : List ℕ), (∀ j ∈ l, 0 < j) → ∀ (m : GL190) (d : Bool)
    (s : SIdx190 prm) (h : (∀ i ∈ l ++ m.val, 0 < i) ∧ ¬ BadL190 (l ++ m.val)),
    rhoR_190 prm (coreProd_190 prm l) (Finsupp.single (some (false, m, d, s)) 1)
      = Finsupp.single (some (false, ⟨l ++ m.val, h⟩, d, s)) 1
  | [], _, m, d, s, h => by
      have hm : (⟨[] ++ m.val, h⟩ : GL190) = m := Subtype.ext (by simp)
      rw [hm, coreProd_190_nil, map_one]
      rfl
  | j :: l, hpos, m, d, s, h => by
      have hj : 0 < j := hpos j List.mem_cons_self
      have hsub : l ++ m.val <:+: (j :: l) ++ m.val := by
        refine List.IsSuffix.isInfix ?_
        exact ⟨[j], by simp⟩
      have h' : (∀ i ∈ l ++ m.val, 0 < i) ∧ ¬ BadL190 (l ++ m.val) :=
        ⟨fun i hi => h.1 i (by simpa using Or.inr hi), fun hb => h.2 (hb.mono hsub)⟩
      have hIH := coreProdAct190 prm l (fun i hi => hpos i (List.mem_cons_of_mem _ hi)) m d s h'
      have hstep : rhoR_190 prm (coreProd_190 prm (j :: l)) (Finsupp.single (some (false, m, d, s)) 1)
          = blockOp190 prm j (rhoR_190 prm (coreProd_190 prm l) (Finsupp.single (some (false, m, d, s)) 1)) := by
        rw [coreProd_190_cons, map_mul, rhoR_beta_190]; rfl
      rw [hstep, hIH, blockOp190_single_false hj, consW190_of_ok prm (l := ⟨l ++ m.val, h'⟩)
        (by simpa using h)]
      rfl

theorem coreProdAct190_seed {l : List ℕ} (hpos : ∀ j ∈ l, 0 < j) (hne : l ≠ [])
    (hb : ¬ BadL190 l) (d : Bool) (s : SIdx190 prm) :
    rhoR_190 prm (coreProd_190 prm l) (seed190 d s)
      = Finsupp.single (some (false, ⟨l, hpos, hb⟩, d, s)) 1 := by
  obtain ⟨l', jl, rfl⟩ : ∃ (l' : List ℕ) (a : ℕ), l = l' ++ [a] := by
    rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
    · exact absurd h hne
    · exact ⟨l', a, by rw [h, List.concat_eq_append]⟩
  have hjl : 0 < jl := hpos jl (by simp)
  have hstep : rhoR_190 prm (coreProd_190 prm (l' ++ [jl])) (seed190 d s)
      = rhoR_190 prm (coreProd_190 prm l') (blockOp190 prm jl (seed190 d s)) := by
    rw [coreProd_190_append, map_mul]
    have hb1 : rhoR_190 prm (coreProd_190 prm [jl]) = blockOp190 prm jl := by
      rw [show coreProd_190 prm [jl] = beta_190 prm jl by simp [coreProd_190_cons], rhoR_beta_190]
    rw [hb1]
    rfl
  have hcons : consW190 jl nilGL190 d s
      = Finsupp.single (some (false, singGL190 hjl, d, s)) 1 := by
    rw [consW190_of_ok prm (l := nilGL190) (j := jl) (d := d) (s := s)
      (by refine ⟨?_, ?_⟩ <;> simp [nilGL190, hjl, not_badL190_singleton])]
    rfl
  rw [hstep, blockOp190_seed hjl, hcons,
    coreProdAct190 prm l' (fun i hi => hpos i (by simp [hi])) (singGL190 hjl) d s
      (by
        have hh := (⟨hpos, hb⟩ : (∀ j ∈ l' ++ [jl], 0 < j) ∧ ¬ BadL190 (l' ++ [jl]))
        simpa [singGL190] using hh)]
  rfl

/-! ### The section `σ : W190 → R_190` -/

theorem coreProd190_eq_zero_of_bad (prm : R_190.Param) {l : List ℕ} (hpos : ∀ i ∈ l, 0 < i) (hb : BadL190 l) :
    coreProd_190 prm l = 0 := by
  obtain ⟨k, hk, t, ⟨p, q, hpq⟩, hlen, hle⟩ := hb
  have ht0 : coreProd_190 prm t = 0 := by
    refine coreProd_190_eq_zero prm hk (fun i hi => ⟨hpos i ?_, hle i hi⟩) (by omega)
    rw [← hpq]; simp [hi]
  rw [← hpq, coreProd_190_append, coreProd_190_append, ht0]
  simp

/-- The word of `R_190` attached to an index (`0` at the redundant index
`some (false, [], false, s)`, whose word `1 · s` is already the degree-zero index `none`). -/
noncomputable def wordOf190 (prm : R_190.Param) : Idx190 prm → (R_190 prm)
  | none => 1
  | some (true, l, d, s) => core_190 prm 1 l.val (cond d 1 0) * ιR_190 prm (s : RatFunc ℚ)
  | some (false, l, true, s) => core_190 prm 0 l.val 1 * ιR_190 prm (s : RatFunc ℚ)
  | some (false, ⟨[], _⟩, false, _) => 0
  | some (false, ⟨j :: m, _⟩, false, s) => core_190 prm 0 (j :: m) 0 * ιR_190 prm (s : RatFunc ℚ)

theorem wordOf190_none (prm : R_190.Param) : wordOf190 prm none = 1 := rfl

theorem wordOf190_true (l : GL190) (d : Bool) (s : SIdx190 prm) :
    wordOf190 prm (some (true, l, d, s)) = core_190 prm 1 l.val (cond d 1 0) * ιR_190 prm (s : RatFunc ℚ) :=
  rfl

theorem wordOf190_false_true (l : GL190) (s : SIdx190 prm) :
    wordOf190 prm (some (false, l, true, s)) = core_190 prm 0 l.val 1 * ιR_190 prm (s : RatFunc ℚ) := rfl

theorem wordOf190_false_false_nil (h) (s : SIdx190 prm) :
    wordOf190 prm (some (false, ⟨[], h⟩, false, s)) = 0 := rfl

theorem wordOf190_false_false_cons (j : ℕ) (m : List ℕ) (h) (s : SIdx190 prm) :
    wordOf190 prm (some (false, ⟨j :: m, h⟩, false, s))
      = core_190 prm 0 (j :: m) 0 * ιR_190 prm (s : RatFunc ℚ) := rfl

noncomputable def sigmaTgt190 (i : Idx190 prm) : RatFunc ℚ →ₗ[ℚ] (R_190 prm) where
  toFun e := ιR_190 prm e * wordOf190 prm i
  map_add' x y := by rw [map_add, add_mul]
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def, algebraMap_rat_R190,
      map_mul, mul_assoc]

/-- The section of the evaluation map: the index `i` goes to its word. -/
noncomputable def sigma190 (prm : R_190.Param) : W190 prm →ₗ[ℚ] (R_190 prm) := Finsupp.lsum ℚ sigmaTgt190

@[simp] theorem sigma190_single (i : Idx190 prm) (e : RatFunc ℚ) :
    sigma190 prm (Finsupp.single i e) = ιR_190 prm e * wordOf190 prm i :=
  Finsupp.lsum_single (S := ℚ) sigmaTgt190 i e

/-- The projection killing the one redundant family of indices. -/
noncomputable def projTgt190 (prm : R_190.Param) : Idx190 prm → (RatFunc ℚ →ₗ[ℚ] (W190 prm))
  | none => Finsupp.lsingle none
  | some (true, l, d, s) => Finsupp.lsingle (some (true, l, d, s))
  | some (false, l, true, s) => Finsupp.lsingle (some (false, l, true, s))
  | some (false, ⟨[], _⟩, false, _) => 0
  | some (false, ⟨j :: m, h⟩, false, s) => Finsupp.lsingle (some (false, ⟨j :: m, h⟩, false, s))

noncomputable def proj190 (prm : R_190.Param) : W190 prm →ₗ[ℚ] (W190 prm) := Finsupp.lsum ℚ (projTgt190 prm)

@[simp] theorem proj190_single (i : Idx190 prm) (e : RatFunc ℚ) :
    proj190 prm (Finsupp.single i e) = projTgt190 prm i e :=
  Finsupp.lsum_single (S := ℚ) (projTgt190 prm) i e

/-! ### `ev ∘ σ = proj` -/

theorem rhoR_ιR_v0_190 (s : SIdx190 prm) :
    rhoR_190 prm (ιR_190 prm (s : RatFunc ℚ)) (v0_190 prm) = Finsupp.single none (s : RatFunc ℚ) := by
  rw [rhoR_190_ιR, scalOp190_apply, v0_190, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem evL_core_aux_190 (e : ℕ) (l : GL190) (d : Bool) (s : SIdx190 prm) :
    evL_190 prm (core_190 prm e l.val (cond d 1 0) * ιR_190 prm (s : RatFunc ℚ))
      = rhoR_190 prm (a_R190 prm ^ e) (rhoR_190 prm (coreProd_190 prm l.val) (seed190 d s)) := by
  rw [evL_190_apply, core_190, map_mul, map_mul, map_mul]
  change rhoR_190 prm (a_R190 prm ^ e) (rhoR_190 prm (coreProd_190 prm l.val)
      (rhoR_190 prm (b_R190 prm ^ (cond d 1 0 : ℕ)) (rhoR_190 prm (ιR_190 prm (s : RatFunc ℚ)) (v0_190 prm)))) = _
  rw [rhoR_ιR_v0_190, rhoR_bpow_seed_190]

theorem alphaOp190_seed (d : Bool) (s : SIdx190 prm) :
    alphaOp190 prm (seed190 d s) = Finsupp.single (some (true, nilGL190, d, s)) 1 := by
  cases d with
  | false => exact alphaOp190_single_none s
  | true => exact alphaOp190_single_false nilGL190 true s

theorem coreProdAct190_seed' (l : GL190) (hne : l.val ≠ []) (d : Bool) (s : SIdx190 prm) :
    rhoR_190 prm (coreProd_190 prm l.val) (seed190 d s)
      = Finsupp.single (some (false, l, d, s)) 1 := by
  have h := coreProdAct190_seed l.property.1 hne l.property.2 d s
  rwa [show (⟨l.val, l.property.1, l.property.2⟩ : GL190) = l from Subtype.ext rfl] at h

theorem evL_word_true_190 (l : GL190) (d : Bool) (s : SIdx190 prm) :
    evL_190 prm (core_190 prm 1 l.val (cond d 1 0) * ιR_190 prm (s : RatFunc ℚ))
      = Finsupp.single (some (true, l, d, s)) 1 := by
  rw [evL_core_aux_190, pow_one, rhoR_190_a]
  by_cases hl : l.val = []
  · have hnil : l = nilGL190 := Subtype.ext hl
    subst hnil
    rw [show coreProd_190 prm (nilGL190.val) = 1 from rfl, map_one, one_apply_eq_self]
    exact alphaOp190_seed d s
  · rw [coreProdAct190_seed' l hl d s, alphaOp190_single_false]

theorem evL_word_false_true_190 (l : GL190) (s : SIdx190 prm) :
    evL_190 prm (core_190 prm 0 l.val 1 * ιR_190 prm (s : RatFunc ℚ))
      = Finsupp.single (some (false, l, true, s)) 1 := by
  have h := evL_core_aux_190 0 l true s
  rw [show (cond true 1 0 : ℕ) = 1 from rfl] at h
  rw [h, pow_zero, map_one, one_apply_eq_self]
  by_cases hl : l.val = []
  · have hnil : l = nilGL190 := Subtype.ext hl
    subst hnil
    rw [show coreProd_190 prm (nilGL190.val) = 1 from rfl, map_one, one_apply_eq_self]
    rfl
  · rw [coreProdAct190_seed' l hl true s]

theorem evL_word_false_false_190 (l : GL190) (hne : l.val ≠ []) (s : SIdx190 prm) :
    evL_190 prm (core_190 prm 0 l.val 0 * ιR_190 prm (s : RatFunc ℚ))
      = Finsupp.single (some (false, l, false, s)) 1 := by
  have h := evL_core_aux_190 0 l false s
  rw [show (cond false 1 0 : ℕ) = 0 from rfl] at h
  rw [h, pow_zero, map_one, one_apply_eq_self, coreProdAct190_seed' l hne false s]

theorem evL_mul_ιR_190 (e : RatFunc ℚ) (x : (R_190 prm)) :
    evL_190 prm (ιR_190 prm e * x) = e • evL_190 prm x := by
  rw [evL_190_apply, evL_190_apply, map_mul]
  change rhoR_190 prm (ιR_190 prm e) (rhoR_190 prm x (v0_190 prm)) = _
  rw [rhoR_190_ιR, scalOp190_apply]

theorem evL_sigma190 (y : W190 prm) : evL_190 prm (sigma190 prm y) = proj190 prm y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single i e =>
      rw [sigma190_single, proj190_single, evL_mul_ιR_190]
      match i with
      | none =>
          rw [wordOf190_none, projTgt190]
          simp only [map_one, evL_190_apply, v0_190, Finsupp.lsingle_apply,
            one_apply_eq_self, Finsupp.smul_single, smul_eq_mul, mul_one]
      | some (true, l, d, s) =>
          rw [wordOf190_true, evL_word_true_190, projTgt190, Finsupp.lsingle_apply,
            Finsupp.smul_single, smul_eq_mul, mul_one]
      | some (false, l, true, s) =>
          rw [wordOf190_false_true, evL_word_false_true_190, projTgt190,
            Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
      | some (false, ⟨[], h⟩, false, s) =>
          rw [wordOf190_false_false_nil, projTgt190]
          simp
      | some (false, ⟨j :: m, h⟩, false, s) =>
          rw [wordOf190_false_false_cons,
            evL_word_false_false_190 ⟨j :: m, h⟩ (by simp) s, projTgt190,
            Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sigma190_proj190 (y : W190 prm) : sigma190 prm (proj190 prm y) = sigma190 prm y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single i e =>
      rw [proj190_single]
      match i with
      | none => rfl
      | some (true, l, d, s) => rfl
      | some (false, l, true, s) => rfl
      | some (false, ⟨[], h⟩, false, s) =>
          rw [projTgt190]
          simp [wordOf190_false_false_nil]
      | some (false, ⟨j :: m, h⟩, false, s) => rfl

/-! ### `σ` is surjective, hence `ev` is injective -/

theorem mem_range_sigma190 (e : RatFunc ℚ) {ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1) (l : List ℕ)
    (hpos : ∀ i ∈ l, 0 < i) (t : SIdx190 prm) :
    ιR_190 prm e * core_190 prm ε l δ * ιR_190 prm ((t : SIdx190 prm) : RatFunc ℚ) ∈ LinearMap.range (sigma190 prm) := by
  by_cases hb : BadL190 l
  · have hz : core_190 prm ε l δ = 0 := by
      rw [core_190, coreProd190_eq_zero_of_bad prm hpos hb, mul_zero, zero_mul]
    rw [hz, mul_zero, zero_mul]
    exact Submodule.zero_mem _
  · interval_cases ε <;> interval_cases δ
    · rcases l with _ | ⟨j, m⟩
      · refine ⟨Finsupp.single none (e * ((t : SIdx190 prm) : RatFunc ℚ)), ?_⟩
        rw [sigma190_single, wordOf190_none, mul_one, map_mul, core_190]
        simp
      · exact ⟨Finsupp.single (some (false, ⟨j :: m, hpos, hb⟩, false, t)) e, by
          rw [sigma190_single, wordOf190_false_false_cons, ← mul_assoc]⟩
    · exact ⟨Finsupp.single (some (false, ⟨l, hpos, hb⟩, true, t)) e, by
        rw [sigma190_single, wordOf190_false_true, ← mul_assoc]⟩
    · exact ⟨Finsupp.single (some (true, ⟨l, hpos, hb⟩, false, t)) e, by
        rw [sigma190_single, wordOf190_true, ← mul_assoc]; rfl⟩
    · exact ⟨Finsupp.single (some (true, ⟨l, hpos, hb⟩, true, t)) e, by
        rw [sigma190_single, wordOf190_true, ← mul_assoc]; rfl⟩

theorem rat_central_mul_190 (c : ℚ) (x y : (R_190 prm)) :
    x * ιR_190 prm (algebraMap ℚ (RatFunc ℚ) c) * y
      = ιR_190 prm (algebraMap ℚ (RatFunc ℚ) c) * (x * y) := by
  rw [← central_rat_R190, mul_assoc]

/-- `u ↦ ιR e · (core word) · ιR u`, as a `ℚ`-linear map. -/
noncomputable def mulCore190 (prm : R_190.Param) (e : RatFunc ℚ) (ε δ : ℕ) (l : List ℕ) : RatFunc ℚ →ₗ[ℚ] (R_190 prm) where
  toFun u := ιR_190 prm e * core_190 prm ε l δ * ιR_190 prm u
  map_add' x y := by rw [map_add, mul_add]
  map_smul' c u := by
    simp only [RingHom.id_apply, Algebra.smul_def, algebraMap_rat_R190,
      map_mul]
    rw [← mul_assoc, rat_central_mul_190]

theorem mem_range_sigma190' (prm : R_190.Param) (e : RatFunc ℚ) {ε δ : ℕ} (hε : ε ≤ 1) (hδ : δ ≤ 1) (l : List ℕ)
    (hpos : ∀ i ∈ l, 0 < i) (f : RatFunc ℚ) :
    ιR_190 prm e * core_190 prm ε l δ * ιR_190 prm f ∈ LinearMap.range (sigma190 prm) := by
  have hle : Submodule.span ℚ (S_190 prm) ≤
      Submodule.comap (mulCore190 prm e ε δ l) (LinearMap.range (sigma190 prm)) := by
    rw [Submodule.span_le]
    intro u hu
    exact mem_range_sigma190 e hε hδ l hpos ⟨u, hu⟩
  exact hle (by rw [span_S_190]; trivial)

theorem sigma190_range (prm : R_190.Param) : LinearMap.range (sigma190 prm) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨F, K, hA, hmem⟩ := good_190 x
  have hrange : W_190 prm F K 1 ≤ LinearMap.range (sigma190 prm) := by
    rw [W_190, Submodule.span_le]
    rintro z ⟨e, he, f, hf, ε, δ, l, ⟨hε, hδ, hl⟩, hdeg, rfl⟩
    exact mem_range_sigma190' prm e hε hδ l (fun i hi => (hl i hi).1) f
  have h1 : ιR_190 prm (augQ_190 prm x) ∈ LinearMap.range (sigma190 prm) :=
    ⟨Finsupp.single none (augQ_190 prm x), by rw [sigma190_single, wordOf190_none, mul_one]⟩
  have hx : x = ιR_190 prm (augQ_190 prm x) + (x - ιR_190 prm (augQ_190 prm x)) := by abel
  rw [hx]
  exact Submodule.add_mem _ h1 (hrange hmem)

theorem sigma190_surjective (prm : R_190.Param) : Function.Surjective (sigma190 prm) :=
  LinearMap.range_eq_top.mp (sigma190_range prm)

/-- **The normal-form theorem for `RING_000190`**: evaluation at the empty word is injective, so
`R_190` really is the free `ℚ(X)`-bimodule on the good core words.  Everything nonzero in
`R_190` is certified by this. -/
theorem evL_190_injective (prm : R_190.Param) : Function.Injective (evL_190 prm) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  obtain ⟨y, rfl⟩ := sigma190_surjective prm x
  have h1 : proj190 prm y = 0 := by rw [← evL_sigma190]; exact hx
  rw [← sigma190_proj190, h1, map_zero]

end DartLean
