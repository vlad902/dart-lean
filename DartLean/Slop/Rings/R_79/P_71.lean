module

public import DartLean.RingProperties.P_71.Def
public import DartLean.Slop.Rings.R_79.IntMultiples
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # `RING_000079` is neither left nor right semihereditary (`PROP_000071`)

Let `a = a₁₂` (a generator that never starts a forbidden factor, so `a·x` just prefixes `a` to
every word of the normal form of `x`).  Suppose the f.g. left ideal `I = R·2 + R·a` is projective,
and split `R² → I`, `(x, y) ↦ x·2 + y·a`, by `s : I → R²`, `s(2) = (c₁, d₁)`, `s(a) = (c₂, d₂)`.  Then

* `c₁·2 + d₁·a = 2`;
* `a·2 = 2·a` in `I` gives `a c₁ = 2 c₂` and `a d₁ = 2 d₂`, so `c₁ = 2c'`, `d₁ = 2d'`
  (all coefficients of `a·x` are coefficients of `x`);
* hence `2(2c' + d'a - 1) = 0`, and as `R` is a domain, `c'·2 + d'·a = 1`.

But in the characteristic-`2` model `A = [[1,0,0],[0,ι₁,ι₂]]`, `B = [[1,0],[0,π₁],[0,π₂]]` over
`End_{𝔽₂}(𝔽₂^{(ℕ)})` both `2` and `a = A₀₁` map to `0`, giving `0 = 1`.
The right side follows from the transpose involution. -/

namespace R_79.Model2

/-- `V = 𝔽₂^{(ℕ)}`. -/
abbrev V : Type := ℕ →₀ ZMod 2

/-- `V ≅ V × V`, from `ℕ ≃ ℕ ⊕ ℕ`. -/
noncomputable def splitEquiv : V ≃ₗ[ZMod 2] V × V :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp (ZMod 2))

noncomputable def ι₁ : Module.End (ZMod 2) V :=
  splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inl (ZMod 2) V V
noncomputable def ι₂ : Module.End (ZMod 2) V :=
  splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inr (ZMod 2) V V
noncomputable def π₁ : Module.End (ZMod 2) V :=
  LinearMap.fst (ZMod 2) V V ∘ₗ splitEquiv.toLinearMap
noncomputable def π₂ : Module.End (ZMod 2) V :=
  LinearMap.snd (ZMod 2) V V ∘ₗ splitEquiv.toLinearMap

theorem π₁_mul_ι₁ : π₁ * ι₁ = 1 := by
  change π₁ ∘ₗ ι₁ = LinearMap.id
  simp [π₁, ι₁, LinearMap.comp_assoc, LinearMap.fst_comp_inl]

theorem π₂_mul_ι₂ : π₂ * ι₂ = 1 := by
  change π₂ ∘ₗ ι₂ = LinearMap.id
  simp [π₂, ι₂, LinearMap.comp_assoc, LinearMap.snd_comp_inr]

theorem π₂_mul_ι₁ : π₂ * ι₁ = 0 := by
  change π₂ ∘ₗ ι₁ = 0
  simp [π₂, ι₁, LinearMap.comp_assoc, LinearMap.snd_comp_inl]

theorem π₁_mul_ι₂ : π₁ * ι₂ = 0 := by
  change π₁ ∘ₗ ι₂ = 0
  simp [π₁, ι₂, LinearMap.comp_assoc, LinearMap.fst_comp_inr]

theorem ι₁_mul_π₁_add_ι₂_mul_π₂ : ι₁ * π₁ + ι₂ * π₂ = 1 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self, ι₁, ι₂, π₁, π₂,
    LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← map_add]
  simp

/-- The model ring. -/
abbrev S : Type := Module.End (ZMod 2) V

noncomputable def Amat : Matrix (Fin 2) (Fin 3) S := !![1, 0, 0; 0, ι₁, ι₂]
noncomputable def Bmat : Matrix (Fin 3) (Fin 2) S := !![1, 0; 0, π₁; 0, π₂]

theorem Amat_mul_Bmat : Amat * Bmat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_three, ι₁_mul_π₁_add_ι₂_mul_π₂]

theorem Bmat_mul_Amat : Bmat * Amat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Bmat, Matrix.mul_apply, Fin.sum_univ_two,
      π₁_mul_ι₁, π₁_mul_ι₂, π₂_mul_ι₁, π₂_mul_ι₂]

noncomputable def gen : Gen_79 → S
  | .inl (i, j) => Amat i j
  | .inr (k, l) => Bmat k l

noncomputable def φ : F_79 →ₐ[ℤ] S := FreeAlgebra.lift ℤ gen

theorem map_A_free : A_free.map (φ : F_79 →+* S) = Amat := by
  ext i j
  simp [A_free, φ, gen, Matrix.map_apply]

theorem map_B_free : B_free.map (φ : F_79 →+* S) = Bmat := by
  ext i j
  simp [B_free, φ, gen, Matrix.map_apply]

theorem rel_map : ∀ ⦃x y : F_79⦄, Rel_79 x y → (φ : F_79 →+* S) x = (φ : F_79 →+* S) y := by
  rintro _ _ (⟨i, j⟩ | ⟨i, j⟩)
  · have h : ((A_free * B_free).map (φ : F_79 →+* S)) i j =
        (1 : Matrix (Fin 2) (Fin 2) S) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Amat_mul_Bmat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have h : ((B_free * A_free).map (φ : F_79 →+* S)) i j =
        (1 : Matrix (Fin 3) (Fin 3) S) i j := by
      rw [Matrix.map_mul, map_A_free, map_B_free, Bmat_mul_Amat]
    rw [Matrix.map_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- The characteristic-`2` model `R_79 → End_{𝔽₂}(𝔽₂^{(ℕ)})`. -/
noncomputable def ψ : R_79 →+* S := RingQuot.lift ⟨(φ : F_79 →+* S), rel_map⟩

theorem ψ_two : ψ ((2 : ℤ) : R_79) = 0 := by
  rw [map_intCast, Int.cast_ofNat, show (2 : S) = algebraMap (ZMod 2) S 2 from (map_ofNat _ 2).symm,
    show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem ψ_a : ψ (A_79 0 1) = 0 := by
  rw [A_79, Matrix.map_apply, A_free, ψ, π_79, RingQuot.lift_mkRingHom_apply]
  simp [φ, gen, Amat]

end R_79.Model2

namespace R_79

open CohnPres

/-- The generator `a₁₂`. -/
abbrev g12 : CohnGen 2 3 := Sum.inl (0, 1)

theorem a_eq : A_79 0 1 = cohnPres_79.φ (FreeAlgebra.ι ℤ g12) := rfl

/-- Left multiplication by `a₁₂` prefixes it to every word of the normal form. -/
theorem ev_a_mul (x : R_79) :
    (cohnPres_79.ev (A_79 0 1 * x) : CohnNF.Mod 2 3) =
      Finsupp.mapDomain (g12 :: ·) (cohnPres_79.ev x : CohnNF.Mod 2 3) := by
  rw [cohnPres_79.ev_mul_eq, a_eq, cohnPres_79.rep_φ, CohnNF.rho_ι, CohnNF.opN_coe, CohnNF.op]
  rw [Finsupp.linearCombination_apply, Finsupp.mapDomain]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [CohnNF.actw_of_not_bad _ _ (fun h' _ => ?_), Finsupp.smul_single_one]
  rcases h' with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [CohnNF.Bad]

theorem mem_of_a_mul_mem {x : R_79} (h : A_79 0 1 * x ∈ R_79.mult 2) : x ∈ R_79.mult 2 := by
  refine R_79.mem_mult_of_dvd fun l => ?_
  have := R_79.dvd_coeff h (g12 :: l)
  rwa [ev_a_mul, Finsupp.mapDomain_apply_of_injective (f := fun x => g12 :: x)
    (fun _ _ h => List.cons_injective h)] at this

end R_79

open R_79 in
/-- **`RING_000079` is not left semihereditary**: the left ideal `R·2 + R·a₁₂` is not
projective. -/
@[dart_ring_property]
theorem not_P_71_left_R_79 : ¬ P_71.left R_79 := by
  classical
  intro h
  have := R_79_isDomain
  set two : R_79 := ((2 : ℤ) : R_79) with htwo
  set a : R_79 := A_79 0 1 with ha
  set I : Ideal R_79 := Ideal.span {two, a} with hI
  have hproj : Module.Projective R_79 I := h I ⟨{two, a}, by simp [hI]⟩
  have h2I : two ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  let v : Fin 2 → I := ![⟨two, h2I⟩, ⟨a, haI⟩]
  let π : (Fin 2 → R_79) →ₗ[R_79] I := Fintype.linearCombination R_79 v
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 hy
    refine ⟨![c, d], Subtype.ext ?_⟩
    simp [π, v, Fintype.linearCombination_apply, Fin.sum_univ_two, ← hcd]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπs : ∀ y : I, ((π (s y) : I) : R_79) = y := fun y => by
    rw [← LinearMap.comp_apply, hs, LinearMap.id_apply]
  have hπ_apply : ∀ x : Fin 2 → R_79, ((π x : I) : R_79) = x 0 * two + x 1 * a := by
    intro x
    simp [π, v, Fintype.linearCombination_apply, Fin.sum_univ_two]
  -- the commutation `a · 2 = 2 · a` inside `I`
  have hcomm : a • (⟨two, h2I⟩ : I) = two • (⟨a, haI⟩ : I) := by
    apply Subtype.ext
    change a * two = two * a
    exact (Int.cast_comm 2 a).symm
  have hs' := congrArg s hcomm
  rw [map_smul, map_smul] at hs'
  have hc : a * s ⟨two, h2I⟩ 0 = two * s ⟨a, haI⟩ 0 := congrFun hs' 0
  have hd : a * s ⟨two, h2I⟩ 1 = two * s ⟨a, haI⟩ 1 := congrFun hs' 1
  obtain ⟨c', hc'⟩ := R_79.mem_mult.1
    (mem_of_a_mul_mem (hc ▸ R_79.mem_mult.2 ⟨_, rfl⟩))
  obtain ⟨d', hd'⟩ := R_79.mem_mult.1
    (mem_of_a_mul_mem (hd ▸ R_79.mem_mult.2 ⟨_, rfl⟩))
  have h1 := hπs ⟨two, h2I⟩
  rw [hπ_apply, hc', hd'] at h1
  rw [← htwo] at h1
  change two * c' * two + two * d' * a = two at h1
  -- `2 (c' 2 + d' a - 1) = 0`
  have h3 : two * (c' * two + d' * a - 1) = 0 := by
    rw [mul_sub, mul_add, mul_one, ← mul_assoc, ← mul_assoc, h1, sub_self]
  have h4 : c' * two + d' * a = 1 := by
    rcases mul_eq_zero.1 h3 with h0 | h0
    · exact absurd h0 (R_79.intCast_ne_zero (by norm_num))
    · exact sub_eq_zero.1 h0
  have h5 := congrArg R_79.Model2.ψ h4
  rw [map_add, map_mul, map_mul, R_79.Model2.ψ_two, R_79.Model2.ψ_a, map_one] at h5
  simp at h5

end DartLean
