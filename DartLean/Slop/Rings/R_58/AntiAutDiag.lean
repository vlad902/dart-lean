module

public import DartLean.Slop.Rings.R_58.AntiAutIndex
public import DartLean.Slop.Endomorphism.EndFinsupp

@[expose] public section

namespace DartLean

/-! # Diagonal operators and the commutant of `d₀ = diag(0,1,2,…)` in `R_58`

* `R_58.diag : (ℕ → ℚ) →ₐ[ℚ] End_ℚ(ℚ^(ℕ))`, the diagonal operators;
* `R_58.algebraQ`: the `ℚ`-algebra structure of `R_58` (a `def`, used as a local instance),
  with `R_58.mkₐ` the quotient map as an algebra map;
* `hasFiniteRange_sub_diag`: if `[X, D₀]` has finite rank then `X` is diagonal
  modulo finite rank, where `D₀ = diag(0,1,2,…)`; the entries of `[X, D₀]` are `(j − i) X_{ij}`;
* the units of `R_58` commuting with `d₀ = mk D₀` are exactly the classes `mk (diag a)` with
  `a : ℕ → ℚˣ` (`exists_diag_units_of_commute`);
* `p(d₀)` is a unit of `R_58` for every `p ≠ 0` (`isUnit_aeval_d₀`). -/

namespace R_58

open LinearMap Submodule Module EndFinsupp

local notation "V" => (ℕ →₀ ℚ)

/-! ### Diagonal operators -/

/-- The diagonal operator with entries `a`. -/
noncomputable def diagL (a : ℕ → ℚ) : Module.End ℚ V where
  toFun v := Finsupp.ofSupportFinite (fun i => a i * v i)
    (v.support.finite_toSet.subset fun i hi => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hi
      exact Finsupp.mem_support_iff.mpr hi.2)
  map_add' v w := by
    ext i
    simp [Finsupp.ofSupportFinite_coe, mul_add]
  map_smul' c v := by
    ext i
    simp [Finsupp.ofSupportFinite_coe]
    ring

@[simp] theorem diagL_apply (a : ℕ → ℚ) (v : V) (i : ℕ) : diagL a v i = a i * v i := rfl

/-- The diagonal operators as an algebra map. -/
noncomputable def diag : (ℕ → ℚ) →ₐ[ℚ] Module.End ℚ V where
  toFun := diagL
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [add_mul]
  commutes' r := by
    ext j i
    by_cases h : j = i <;> simp [h]

@[simp] theorem diag_apply (a : ℕ → ℚ) (v : V) (i : ℕ) : diag a v i = a i * v i := rfl

/-! ### Finite rank via supports -/

/-- A finitely generated subspace of `ℚ^(ℕ)` lies in a finite coordinate subspace. -/
theorem exists_le_supported_of_fg {W : Submodule ℚ V} (hW : W.FG) :
    ∃ S : Finset ℕ, W ≤ Finsupp.supported ℚ ℚ (S : Set ℕ) := by
  classical
  obtain ⟨G, rfl⟩ := hW
  refine ⟨G.sup Finsupp.support, ?_⟩
  rw [Submodule.span_le]
  intro g hg
  rw [SetLike.mem_coe, Finsupp.mem_supported]
  exact Finset.le_sup (f := Finsupp.support) hg

theorem fg_supported (S : Finset ℕ) : (Finsupp.supported ℚ ℚ (S : Set ℕ)).FG := by
  rw [Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (S.finite_toSet.image _)

theorem hasFiniteRange_of_range_le {f : Module.End ℚ V} (S : Finset ℕ)
    (h : LinearMap.range f ≤ Finsupp.supported ℚ ℚ (S : Set ℕ)) : f.HasFiniteRange :=
  hasFiniteRange_iff_range.mpr ((fg_supported S).of_le h)

/-- A diagonal operator has finite rank iff it has finitely many nonzero entries. -/
theorem hasFiniteRange_diag_iff {a : ℕ → ℚ} :
    (diag a).HasFiniteRange ↔ {i | a i ≠ 0}.Finite := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := exists_le_supported_of_fg (hasFiniteRange_iff_range.mp h)
    refine S.finite_toSet.subset fun i (hi : a i ≠ 0) => ?_
    have hmem := hS ⟨Finsupp.single i 1, rfl⟩
    rw [Finsupp.mem_supported] at hmem
    exact hmem (by simp [hi])
  · intro h
    refine hasFiniteRange_of_range_le h.toFinset ?_
    rintro _ ⟨v, rfl⟩
    rw [Finsupp.mem_supported]
    intro i hi
    have hi' : diag a v i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [diag_apply] at hi'
    simpa using left_ne_zero_of_mul hi'

theorem mk_diag_eq_mk_diag {a b : ℕ → ℚ} (h : {i | a i ≠ b i}.Finite) :
    R_58.mk (diag a) = R_58.mk (diag b) := by
  rw [mk_eq_mk_iff, ← map_sub, hasFiniteRange_diag_iff]
  simpa [sub_eq_zero] using h

/-! ### The commutant of `D₀` modulo finite rank -/

/-- `D₀ = diag(0, 1, 2, …)`. -/
noncomputable def D₀ : Module.End ℚ V := diag fun i => (i : ℚ)

/-- If `X D₀ − D₀ X` has finite rank, then `X` is diagonal modulo finite rank. -/
theorem hasFiniteRange_sub_diag {X : Module.End ℚ V} (h : (X * D₀ - D₀ * X).HasFiniteRange) :
    (X - diag fun i => entry X i i).HasFiniteRange := by
  obtain ⟨S, hS⟩ := exists_le_supported_of_fg (hasFiniteRange_iff_range.mp h)
  -- off-diagonal entries outside the rows `S` vanish
  have hoff : ∀ i ∉ S, ∀ j, j ≠ i → entry X i j = 0 := by
    intro i hi j hji
    have hmem := hS ⟨Finsupp.single j 1, rfl⟩
    rw [Finsupp.mem_supported] at hmem
    have hc : (X * D₀ - D₀ * X) (Finsupp.single j 1) i = 0 := by
      by_contra hne
      exact hi (hmem (Finsupp.mem_support_iff.mpr hne))
    have hD : D₀ (Finsupp.single j 1) = (j : ℚ) • Finsupp.single j 1 := by
      ext l
      by_cases hl : l = j
      · subst hl; simp [D₀]
      · simp [D₀, hl]
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hD, map_smul] at hc
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul, D₀,
      diag_apply] at hc
    have hne : (j : ℚ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
    have : ((j : ℚ) - i) * entry X i j = 0 := by rw [entry_def]; linear_combination hc
    exact (mul_eq_zero.mp this).resolve_left hne
  refine hasFiniteRange_of_range_le S ?_
  rintro _ ⟨v, rfl⟩
  rw [Finsupp.mem_supported]
  intro i hi
  by_contra hiS
  refine Finsupp.mem_support_iff.mp hi (apply_eq_zero_of_forall _ v i fun j _ => ?_)
  rw [entry_def, LinearMap.sub_apply, Finsupp.coe_sub, Pi.sub_apply, diag_apply]
  by_cases hji : j = i
  · subst hji; simp [entry_def]
  · rw [← entry_def, hoff i hiS j hji]; simp [hji]

/-! ### `R_58` as a `ℚ`-algebra -/

/-- `R_58.mk` with source `End_ℚ(ℚ^(ℕ))`. -/
noncomputable def mkE : Module.End ℚ V →+* R_58 := R_58.mk

theorem mk_surjective' (x : R_58) : ∃ X : Module.End ℚ V, R_58.mk X = x :=
  R_58.mk_surjective x

/-- The `ℚ`-algebra structure of `R_58`, from the scalars of `End_ℚ(ℚ^(ℕ))`. -/
@[instance_reducible]
noncomputable def algebraQ : Algebra ℚ R_58 :=
  RingHom.toAlgebra' (mkE.comp (algebraMap ℚ (Module.End ℚ V))) fun c x => by
    obtain ⟨X, rfl⟩ := mk_surjective' x
    change R_58.mk (algebraMap ℚ (Module.End ℚ V) c) * R_58.mk X =
      R_58.mk X * R_58.mk (algebraMap ℚ (Module.End ℚ V) c)
    rw [← map_mul, ← map_mul]
    exact congrArg R_58.mk (Algebra.commutes c X)

attribute [local instance] algebraQ

/-- The quotient map as an algebra map. -/
noncomputable def mkₐ : Module.End ℚ V →ₐ[ℚ] R_58 :=
  { mkE with commutes' := fun _ => rfl }

@[simp] theorem mkₐ_apply (X : Module.End ℚ V) : mkₐ X = R_58.mk X := rfl

/-- `d₀ = diag(0, 1, 2, …) mod F`. -/
noncomputable def d₀ : R_58 := R_58.mk D₀

/-- `p(D₀) = diag (p(0), p(1), …)`. -/
theorem aeval_D₀ (p : Polynomial ℚ) :
    Polynomial.aeval D₀ p = diag fun i => p.eval (i : ℚ) := by
  rw [D₀, Polynomial.aeval_algHom_apply]
  congr 1
  funext i
  have := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ℕ => ℚ) i)
    (fun i : ℕ => (i : ℚ)) p
  simp only [Pi.evalAlgHom_apply] at this
  rw [← this, Polynomial.coe_aeval_eq_eval]

theorem aeval_d₀ (p : Polynomial ℚ) :
    Polynomial.aeval d₀ p = R_58.mk (diag fun i => p.eval (i : ℚ)) := by
  rw [d₀, ← mkₐ_apply, Polynomial.aeval_algHom_apply, aeval_D₀, mkₐ_apply]

/-- A diagonal with finitely many zeros is a unit modulo finite rank. -/
theorem isUnit_mk_diag {a : ℕ → ℚ} (h : {i | a i = 0}.Finite) : IsUnit (R_58.mk (diag a)) := by
  have key : ∀ b : ℕ → ℚ, (∀ i, a i ≠ 0 → b i = 1) →
      R_58.mk (diag b) = 1 := fun b hb => by
    rw [← map_one R_58.mk, ← map_one diag]
    refine mk_diag_eq_mk_diag (h.subset fun i hi => ?_)
    by_contra hai
    exact hi (hb i hai)
  refine ⟨⟨R_58.mk (diag a), R_58.mk (diag fun i => (a i)⁻¹), ?_, ?_⟩, rfl⟩
  · rw [← map_mul, ← map_mul]
    exact key _ fun i hi => by simp [mul_inv_cancel₀ hi]
  · rw [← map_mul, ← map_mul]
    exact key _ fun i hi => by simp [inv_mul_cancel₀ hi]

/-- `p(d₀)` is a unit of `R_58` for every `p ≠ 0`. -/
theorem isUnit_aeval_d₀ {p : Polynomial ℚ} (hp : p ≠ 0) : IsUnit (Polynomial.aeval d₀ p) := by
  rw [aeval_d₀]
  refine isUnit_mk_diag ?_
  refine ((p.rootSet_finite ℚ).preimage (Nat.cast_injective.injOn)).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq] at hi
  simp [Polynomial.mem_rootSet, hp, hi]

/-! ### Units commuting with `d₀` -/

/-- An element commuting with `d₀` is the class of a diagonal operator. -/
theorem exists_diag_of_commute {x : R_58} (hx : Commute x d₀) :
    ∃ a : ℕ → ℚ, x = R_58.mk (diag a) := by
  obtain ⟨X, rfl⟩ := mk_surjective' x
  refine ⟨fun i => entry X i i, (mk_eq_mk_iff (X := X)).mpr (hasFiniteRange_sub_diag ?_)⟩
  have : R_58.mk (X * D₀) = R_58.mk (D₀ * X) := by rw [map_mul, map_mul]; exact hx.eq
  have h := (mk_eq_mk_iff (X := X * D₀) (Y := D₀ * X)).mp this
  exact h

/-- **The units of `R_58` commuting with `d₀`** are the classes `mk (diag a)`, `a : ℕ → ℚˣ`. -/
theorem exists_diag_units_of_commute {x : R_58} (hu : IsUnit x) (hx : Commute x d₀) :
    ∃ a : ℕ → ℚˣ, x = R_58.mk (diag fun i => (a i : ℚ)) := by
  classical
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨α, hα⟩ := exists_diag_of_commute hx
  obtain ⟨β, hβ⟩ := exists_diag_of_commute hx.units_inv_left
  have h1 : R_58.mk (diag (α * β)) = R_58.mk (diag 1) := by
    rw [map_mul, map_mul, ← hα, ← hβ, Units.mul_inv, map_one, map_one]
  rw [mk_eq_mk_iff, ← map_sub, hasFiniteRange_diag_iff] at h1
  have hfin : {i | α i = 0}.Finite := h1.subset fun i (hi : α i = 0) => by simp [hi]
  refine ⟨fun i => if h : α i = 0 then 1 else Units.mk0 (α i) h, ?_⟩
  rw [hα]
  refine mk_diag_eq_mk_diag (hfin.subset fun i hi => ?_)
  by_contra h0
  have h0' : α i ≠ 0 := h0
  exact hi (by simp [h0'])

end R_58

end DartLean
