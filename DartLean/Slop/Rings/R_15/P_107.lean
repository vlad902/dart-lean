module

public import DartLean.Slop.RingProperties.P_107.Def
public import DartLean.Slop.Rings.R_15.Def
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace DartLean

namespace R_15

/-! # `R_15` is not left simple-injective (`PROP_000107`)

`E = End_ℚ(V)`, `V = ℚ^(ℕ)`, maps acting on the left (so `Ideal E` is the lattice of left ideals,
`r • s = r ∘ s`).  Let `T` be the left ideal of maps whose image lies in a finite coordinate
subspace (the finite-rank maps).  For `s ∈ T` the "rows" `i ↦ (k ↦ (s eₖ)ᵢ) ∈ ℚ^ℕ` vanish for
all but finitely many `i`.  Fix `θ ∈ (ℚ^ℕ)*` killing `ℚ^(ℕ)` with `θ(1) = 1` (it exists since
`1 ∉ ℚ^(ℕ)`), and put `Ψ(s)ᵢ = θ(rowᵢ s)`, an `E`-linear map `T → V`.  Then
`f(s) = (x ↦ x₀ Ψ(s))` is `E`-linear `T → E` with image `≅ V`, a simple module.  If `f` extended,
`f(s) = s ∘ c`; evaluating at `e₀` with `s = (x ↦ xₖ e₀)` forces `c e₀ = 0`, and then the
summation map `x ↦ (∑ xₖ) e₀` gives `e₀ = 0`. -/

local notation "V" => (ℕ →₀ ℚ)
local notation "E" => Module.End ℚ (ℕ →₀ ℚ)

/-- A vector supported in `F` is the corresponding finite combination of basis vectors. -/
theorem apply_of_mem_supported (r : E) {F : Finset ℕ} {w : V}
    (hw : w ∈ Finsupp.supported ℚ ℚ (↑F : Set ℕ)) :
    r w = ∑ j ∈ F, w j • r (Finsupp.single j 1) := by
  have hw' : w = ∑ j ∈ F, w j • Finsupp.single j (1 : ℚ) := by
    ext i
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · by_contra h
      exact hi ((Finsupp.mem_supported ℚ w).mp hw (Finsupp.mem_support_iff.mpr h))
  conv_lhs => rw [hw', map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul r _ _

/-- The left ideal of maps with image in a finite coordinate subspace. -/
noncomputable def T : Submodule E E where
  carrier := {s | ∃ F : Finset ℕ, ∀ x, s x ∈ Finsupp.supported ℚ ℚ (↑F : Set ℕ)}
  add_mem' := by
    rintro s t ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F ∪ G, fun x => ?_⟩
    rw [Finset.coe_union, Finsupp.supported_union]
    exact Submodule.add_mem_sup (hF x) (hG x)
  zero_mem' := ⟨∅, fun x => by simp⟩
  smul_mem' := by
    rintro r s ⟨F, hF⟩
    refine ⟨F.biUnion fun j => (r (Finsupp.single j 1)).support, fun x => ?_⟩
    change r (s x) ∈ _
    rw [apply_of_mem_supported r (hF x)]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    rw [Finsupp.mem_supported]
    intro i hi
    simp only [Finset.coe_biUnion, Set.mem_iUnion]
    exact ⟨j, hj, hi⟩

/-- The `i`-th row of `s`, as an element of `ℚ^ℕ`. -/
noncomputable def row (s : E) (i : ℕ) : ℕ → ℚ := fun k => s (Finsupp.single k 1) i

theorem row_eq_zero {s : E} {F : Finset ℕ} (hF : ∀ x, s x ∈ Finsupp.supported ℚ ℚ (↑F : Set ℕ))
    {i : ℕ} (hi : i ∉ F) : row s i = 0 := by
  funext k
  by_contra h
  exact hi ((Finsupp.mem_supported ℚ _).mp (hF _) (Finsupp.mem_support_iff.mpr h))

/-- A functional on `ℚ^ℕ` killing `ℚ^(ℕ)` and taking the value `1` at the constant `1`. -/
theorem exists_theta : ∃ θ : Module.Dual ℚ (ℕ → ℚ),
    (∀ w : V, θ ⇑w = 0) ∧ θ (fun _ => 1) = 1 := by
  set p := LinearMap.range (Finsupp.lcoeFun : V →ₗ[ℚ] ℕ → ℚ)
  have h1 : (fun _ => (1 : ℚ)) ∉ p := by
    rintro ⟨w, hw⟩
    have hfin := w.support.finite_toSet
    have : (w.support : Set ℕ) = Set.univ := by
      ext i
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_univ, iff_true]
      have := congrFun hw i
      simp only [Finsupp.lcoeFun_apply] at this
      rw [this]; exact one_ne_zero
    rw [this] at hfin
    exact Set.infinite_univ hfin
  obtain ⟨f, hf, hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  refine ⟨(f fun _ => 1)⁻¹ • f, fun w => ?_, ?_⟩
  · have : f ⇑w ∈ p.map f := Submodule.mem_map_of_mem ⟨w, rfl⟩
    rw [hp, Submodule.mem_bot] at this
    simp [this]
  · simp [hf]

variable (θ : Module.Dual ℚ (ℕ → ℚ))

/-- `Ψ(s)ᵢ = θ(rowᵢ s)`. -/
noncomputable def Psi : T →ₗ[E] V where
  toFun s := Finsupp.ofSupportFinite (fun i => θ (row s.val i)) (by
    obtain ⟨F, hF⟩ := s.property
    refine F.finite_toSet.subset fun i hi => ?_
    by_contra h
    exact hi (by simp [row_eq_zero hF h]))
  map_add' s t := by
    ext i
    simp only [Finsupp.ofSupportFinite_coe, Finsupp.add_apply, ← map_add]
    rfl
  map_smul' r s := by
    obtain ⟨F, hF⟩ := s.property
    ext i
    simp only [Finsupp.ofSupportFinite_coe, RingHom.id_apply]
    have hrow : row (r • s : T).val i = ∑ j ∈ F, r (Finsupp.single j 1) i • row s.val j := by
      funext k
      change r (s.val (Finsupp.single k 1)) i = _
      rw [apply_of_mem_supported r (hF _), Finsupp.finsetSum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [row, mul_comm]
    have hsupp : Finsupp.ofSupportFinite (fun i => θ (row s.val i)) (by
        refine F.finite_toSet.subset fun i hi => ?_
        by_contra h
        exact hi (by simp [row_eq_zero hF h])) ∈ Finsupp.supported ℚ ℚ (↑F : Set ℕ) := by
      rw [Finsupp.mem_supported]
      intro i hi
      by_contra h
      exact (Finsupp.mem_support_iff.mp hi) (by simp [Finsupp.ofSupportFinite_coe,
        row_eq_zero hF h])
    rw [hrow, map_sum]
    change _ = (r _) i
    rw [apply_of_mem_supported r hsupp, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finsupp.ofSupportFinite_coe, mul_comm]

theorem Psi_apply (s : T) (i : ℕ) : Psi θ s i = θ (row s.val i) := rfl

/-- `w ↦ (x ↦ x₀ w)`, an injective `E`-linear map `V → E`. -/
noncomputable def iota : V →ₗ[E] E where
  toFun w := (Finsupp.lapply 0).smulRight w
  map_add' v w := by ext x; simp
  map_smul' r w := by ext x; simp

theorem iota_apply (w x : V) : iota w x = x 0 • w := rfl

theorem iota_injective : Function.Injective iota := by
  intro v w h
  have := LinearMap.congr_fun h (Finsupp.single 0 1)
  simpa [iota_apply] using this

/-- The summation map `x ↦ (∑ₖ xₖ) e₀`. -/
noncomputable def s1 : E :=
  (Finsupp.linearCombination ℚ (fun _ : ℕ => (1 : ℚ))).smulRight (Finsupp.single 0 1)

/-- The map `x ↦ xₖ e₀`. -/
noncomputable def sk (k : ℕ) : E := (Finsupp.lapply k).smulRight (Finsupp.single 0 1)

theorem s1_mem : s1 ∈ T := ⟨{0}, fun x y hy => by
  simp only [Finset.coe_singleton, Set.mem_singleton_iff]
  by_contra h
  simp [s1, Ne.symm h] at hy⟩

theorem sk_mem (k : ℕ) : sk k ∈ T := ⟨{0}, fun x y hy => by
  simp only [Finset.coe_singleton, Set.mem_singleton_iff]
  by_contra h
  simp [sk, Ne.symm h] at hy⟩

theorem row_s1 (i : ℕ) : row s1 i = (Finsupp.single 0 (1 : ℚ) i) • fun _ => (1 : ℚ) := by
  funext k
  simp [row, s1]

theorem row_sk (k i : ℕ) : row (sk k) i = ⇑(Finsupp.single k (Finsupp.single 0 (1 : ℚ) i)) := by
  funext k'
  simp only [row, sk, LinearMap.smulRight_apply, Finsupp.lapply_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.single_apply]
  split_ifs <;> simp_all

end R_15

open R_15 in
/-- **`R_15` is not left simple-injective.** -/
@[dart_ring_property]
theorem not_P_107_left_R_15 : ¬ P_107.left R_15 := by
  intro h0
  have h : ∀ (T : Ideal (Module.End ℚ (ℕ →₀ ℚ))) (f : T →ₗ[Module.End ℚ (ℕ →₀ ℚ)]
      Module.End ℚ (ℕ →₀ ℚ)), IsSimpleModule _ (LinearMap.range f) →
      IdealHomExtension.Extends f := h0
  obtain ⟨θ, hθ0, hθ1⟩ := exists_theta
  let f : T →ₗ[Module.End ℚ (ℕ →₀ ℚ)] Module.End ℚ (ℕ →₀ ℚ) := iota.comp (Psi θ)
  have hPsi1 : Psi θ ⟨s1, s1_mem⟩ = Finsupp.single 0 1 := by
    ext i
    rw [Psi_apply, row_s1, map_smul, hθ1]
    simp
  have hPsik (k : ℕ) : Psi θ ⟨sk k, sk_mem k⟩ = 0 := by
    ext i
    rw [Psi_apply, row_sk, hθ0]
    rfl
  have hrange : LinearMap.range f = LinearMap.range iota := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨iota w * s1, T.smul_mem (iota w) s1_mem⟩, ?_⟩
    change iota (Psi θ (iota w • (⟨s1, s1_mem⟩ : T))) = _
    rw [map_smul, hPsi1]
    congr 1
    change iota w (Finsupp.single 0 1) = w
    simp [iota_apply]
  have hsimple : IsSimpleModule (Module.End ℚ (ℕ →₀ ℚ)) (LinearMap.range f) := by
    rw [hrange]
    exact IsSimpleModule.congr (LinearEquiv.ofInjective _ iota_injective).symm
  obtain ⟨g, hg⟩ := h T f hsimple
  have hgs (s : Module.End ℚ (ℕ →₀ ℚ)) (hs : s ∈ T) : f ⟨s, hs⟩ = s * g 1 := by
    rw [← hg s hs, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  set v := g 1 (Finsupp.single 0 1)
  have hv : v = 0 := by
    ext k
    have := LinearMap.congr_fun (hgs (sk k) (sk_mem k)) (Finsupp.single 0 1)
    change iota (Psi θ ⟨sk k, sk_mem k⟩) _ = sk k v at this
    rw [hPsik, map_zero, LinearMap.zero_apply] at this
    have := congrArg (fun w : ℕ →₀ ℚ => w 0) this
    simpa [sk] using this.symm
  have := LinearMap.congr_fun (hgs s1 s1_mem) (Finsupp.single 0 1)
  change iota (Psi θ ⟨s1, s1_mem⟩) _ = s1 v at this
  rw [hPsi1, hv, map_zero, iota_apply] at this
  have := congrArg (fun w : ℕ →₀ ℚ => w 0) this
  simp at this

end DartLean
