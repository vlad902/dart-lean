module

public import DartLean.Slop.Endomorphism.EndFiniteRank
public import DartLean.Slop.OreExtension.DifferentialPolynomial
public import DartLean.Slop.Regular.OreIBN
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section

namespace DartLean

universe u

/-! # `End_K(K^(ℕ)) / (finite rank)` over a differential field, with the derivation `[D, ·]`

For a field `K` and `V = K^(ℕ) = ℕ →₀ K`, `EFRQ.Q K = End_K(V)/S` (`S` the finite-rank ideal)
is simple (as `RING_000058` over `ℚ`) and not IBN (`V ≅ V ⊕ V`).  A derivation `δ` of `K` gives
the additive map `D = δ` coordinatewise on `V`, and `f ↦ [D, f] = D f − f D` is a derivation of
`End_K(V)` preserving `S`, hence of `Q K` (`EFRQ.derivQ`).  It sends the central scalar `c` to
`δ c`, so it is non-inner as soon as `δ ≠ 0`. -/

namespace EFRQ

variable (K : Type u) [Field K]

abbrev V : Type u := ℕ →₀ K

/-- The finite-rank ideal. -/
noncomputable abbrev S : TwoSidedIdeal (Module.End K (V K)) := finiteRankIdeal K (V K)

/-- `End_K(V)/S`. -/
noncomputable def Q : Type u := (S K).ringCon.Quotient

noncomputable instance : Ring (Q K) := inferInstanceAs (Ring (S K).ringCon.Quotient)

/-- The quotient map. -/
noncomputable def mk : Module.End K (V K) →+* Q K := (S K).ringCon.mk'

variable {K}

theorem mk_surjective : Function.Surjective (mk K) := (S K).ringCon.mk'_surjective

theorem mk_eq_zero_iff {f : Module.End K (V K)} : mk K f = 0 ↔ f ∈ S K := by
  change ((S K).ringCon.toQuotient f) = ((S K).ringCon.toQuotient 0) ↔ _
  rw [RingCon.eq, TwoSidedIdeal.rel_iff]
  exact Iff.of_eq (congrArg (· ∈ S K) (sub_zero f))

theorem mk_eq_mk_iff {f g : Module.End K (V K)} : mk K f = mk K g ↔ f - g ∈ S K := by
  rw [← mk_eq_zero_iff, ← sub_eq_zero]
  exact Iff.of_eq (congrArg (· = 0) ((mk K).map_sub f g).symm)

theorem rank_V : Module.rank K (V K) = Cardinal.aleph0 := by simp

theorem one_notMem_S : (1 : Module.End K (V K)) ∉ S K := by
  intro h1
  have hfg : (LinearMap.range (1 : Module.End K (V K))).FG := mem_finiteRankIdeal.mp h1
  rw [show (1 : Module.End K (V K)) = LinearMap.id from rfl, LinearMap.range_id] at hfg
  have : Module.Finite K (V K) := Module.finite_def.mpr hfg
  have hrank : Module.rank K (V K) < Cardinal.aleph0 := Module.rank_lt_aleph0 K _
  rw [rank_V] at hrank
  exact lt_irrefl _ hrank

instance : Nontrivial (Q K) :=
  ⟨⟨1, 0, fun h => one_notMem_S (mk_eq_zero_iff.mp ((map_one (mk K)).trans h))⟩⟩

instance : IsSimpleRing (Q K) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hxI, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
  have hx0' : x ≠ 0 := fun hc => hx0 (hc ▸ TwoSidedIdeal.zero_mem _)
  obtain ⟨f, rfl⟩ := mk_surjective x
  have hfg : ¬ (LinearMap.range f).FG := fun h => hx0' (mk_eq_zero_iff.mpr (mem_finiteRankIdeal.mpr h))
  obtain ⟨g, h, hgh⟩ := exists_mul_mul_eq_one_of_not_fg_range rank_V f hfg
  have : mk K g * mk K f * mk K h ∈ I :=
    TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hxI)
  rwa [← map_mul, ← map_mul, hgh, map_one] at this

/-- The scalars `K → Q K`. -/
noncomputable def scal : K →+* Q K := (mk K).comp (algebraMap K (Module.End K (V K)))

theorem scal_injective : Function.Injective (scal (K := K)) := (scal (K := K)).injective

instance [CharZero K] : CharZero (Q K) :=
  (RingHom.charZero_iff (ϕ := scal (K := K)) scal_injective).mp inferInstance

theorem scal_comm (c : K) (x : Q K) : scal c * x = x * scal c := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  rw [scal, RingHom.comp_apply, ← map_mul, ← map_mul, Algebra.commutes]

/-! ### Not IBN -/

/-- `V ≅ V × V`. -/
noncomputable def splitEquiv : V K ≃ₗ[K] V K × V K :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp K)

/-- `Q K ≅ (Q K)²` as left modules, as four elements. -/
theorem exists_split_Q : ∃ a₁ a₂ b₁ b₂ : Q K, b₁ * a₁ = 1 ∧ b₁ * a₂ = 0 ∧ b₂ * a₁ = 0 ∧
    b₂ * a₂ = 1 ∧ a₁ * b₁ + a₂ * b₂ = 1 := by
  let e := splitEquiv (K := K)
  let ι₁ : Module.End K (V K) := e.symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  let ι₂ : Module.End K (V K) := e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _
  let π₁ : Module.End K (V K) := LinearMap.fst K _ _ ∘ₗ e.toLinearMap
  let π₂ : Module.End K (V K) := LinearMap.snd K _ _ ∘ₗ e.toLinearMap
  refine ⟨mk K ι₁, mk K ι₂, mk K π₁, mk K π₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, ← map_one (mk K)]; congr 1; refine LinearMap.ext fun v => ?_
    simp [ι₁, π₁, mul_apply_eq_comp]
  · rw [← map_mul, ← map_zero (mk K)]; congr 1; refine LinearMap.ext fun v => ?_
    simp [ι₂, π₁, mul_apply_eq_comp]
  · rw [← map_mul, ← map_zero (mk K)]; congr 1; refine LinearMap.ext fun v => ?_
    simp [ι₁, π₂, mul_apply_eq_comp]
  · rw [← map_mul, ← map_one (mk K)]; congr 1; refine LinearMap.ext fun v => ?_
    simp [ι₂, π₂, mul_apply_eq_comp]
  · rw [← map_mul, ← map_mul, ← map_add, ← map_one (mk K)]
    congr 1
    refine LinearMap.ext fun v => ?_
    change e.symm ((e v).1, 0) + e.symm (0, (e v).2) = v
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- Four split elements of a ring pushed along a ring hom kill IBN of the target. -/
theorem not_invariantBasisNumber_of_hom {T : Type*} [Ring T] (φ : Q K →+* T) :
    ¬ InvariantBasisNumber T := by
  obtain ⟨a₁, a₂, b₁, b₂, h₁, h₂, h₃, h₄, h₅⟩ := exists_split_Q (K := K)
  refine not_invariantBasisNumber_of_split (a₁ := φ a₁) (a₂ := φ a₂) (b₁ := φ b₁) (b₂ := φ b₂)
    ?_ ?_ ?_ ?_ ?_
  · rw [← map_mul, h₁, map_one]
  · rw [← map_mul, h₂, map_zero]
  · rw [← map_mul, h₃, map_zero]
  · rw [← map_mul, h₄, map_one]
  · rw [← map_mul, ← map_mul, ← map_add, h₅, map_one]

/-! ### The derivation `[D, ·]` -/

variable (δ : RingDerivation K)

/-- `δ` on the coordinates of `V`. -/
noncomputable def D (v : V K) : V K := Finsupp.mapRange δ δ.map_zero v

theorem D_apply (v : V K) (i : ℕ) : D δ v i = δ (v i) := rfl

theorem D_add (v w : V K) : D δ (v + w) = D δ v + D δ w := by
  ext i; simp [D_apply]

theorem D_smul (c : K) (v : V K) : D δ (c • v) = δ c • v + c • D δ v := by
  ext i; simp [D_apply, δ.leibniz]

theorem D_sub (v w : V K) : D δ (v - w) = D δ v - D δ w := by
  ext i; simp only [D_apply, Finsupp.coe_sub, Pi.sub_apply]
  rw [eq_sub_iff_add_eq, ← δ.map_add, sub_add_cancel]

/-- `[D, f] = D f − f D`, a `K`-linear map. -/
noncomputable def comm (f : Module.End K (V K)) : Module.End K (V K) where
  toFun v := D δ (f v) - f (D δ v)
  map_add' v w := by simp only [map_add, D_add]; abel
  map_smul' c v := by
    simp only [map_smul, D_smul, map_add, RingHom.id_apply, smul_sub]
    abel

theorem comm_apply (f : Module.End K (V K)) (v : V K) : comm δ f v = D δ (f v) - f (D δ v) := rfl

theorem comm_add (f g : Module.End K (V K)) : comm δ (f + g) = comm δ f + comm δ g := by
  refine LinearMap.ext fun v => ?_
  change D δ (f v + g v) - (f (D δ v) + g (D δ v))
    = (D δ (f v) - f (D δ v)) + (D δ (g v) - g (D δ v))
  rw [D_add]
  abel

theorem comm_mul (f g : Module.End K (V K)) : comm δ (f * g) = comm δ f * g + f * comm δ g := by
  refine LinearMap.ext fun v => ?_
  change D δ (f (g v)) - f (g (D δ v))
    = (D δ (f (g v)) - f (D δ (g v))) + f (D δ (g v) - g (D δ v))
  rw [map_sub]
  abel

/-- `D` maps `span s` into `span (s ∪ D s)`. -/
theorem D_mem_span (s : Set (V K)) {v : V K} (hv : v ∈ Submodule.span K s) :
    D δ v ∈ Submodule.span K (s ∪ D δ '' s) := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩)
  | zero =>
    rw [show D δ 0 = 0 from by ext i; simp [D_apply]]
    exact zero_mem _
  | add x y _ _ hx hy => rw [D_add]; exact add_mem hx hy
  | smul c x hx' hx =>
    rw [D_smul]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.span_mono Set.subset_union_left hx'))
      (Submodule.smul_mem _ _ hx)

theorem comm_mem {f : Module.End K (V K)} (hf : f ∈ S K) : comm δ f ∈ S K := by
  classical
  obtain ⟨s, hs⟩ := mem_finiteRankIdeal.mp hf
  refine mem_finiteRankIdeal.mpr (Submodule.FG.of_le
    (Submodule.fg_span (s ∪ s.image (D δ)).finite_toSet) ?_)
  rintro _ ⟨v, rfl⟩
  rw [comm_apply, Finset.coe_union, Finset.coe_image]
  refine sub_mem ?_ ?_
  · exact D_mem_span δ _ (hs ▸ LinearMap.mem_range_self f v)
  · exact Submodule.span_mono Set.subset_union_left (hs ▸ LinearMap.mem_range_self f (D δ v))

theorem comm_sub (f g : Module.End K (V K)) : comm δ (f - g) = comm δ f - comm δ g := by
  refine LinearMap.ext fun v => ?_
  simp only [comm_apply, LinearMap.sub_apply, D_sub]
  abel

/-- A chosen lift `Q K → End_K(V)`. -/
noncomputable def out (x : Q K) : Module.End K (V K) := Function.surjInv mk_surjective x

theorem mk_out (x : Q K) : mk K (out x) = x := Function.surjInv_eq mk_surjective x

/-- `[D, ·]` on `Q K`, as a function. -/
noncomputable def derivFun (x : Q K) : Q K := mk K (comm δ (out x))

theorem derivFun_mk (f : Module.End K (V K)) : derivFun δ (mk K f) = mk K (comm δ f) := by
  rw [derivFun, mk_eq_mk_iff, ← comm_sub]
  exact comm_mem δ (mk_eq_mk_iff.mp (mk_out _))

/-- `[D, ·]` on `Q K`. -/
noncomputable def derivQ : RingDerivation (Q K) where
  toFun := derivFun δ
  map_add' x y := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    obtain ⟨g, rfl⟩ := mk_surjective y
    rw [← map_add, derivFun_mk, derivFun_mk, derivFun_mk, comm_add, map_add]
  leibniz' x y := by
    obtain ⟨f, rfl⟩ := mk_surjective x
    obtain ⟨g, rfl⟩ := mk_surjective y
    rw [← map_mul, derivFun_mk, derivFun_mk, derivFun_mk, comm_mul, map_add, map_mul, map_mul]

theorem derivQ_mk (f : Module.End K (V K)) : derivQ δ (mk K f) = mk K (comm δ f) :=
  derivFun_mk δ f

theorem derivQ_scal (c : K) : derivQ δ (scal c) = scal (δ c) := by
  rw [scal, RingHom.comp_apply, derivQ_mk, RingHom.comp_apply]
  congr 1
  refine LinearMap.ext fun v => ?_
  rw [comm_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
    Module.algebraMap_end_apply, D_smul, add_sub_cancel_right]

/-- `[D, ·]` is not inner as soon as `δ ≠ 0`: it moves a central scalar. -/
theorem not_isInner_derivQ {c : K} (hc : δ c ≠ 0) : ¬ (derivQ δ).IsInner := by
  rintro ⟨e, he⟩
  have h := he (scal c)
  rw [derivQ_scal, scal_comm c e, sub_self] at h
  exact hc (scal_injective (h.trans (map_zero _).symm))

end EFRQ

end DartLean
