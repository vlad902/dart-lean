module

public import DartLean.Slop.Rings.R_172.Def
public import DartLean.RingProperties.P_44.Def
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

universe u

namespace DartLean

open Cardinal

/-! # `RING_000172` has invariant basis number

DaRT records `PROP_000044` (IBN) **True** (`input`) for `R = End(eS ⊕ S)`, `S = R_171 =
k⟨e, x₀, x₁, y₀, y₁ ∣ e² = e, yᵢxⱼ = δᵢⱼ, x₀y₀ + x₁y₁ = 1⟩`, citing Lam, *Exercises in Modules and
Rings* (2007), Ex. 18.11.  Lam's solution uses Bergman's theorem that the monoid of f.g.
projectives of `S` is *presented* by `⟨I, p, q ∣ p + q = I = I + I⟩` (G. M. Bergman, *Coproducts and
some universal ring constructions*, Trans. Amer. Math. Soc. 200 (1974) 33–88, Thm. 6.2), only to
get an additive invariant `φ` of f.g. projectives with `φ[S] = 0`, `φ[eS] = 1`.

We construct such an invariant directly, as a **relative (Fredholm-type) index**, avoiding
Bergman's coproduct theorem entirely.

* Two representations `ρ₁, ρ₂ : S → End_k(V)`, `V = k^(ℕ)`, agree on the Leavitt generators
  `xᵢ, yᵢ` (the standard `V ≅ V ⊕ V`) and differ only on `e`: `ρ₁(e)` is the rank-one idempotent
  onto `δ₀`, `ρ₂(e) = 0`.  Hence `ρ₁(s) - ρ₂(s)` has finite rank for *every* `s ∈ S`
  (`finDiff_rho`; the finite-rank maps form an ideal).
* An iso `Tⁿ ≅ Tᵐ` of left `T = End(eS ⊕ S)`-modules gives matrices `A`, `B` over `T` with
  `AB = 1`, `BA = 1` (`matOf_mul_matOf_symm`); writing each entry as a `2 × 2` matrix over `S`
  (`coef`, multiplicative with `coef 1 = diag(e, 1)`) gives `S`-matrices `Ã B̃ = diag(e,1)^{⊕n}`,
  `B̃ Ã = diag(e,1)^{⊕m}`.  Applying `ρᵢ` entrywise gives operators `Aᵢ, Bᵢ` between
  `V^{2m}` and `V^{2n}` with `AᵢBᵢ = Fᵢ`, `BᵢAᵢ = Gᵢ`, and `A₁ - A₂` of finite rank.
* `F₁ - F₂` projects onto `n` copies of `kδ₀`, so has rank `n`; likewise `G₁ - G₂` has rank `m`.
  The pure linear-algebra lemma `rank_range_sub_eq` shows these ranks agree: it is the invariance
  of the index of a pair of injections under finite-rank perturbation
  (`rank_range_eq_of_finiteRank`), proved by cardinal cancellation with no Fredholm theory.

This works over **every** field `k` (the index is `ℤ`-valued, unlike a Hattori–Stallings trace,
which only gives `n ≡ m (mod char k)`). -/

namespace R_172.P44
variable {k : Type u} [Field k]

/-- `rank(coker)` bookkeeping for `rank_range_eq_of_finiteRank`. -/
theorem rank_aux {X Z P : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
    [AddCommGroup P] [Module k P] (f : X →ₗ[k] Z) (p : Z →ₗ[k] P) (X₀ : Submodule k X)
    (hker : LinearMap.ker f ≤ X₀) (hp : LinearMap.ker p = LinearMap.range f) :
    Module.rank k (LinearMap.range p) + Module.rank k (X ⧸ X₀) =
      Module.rank k (Z ⧸ X₀.map f) := by
  have hle : X₀.map f ≤ LinearMap.ker p := hp ▸ LinearMap.map_le_range
  rw [← LinearMap.rank_range_add_rank_ker ((X₀.map f).liftQ p hle), Submodule.range_liftQ,
    Submodule.ker_liftQ, hp, ← LinearMap.range_comp]
  congr 1
  have hk : LinearMap.ker ((X₀.map f).mkQ ∘ₗ f) = X₀ := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_map]
    constructor
    · rintro ⟨x₀, hx₀, h⟩
      have h1 : x - x₀ ∈ LinearMap.ker f := by simp [h]
      simpa using X₀.add_mem (hker h1) hx₀
    · intro hx; exact ⟨x, hx, rfl⟩
  exact ((LinearMap.quotKerEquivRange _).symm.trans (Submodule.quotEquivOfEq _ _ hk)).rank_eq.symm

/-- Two maps `X → Z` with the same kernel and finite-rank difference have cokernels of the same
rank (cokernels presented as `range p`, `range q` with `ker p = range G`, `ker q = range F`). -/
theorem rank_range_eq_of_finiteRank {X Z P Q : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup Z] [Module k Z] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    (F G : X →ₗ[k] Z) (p : Z →ₗ[k] P) (q : Z →ₗ[k] Q)
    (hFG : LinearMap.ker F = LinearMap.ker G) (hp : LinearMap.ker p = LinearMap.range G)
    (hq : LinearMap.ker q = LinearMap.range F) (hr : (F - G).rank < ℵ₀) :
    Module.rank k (LinearMap.range p) = Module.rank k (LinearMap.range q) := by
  set X₀ := LinearMap.ker (F - G)
  have hmap : X₀.map F = X₀.map G := by
    have h : ∀ x ∈ X₀, F x = G x := fun x hx => by
      simpa [X₀, sub_eq_zero] using hx
    ext z
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (h x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, h x hx⟩
  have hF : LinearMap.ker F ≤ X₀ := fun x hx => by
    have hG : x ∈ LinearMap.ker G := hFG ▸ hx
    simp only [LinearMap.mem_ker] at hx hG
    simp [X₀, hx, hG]
  have hG : LinearMap.ker G ≤ X₀ := hFG ▸ hF
  have h1 := rank_aux G p X₀ hG hp
  have h2 := rank_aux F q X₀ hF hq
  rw [hmap] at h2
  have hX : Module.rank k (X ⧸ X₀) < ℵ₀ := by
    rw [(LinearMap.quotKerEquivRange (F - G)).rank_eq]; exact hr
  exact (Cardinal.add_right_inj_of_lt_aleph0 hX).1 (h1.trans h2.symm)

/-- The relative index of the nested idempotent pairs `F₂ ≤ F₁` and `G₂ ≤ G₁` agrees whenever
they are Murray–von Neumann equivalent through pairs `Aᵢ, Bᵢ` with `A₁ - A₂` of finite rank. -/
theorem rank_range_sub_eq {Y Y' : Type u} [AddCommGroup Y] [Module k Y] [AddCommGroup Y']
    [Module k Y'] (A₁ A₂ : Y' →ₗ[k] Y) (B₁ B₂ : Y →ₗ[k] Y') (F₁ F₂ : Y →ₗ[k] Y)
    (G₁ G₂ : Y' →ₗ[k] Y')
    (hAB₁ : A₁ ∘ₗ B₁ = F₁) (hBA₁ : B₁ ∘ₗ A₁ = G₁) (hAB₂ : A₂ ∘ₗ B₂ = F₂) (hBA₂ : B₂ ∘ₗ A₂ = G₂)
    (hFA₁ : F₁ ∘ₗ A₁ = A₁) (hFA₂ : F₂ ∘ₗ A₂ = A₂) (hGB₁ : G₁ ∘ₗ B₁ = B₁)
    (hGB₂ : G₂ ∘ₗ B₂ = B₂) (hF₁₂ : F₁ ∘ₗ F₂ = F₂) (hF₂₁ : F₂ ∘ₗ F₁ = F₂)
    (hG₁₂ : G₁ ∘ₗ G₂ = G₂) (hG₂₁ : G₂ ∘ₗ G₁ = G₂) (hr : (A₁ - A₂).rank < ℵ₀) :
    Module.rank k (LinearMap.range (F₁ - F₂)) = Module.rank k (LinearMap.range (G₁ - G₂)) := by
  -- pointwise forms
  have eAB₁ : ∀ y, A₁ (B₁ y) = F₁ y := fun y => by rw [← hAB₁]; rfl
  have eBA₁ : ∀ y, B₁ (A₁ y) = G₁ y := fun y => by rw [← hBA₁]; rfl
  have eAB₂ : ∀ y, A₂ (B₂ y) = F₂ y := fun y => by rw [← hAB₂]; rfl
  have eBA₂ : ∀ y, B₂ (A₂ y) = G₂ y := fun y => by rw [← hBA₂]; rfl
  have eFA₁ : ∀ y, F₁ (A₁ y) = A₁ y := fun y => by rw [← LinearMap.comp_apply, hFA₁]
  have eFA₂ : ∀ y, F₂ (A₂ y) = A₂ y := fun y => by rw [← LinearMap.comp_apply, hFA₂]
  have eGB₁ : ∀ y, G₁ (B₁ y) = B₁ y := fun y => by rw [← LinearMap.comp_apply, hGB₁]
  have eGB₂ : ∀ y, G₂ (B₂ y) = B₂ y := fun y => by rw [← LinearMap.comp_apply, hGB₂]
  have eF₁₂ : ∀ y, F₁ (F₂ y) = F₂ y := fun y => by rw [← LinearMap.comp_apply, hF₁₂]
  have eF₂₁ : ∀ y, F₂ (F₁ y) = F₂ y := fun y => by rw [← LinearMap.comp_apply, hF₂₁]
  have eG₁₂ : ∀ y, G₁ (G₂ y) = G₂ y := fun y => by rw [← LinearMap.comp_apply, hG₁₂]
  have eG₂₁ : ∀ y, G₂ (G₁ y) = G₂ y := fun y => by rw [← LinearMap.comp_apply, hG₂₁]
  have eF₁₁ : ∀ y, F₁ (F₁ y) = F₁ y := fun y => by
    calc F₁ (F₁ y) = F₁ (A₁ (B₁ y)) := by rw [eAB₁]
      _ = F₁ y := by rw [eFA₁, eAB₁]
  have eG₁₁ : ∀ y, G₁ (G₁ y) = G₁ y := fun y => by
    calc G₁ (G₁ y) = G₁ (B₁ (A₁ y)) := by rw [eBA₁]
      _ = G₁ y := by rw [eGB₁, eBA₁]
  have eG₂₂ : ∀ y, G₂ (G₂ y) = G₂ y := fun y => by
    calc G₂ (G₂ y) = G₂ (B₂ (A₂ y)) := by rw [eBA₂]
      _ = G₂ y := by rw [eGB₂, eBA₂]
  set Z := LinearMap.range F₁
  have memZ : ∀ z ∈ Z, F₁ z = z := by
    rintro _ ⟨y, rfl⟩; exact eF₁₁ y
  have memF : ∀ y, (A₁ ∘ₗ G₂) y ∈ Z := fun y => by
    rw [LinearMap.comp_apply]; exact ⟨A₁ (G₂ y), eFA₁ _⟩
  have memG : ∀ y, (A₂ ∘ₗ G₂) y ∈ Z := fun y => by
    rw [LinearMap.comp_apply]; exact ⟨F₂ (A₂ (G₂ y)), by rw [eF₁₂, eFA₂]⟩
  let F' : Y' →ₗ[k] Z := LinearMap.codRestrict Z (A₁ ∘ₗ G₂) memF
  let G' : Y' →ₗ[k] Z := LinearMap.codRestrict Z (A₂ ∘ₗ G₂) memG
  have cF : ∀ y, (F' y : Y) = A₁ (G₂ y) := fun y => rfl
  have cG : ∀ y, (G' y : Y) = A₂ (G₂ y) := fun y => rfl
  let p : Z →ₗ[k] Y := (F₁ - F₂) ∘ₗ Z.subtype
  let q : Z →ₗ[k] Y' := (G₁ - G₂) ∘ₗ B₁ ∘ₗ Z.subtype
  have hkerF : LinearMap.ker F' = LinearMap.ker G₂ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.coe_inj, cF, Submodule.coe_zero]
    constructor
    · intro h; rw [← eG₁₂, ← eBA₁, h, map_zero]
    · intro h; rw [h, map_zero]
  have hkerG : LinearMap.ker G' = LinearMap.ker G₂ := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.coe_inj, cG, Submodule.coe_zero]
    constructor
    · intro h; rw [← eG₂₂, ← eBA₂, h, map_zero]
    · intro h; rw [h, map_zero]
  have hp : LinearMap.ker p = LinearMap.range G' := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, p, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.sub_apply, sub_eq_zero, LinearMap.mem_range, Subtype.ext_iff, cG]
    rw [memZ z hz]
    constructor
    · intro h; exact ⟨B₂ z, by rw [eGB₂, eAB₂, ← h]⟩
    · rintro ⟨y, rfl⟩; rw [eFA₂]
  have hq : LinearMap.ker q = LinearMap.range F' := by
    ext ⟨z, hz⟩
    simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.sub_apply, sub_eq_zero, LinearMap.mem_range, Subtype.ext_iff, cF]
    rw [eGB₁]
    constructor
    · intro h; exact ⟨B₁ z, by rw [← h, eAB₁, memZ z hz]⟩
    · rintro ⟨y, rfl⟩; rw [eBA₁, eG₁₂, eG₂₂]
  have hr' : (F' - G').rank < ℵ₀ := by
    have hinj : Function.Injective Z.subtype := Subtype.val_injective
    have h1 : (Z.subtype ∘ₗ (F' - G')).rank = (F' - G').rank := by
      rw [LinearMap.rank, LinearMap.rank, LinearMap.range_comp]
      exact (Submodule.equivMapOfInjective _ hinj _).rank_eq.symm
    have h2 : Z.subtype ∘ₗ (F' - G') = (A₁ - A₂) ∘ₗ G₂ := by
      ext y; simp [cF, cG]
    rw [← h1, h2]
    exact (LinearMap.rank_comp_le_left _ _).trans_lt hr
  have key := rank_range_eq_of_finiteRank F' G' p q (hkerF.trans hkerG.symm) hp hq hr'
  have hrp : LinearMap.range p = LinearMap.range (F₁ - F₂) := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨y, rfl⟩
      refine ⟨⟨F₁ y, y, rfl⟩, ?_⟩
      simp [p, eF₁₁, eF₂₁]
  have hrq : LinearMap.range q = LinearMap.range (G₁ - G₂) := by
    apply le_antisymm
    · exact (LinearMap.range_comp_le_range _ _)
    · rintro _ ⟨y, rfl⟩
      refine ⟨⟨A₁ y, ⟨A₁ y, eFA₁ y⟩⟩, ?_⟩
      simp [q, eBA₁, eG₁₁, eG₂₁]
  rw [← hrp, ← hrq, key]


open R_171

section Rep

variable (prm : R_171.Param.{u})

/-- The generator images for the representation with `e ↦ E`. -/
noncomputable def genWith (E : Module.End (K prm) (V prm)) : Gen → Module.End (K prm) (V prm)
  | .e => E
  | .x i => rx prm i
  | .y i => ry prm i

/-- The representation of `R_171` on `k^(ℕ)` with the standard `xᵢ, yᵢ` and `e ↦ E`. -/
noncomputable def repWith (E : Module.End (K prm) (V prm)) (hE : E * E = E) :
    R_171 prm →ₐ[K prm] Module.End (K prm) (V prm) :=
  RingQuot.liftAlgHom (K prm) ⟨FreeAlgebra.lift (K prm) (genWith prm E), by
    rintro _ _ h
    cases h with
    | e_sq => simp [g, genWith, hE]
    | y_x_same i => simpa [g, genWith] using ry_mul_rx prm i i
    | y_x_diff i j hij => simpa [g, genWith, hij] using ry_mul_rx prm i j
    | x_y_sum => simpa [g, genWith] using rx_mul_ry_add prm⟩

theorem repWith_mk (E : Module.End (K prm) (V prm)) (hE : E * E = E) (a : Free prm) :
    repWith prm E hE (R_171.mk prm a) = FreeAlgebra.lift (K prm) (genWith prm E) a := by
  rw [repWith, R_171.mk, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem repWith_e (E : Module.End (K prm) (V prm)) (hE : E * E = E) :
    repWith prm E hE (R_171.e prm) = E := by
  rw [R_171.e, repWith_mk]; simp [g, genWith]

/-- The representation with `e ↦ re` (a rank-one idempotent). -/
noncomputable abbrev rho₁ := repWith prm (re prm) (re_mul_re prm)

/-- The representation with `e ↦ 0`. -/
noncomputable abbrev rho₂ := repWith prm 0 (by simp)

end Rep

section FinDiff

/-- `f` and `g` differ by a finite-rank map (stated pointwise). -/
def FinDiff {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (f g : X →ₗ[k] Y) : Prop :=
  ∃ U : Submodule k Y, FiniteDimensional k U ∧ ∀ x, f x - g x ∈ U

variable {X Y W : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup W] [Module k W]

theorem finDiff_refl (f : X →ₗ[k] Y) : FinDiff f f :=
  ⟨⊥, inferInstance, fun x => by simp⟩

theorem finDiff_add {f₁ g₁ f₂ g₂ : X →ₗ[k] Y} (h₁ : FinDiff f₁ g₁) (h₂ : FinDiff f₂ g₂) :
    FinDiff (f₁ + f₂) (g₁ + g₂) := by
  obtain ⟨U₁, _, hU₁⟩ := h₁
  obtain ⟨U₂, _, hU₂⟩ := h₂
  refine ⟨U₁ ⊔ U₂, inferInstance, fun x => ?_⟩
  have : (f₁ + f₂) x - (g₁ + g₂) x = (f₁ x - g₁ x) + (f₂ x - g₂ x) := by
    simp only [LinearMap.add_apply]; abel
  rw [this]
  exact Submodule.add_mem_sup (hU₁ x) (hU₂ x)

theorem finDiff_comp {a₁ a₂ : Y →ₗ[k] W} {b₁ b₂ : X →ₗ[k] Y} (ha : FinDiff a₁ a₂)
    (hb : FinDiff b₁ b₂) : FinDiff (a₁ ∘ₗ b₁) (a₂ ∘ₗ b₂) := by
  obtain ⟨Ua, _, hUa⟩ := ha
  obtain ⟨Ub, _, hUb⟩ := hb
  refine ⟨Ub.map a₁ ⊔ Ua, inferInstance, fun x => ?_⟩
  have : (a₁ ∘ₗ b₁) x - (a₂ ∘ₗ b₂) x = a₁ (b₁ x - b₂ x) + (a₁ (b₂ x) - a₂ (b₂ x)) := by
    simp only [LinearMap.comp_apply, map_sub]; abel
  rw [this]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (hUb x)) (hUa _)

theorem finDiff_sum {η : Type*} (s : Finset η) {f g : η → X →ₗ[k] Y}
    (h : ∀ i, FinDiff (f i) (g i)) : FinDiff (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finDiff_refl (0 : X →ₗ[k] Y)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact finDiff_add (h a) ih

theorem rank_sub_lt_of_finDiff {f g : X →ₗ[k] Y} (h : FinDiff f g) : (f - g).rank < ℵ₀ := by
  obtain ⟨U, _, hU⟩ := h
  refine (Submodule.rank_mono ?_).trans_lt (Module.rank_lt_aleph0 k U)
  rintro _ ⟨x, rfl⟩
  exact hU x

end FinDiff

section Rep2

variable (prm : R_171.Param.{u})

theorem finDiff_rho (s : R_171 prm) : FinDiff (rho₁ prm s) (rho₂ prm s) := by
  obtain ⟨a, rfl⟩ := R_171.mk_surjective prm s
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    have h : rho₁ prm (R_171.mk prm (algebraMap (K prm) (Free prm) r)) =
        rho₂ prm (R_171.mk prm (algebraMap (K prm) (Free prm) r)) := by
      simp only [AlgHom.commutes]
    rw [h]; exact finDiff_refl _
  | grade1 t =>
    rw [repWith_mk, repWith_mk]
    cases t with
    | e =>
      refine ⟨LinearMap.range (Finsupp.lsingle (R := K prm) (M := K prm) 0), inferInstance,
        fun v => ⟨v 0, ?_⟩⟩
      simp [genWith, re]
    | x i => simp only [FreeAlgebra.lift_ι_apply, genWith]; exact finDiff_refl _
    | y i => simp only [FreeAlgebra.lift_ι_apply, genWith]; exact finDiff_refl _
  | mul a b ha hb =>
    rw [map_mul (R_171.mk prm), map_mul, map_mul]
    exact finDiff_comp ha hb
  | add a b ha hb =>
    rw [map_add (R_171.mk prm), map_add, map_add]
    exact finDiff_add ha hb

end Rep2

section Ops

variable {prm : R_172.Param.{u}}

/-- A matrix over `R_171`, acting through `ρ` on columns of vectors in `V`. -/
noncomputable def L (ρ : R_171 prm →ₐ[K prm] Module.End (K prm) (V prm)) {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] (N : Matrix ι κ (R_171 prm)) :
    (κ → V prm) →ₗ[K prm] (ι → V prm) :=
  ∑ r, ∑ c, LinearMap.single (K prm) (fun _ => V prm) r ∘ₗ (ρ (N r c) ∘ₗ LinearMap.proj c)

variable (ρ : R_171 prm →ₐ[K prm] Module.End (K prm) (V prm)) {ι κ μ : Type}
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]

theorem L_apply (N : Matrix ι κ (R_171 prm)) (w : κ → V prm) (r : ι) :
    L ρ N w r = ∑ c, ρ (N r c) (w c) := by
  simp [L, Finset.sum_apply, Pi.single_apply]

theorem L_mul [DecidableEq κ] (N : Matrix ι κ (R_171 prm)) (N' : Matrix κ μ (R_171 prm)) :
    L ρ (N * N') = L ρ N ∘ₗ L ρ N' := by
  refine LinearMap.ext fun w => funext fun r => ?_
  simp only [L_apply, Matrix.mul_apply, map_sum, map_mul, LinearMap.coe_sum, Finset.sum_apply,
    mul_apply_eq_comp, LinearMap.coe_comp, Function.comp_apply]
  exact Finset.sum_comm

theorem L_diagonal [DecidableEq κ] (D : κ → R_171 prm) (w : κ → V prm) (r : κ) :
    L ρ (Matrix.diagonal D) w r = ρ (D r) (w r) := by
  simp [L_apply, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem finDiff_L (N : Matrix ι κ (R_171 prm)) : FinDiff (L (rho₁ prm) N) (L (rho₂ prm) N) :=
  finDiff_sum _ fun _ => finDiff_sum _ fun _ =>
    finDiff_comp (finDiff_refl _) (finDiff_comp (finDiff_rho prm _) (finDiff_refl _))

end Ops


section TSide

variable (prm : R_171.Param.{u})

/-- The underlying type of `R_172 prm`. -/
abbrev En := Module.End (R_171 prm)ᵐᵒᵖ (R_172.M prm × R_171 prm)

/-- The generators `(e, 0)` and `(0, 1)` of `eS ⊕ S`. -/
noncomputable def gen : Fin 2 → R_172.M prm × R_171 prm :=
  ![(⟨R_171.e prm, R_172.e_mem_M prm⟩, 0), (0, 1)]

/-- The two coordinates of an element of `eS ⊕ S`, as elements of `S`. -/
def cmp (i : Fin 2) (x : R_172.M prm × R_171 prm) : R_171 prm := ![(x.1 : R_171 prm), x.2] i

/-- The diagonal of the identity: `diag(e, 1)`. -/
noncomputable def dvec : Fin 2 → R_171 prm := ![R_171.e prm, 1]

variable {prm}

theorem cmp_add (i : Fin 2) (x y : R_172.M prm × R_171 prm) :
    cmp prm i (x + y) = cmp prm i x + cmp prm i y := by
  fin_cases i <;> simp [cmp]

theorem cmp_smul (i : Fin 2) (s : R_171 prm) (x : R_172.M prm × R_171 prm) :
    cmp prm i (MulOpposite.op s • x) = cmp prm i x * s := by
  fin_cases i <;> simp [cmp]

theorem decomp (x : R_172.M prm × R_171 prm) :
    x = MulOpposite.op (cmp prm 0 x) • gen prm 0 + MulOpposite.op (cmp prm 1 x) • gen prm 1 := by
  obtain ⟨s, hs⟩ := (R_172.mem_M prm).1 x.1.property
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp [cmp, gen, hs, ← mul_assoc, R_171.e_mul_e]
  · simp [cmp, gen]

theorem cmp_apply (τ : En prm) (i : Fin 2) (x : R_172.M prm × R_171 prm) :
    cmp prm i (τ x) = ∑ b, cmp prm i (τ (gen prm b)) * cmp prm b x := by
  conv_lhs => rw [decomp x]
  rw [map_add, map_smul, map_smul, cmp_add, cmp_smul, cmp_smul, Fin.sum_univ_two]

/-- The `2 × 2` matrix over `S` of an endomorphism of `eS ⊕ S`. -/
noncomputable def coef : En prm →+ Matrix (Fin 2) (Fin 2) (R_171 prm) where
  toFun τ := Matrix.of fun i j => cmp prm i (τ (gen prm j))
  map_zero' := by ext i j; fin_cases i <;> simp [cmp]
  map_add' τ σ := by ext i j; simp [cmp_add]

theorem coef_apply (τ : En prm) (i j : Fin 2) : coef τ i j = cmp prm i (τ (gen prm j)) := rfl

theorem coef_mul (τ σ : En prm) : coef (τ * σ) = coef τ * coef σ := by
  ext i j
  simp only [coef_apply, mul_apply_eq_comp, Matrix.mul_apply]
  exact cmp_apply τ i _

theorem coef_one : coef (1 : En prm) = Matrix.diagonal (dvec prm) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coef_apply, cmp, gen, dvec]

/-- A matrix over `End(eS ⊕ S)`, blown up to a matrix over `S`. -/
noncomputable def coefMat {n m : ℕ} (A : Matrix (Fin n) (Fin m) (En prm)) :
    Matrix (Fin n × Fin 2) (Fin m × Fin 2) (R_171 prm) :=
  Matrix.of fun r c => coef (A r.1 c.1) r.2 c.2

theorem coefMat_mul {n m l : ℕ} (A : Matrix (Fin n) (Fin m) (En prm))
    (B : Matrix (Fin m) (Fin l) (En prm)) : coefMat (A * B) = coefMat A * coefMat B := by
  ext r c
  simp only [coefMat, Matrix.of_apply, Matrix.mul_apply, map_sum, coef_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem coefMat_one {n : ℕ} :
    coefMat (1 : Matrix (Fin n) (Fin n) (En prm)) = Matrix.diagonal fun r => dvec prm r.2 := by
  ext r c
  simp only [coefMat, Matrix.of_apply, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases h1 : r.1 = c.1
  · by_cases h2 : r.2 = c.2
    · have : r = c := Prod.ext h1 h2
      simp [this, coef_one]
    · have : r ≠ c := fun h => h2 (h ▸ rfl)
      simp [h1, h2, this, coef_one]
  · have : r ≠ c := fun h => h1 (h ▸ rfl)
    simp [h1, this]

theorem L_one_apply (ρ : R_171 prm →ₐ[K prm] Module.End (K prm) (V prm)) {n : ℕ}
    (w : Fin n × Fin 2 → V prm) (r : Fin n × Fin 2) :
    L ρ (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) w r = ρ (dvec prm r.2) (w r) := by
  rw [coefMat_one, L_diagonal]

theorem rho₁_e : rho₁ prm (R_171.e prm) = re prm := repWith_e prm _ _
theorem rho₂_e : rho₂ prm (R_171.e prm) = 0 := repWith_e prm _ _

theorem one₁₂ {n : ℕ} : L (rho₁ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) ∘ₗ
    L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) =
      L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) := by
  refine LinearMap.ext fun w => funext fun r => ?_
  obtain ⟨a, i⟩ := r
  fin_cases i <;> simp [L_one_apply, dvec, rho₁_e, rho₂_e]

theorem one₂₁ {n : ℕ} : L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) ∘ₗ
    L (rho₁ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) =
      L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) := by
  refine LinearMap.ext fun w => funext fun r => ?_
  obtain ⟨a, i⟩ := r
  fin_cases i <;> simp [L_one_apply, dvec, rho₁_e, rho₂_e]

variable (prm) in
/-- `kⁿ` into the `e`-slots, along `δ₀`. -/
noncomputable def iota (n : ℕ) : (Fin n → K prm) →ₗ[K prm] (Fin n × Fin 2 → V prm) :=
  LinearMap.pi fun r => if r.2 = 0 then Finsupp.lsingle 0 ∘ₗ LinearMap.proj r.1 else 0

variable (prm) in
/-- The `δ₀`-coefficients of the `e`-slots. -/
noncomputable def proj0 (n : ℕ) : (Fin n × Fin 2 → V prm) →ₗ[K prm] (Fin n → K prm) :=
  LinearMap.pi fun a => FunLike.evalLinearMap (K prm) (V prm) 0 ∘ₗ LinearMap.proj (a, 0)

theorem proj0_iota {n : ℕ} (c : Fin n → K prm) : proj0 prm n (iota prm n c) = c := by
  funext a; simp [proj0, iota]

theorem one_sub_eq {n : ℕ} (w : Fin n × Fin 2 → V prm) :
    L (rho₁ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) w -
      L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))) w =
      iota prm n (proj0 prm n w) := by
  funext r
  obtain ⟨a, i⟩ := r
  fin_cases i <;> simp [L_one_apply, dvec, rho₁_e, rho₂_e, iota, proj0, re]

end TSide

theorem rank_range_sub_of_factor {Y P : Type u} [AddCommGroup Y] [Module k Y] [AddCommGroup P]
    [Module k P] (F₁ F₂ : Y →ₗ[k] Y) (ι : P →ₗ[k] Y) (π : Y →ₗ[k] P)
    (h : ∀ y, F₁ y - F₂ y = ι (π y)) (hπι : ∀ p, π (ι p) = p) :
    Module.rank k (LinearMap.range (F₁ - F₂)) = Module.rank k P := by
  have e : F₁ - F₂ = ι ∘ₗ π := LinearMap.ext h
  have hπ : LinearMap.range π = ⊤ := eq_top_iff.2 fun p _ => ⟨ι p, hπι p⟩
  have hι : Function.Injective ι := fun a b hab => by
    simpa [hπι] using congrArg π hab
  rw [e, LinearMap.range_comp_of_range_eq_top _ hπ, rank_range_of_injective _ hι]

/-- Matrix of a linear map `Rⁿ → Rᵐ` (row convention). -/
def matOf {R : Type*} [Semiring R] {n m : ℕ} (Φ : (Fin n → R) ≃ₗ[R] (Fin m → R)) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun a j => Φ (fun i => if a = i then 1 else 0) j

theorem matOf_mul_matOf_symm {R : Type*} [Semiring R] {n m : ℕ}
    (Φ : (Fin n → R) ≃ₗ[R] (Fin m → R)) : matOf Φ * matOf Φ.symm = 1 := by
  ext a a'
  have h : Φ.symm (Φ (fun i => if a = i then (1 : R) else 0)) a' = if a = a' then 1 else 0 := by
    simp
  rw [Matrix.one_apply, ← h]
  conv_rhs => rw [pi_eq_sum_univ (Φ (fun i => if a = i then (1 : R) else 0))]
  simp [matOf, Matrix.mul_apply, map_sum, Finset.sum_apply]

end R_172.P44

open R_172.P44 R_171

/-- `PROP_000044` for `RING_000172`: Bergman's ring `End(eS ⊕ S)` **has** invariant basis
number, via a relative index of the two representations `rho₁`, `rho₂` of `S = R_171`. -/
@[dart_ring_property]
theorem P_44_R_172 (prm : R_172.Param.{u}) : P_44 (R_172 prm) := by
  change InvariantBasisNumber (En prm)
  refine ⟨fun {n m} Φ => ?_⟩
  have hAB := matOf_mul_matOf_symm Φ
  have hBA := matOf_mul_matOf_symm Φ.symm
  rw [LinearEquiv.symm_symm] at hBA
  have key := rank_range_sub_eq (k := K prm)
    (L (rho₁ prm) (coefMat (matOf Φ))) (L (rho₂ prm) (coefMat (matOf Φ)))
    (L (rho₁ prm) (coefMat (matOf Φ.symm))) (L (rho₂ prm) (coefMat (matOf Φ.symm)))
    (L (rho₁ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))))
    (L (rho₂ prm) (coefMat (1 : Matrix (Fin n) (Fin n) (En prm))))
    (L (rho₁ prm) (coefMat (1 : Matrix (Fin m) (Fin m) (En prm))))
    (L (rho₂ prm) (coefMat (1 : Matrix (Fin m) (Fin m) (En prm))))
    (by rw [← L_mul, ← coefMat_mul, hAB]) (by rw [← L_mul, ← coefMat_mul, hBA])
    (by rw [← L_mul, ← coefMat_mul, hAB]) (by rw [← L_mul, ← coefMat_mul, hBA])
    (by rw [← L_mul, ← coefMat_mul, Matrix.one_mul]) (by rw [← L_mul, ← coefMat_mul, Matrix.one_mul])
    (by rw [← L_mul, ← coefMat_mul, Matrix.one_mul]) (by rw [← L_mul, ← coefMat_mul, Matrix.one_mul])
    one₁₂ one₂₁ one₁₂ one₂₁ (rank_sub_lt_of_finDiff (finDiff_L _))
  have hn := rank_range_sub_of_factor _ _ (iota prm n) (proj0 prm n) one_sub_eq proj0_iota
  have hm := rank_range_sub_of_factor _ _ (iota prm m) (proj0 prm m) one_sub_eq proj0_iota
  have h : ((n : Cardinal)) = m := by
    rw [← rank_fin_fun (R := K prm) n, ← rank_fin_fun (R := K prm) m]
    exact hn.symm.trans (key.trans hm)
  exact_mod_cast h

end DartLean
