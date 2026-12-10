module

public import DartLean.Slop.Modules.CoreFreeFunctional
public import DartLean.Slop.Socle.SocleAtom
public import DartLean.Slop.RingProperties.P_79.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import Mathlib.Data.Nat.Nth

@[expose] public section

universe u

namespace DartLean.FPFSocle

/-! # Left FPF rings with few two-sided ideals have finitely generated left socle

Left-handed throughout (`P_79.left`, `Ring.socle R` = sum of the minimal left ideals).
A *two-sided ideal* is an `I : Ideal R` with `RightClosed I`.

* `exists_one_eq_sum` — the FPF test on a cyclic module: a left ideal `L` with zero core
  (`x R ⊆ L ⟹ x = 0`) has `1 = ∑ xₖ yₖ` with `L yₖ = 0`.
* `fg_of_le_sup` — if `I` is two-sided, `A ≤ I` is f.g. and `I ≤ A ⊔ L` with `L` core-free, then
  `I` is f.g. (`I = ∑ₖ A yₖ`).
* `fg_socle_of_local` — the assembly: if every nonzero two-sided ideal inside the socle contains
  a nonzero f.g. two-sided ideal, and there is no infinite independent family of nonzero f.g.
  two-sided ideals inside the socle, then a left FPF ring has f.g. left socle. (A maximal
  independent family `𝔉` is finite; `L` = a complement of `⨆ 𝔉` in the socle is core-free.)
* `exists_fg_le` — the local claim for left FPF rings (via `CoreFreeFunctional`).
* **`fg_socle`** — the finitely generated socle theorem.
* **`no_infinite_indep`** — left FPF ∧ left semi-Artinian ⟹ no infinite independent
  family of nonzero two-sided ideals.
-/

variable {R : Type u} [Ring R]

/-- `I` is closed under right multiplication (with `Ideal R` = left ideals: `I` is two-sided). -/
def RightClosed (I : Ideal R) : Prop := ∀ x ∈ I, ∀ r : R, x * r ∈ I

theorem rightClosed_iSup {ι : Sort*} {N : ι → Ideal R} (h : ∀ i, RightClosed (N i)) :
    RightClosed (⨆ i, N i) := by
  intro x hx r
  induction hx using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (h i x hx r)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy

theorem rightClosed_socle : RightClosed (Ring.socle R) := by
  intro x hx r
  let f : Ring.socle R →ₗ[R] R := LinearMap.toSpanSingleton R R r ∘ₗ (Ring.socle R).subtype
  have h1 : LinearMap.range f ≤ Ring.socle R :=
    TauCeti.le_socle_iff_isSemisimpleModule.mpr (IsSemisimpleModule.range f)
  exact h1 ⟨⟨x, hx⟩, by simp [f]⟩

/-- **The FPF test on a cyclic module.** -/
theorem exists_one_eq_sum (hfpf : P_79.left R) (L : Ideal R)
    (hL : ∀ x : R, (∀ s, x * s ∈ L) → x = 0) :
    ∃ (n : ℕ) (x y : Fin n → R), (∀ k, ∀ l ∈ L, l * y k = 0) ∧ ∑ k, x k * y k = 1 := by
  classical
  have hfa : FaithfulSMul R (R ⧸ L) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp (hL _ fun s => ?_)⟩
    have := h (Submodule.Quotient.mk s)
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  have : Module.Finite R (R ⧸ L) := Module.Finite.of_surjective L.mkQ L.mkQ_surjective
  obtain ⟨n, f, hf⟩ := hfpf (R ⧸ L) inferInstance hfa
  obtain ⟨v, hv⟩ := hf 1
  choose a ha using fun i => Submodule.Quotient.mk_surjective L (v i)
  set e : R ⧸ L := Submodule.Quotient.mk 1
  refine ⟨n, a, fun i => f (Pi.single i e), fun i l hl => ?_, ?_⟩
  · rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul]
    have : l • e = 0 := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hl
    rw [this, Pi.single_zero, map_zero]
  · have hvi : ∀ i, v i = a i • e := fun i => by
      rw [← ha i, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [← hv, ← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvi i, Pi.single_smul, map_smul, smul_eq_mul]

/-- Over a left FPF ring, a two-sided ideal `I` that is a f.g. `A ≤ I` up to a
core-free left ideal `L` (`I ≤ A ⊔ L`) is f.g.: `I = ∑ₖ A yₖ`. -/
theorem fg_of_le_sup (hfpf : P_79.left R) {I A L : Ideal R} (hI : RightClosed I) (hA : A.FG)
    (hAI : A ≤ I) (hIAL : I ≤ A ⊔ L) (hL : ∀ x : R, (∀ s, x * s ∈ L) → x = 0) : I.FG := by
  obtain ⟨n, x, y, hy, hsum⟩ := exists_one_eq_sum hfpf L hL
  have heq : I = ⨆ k, Submodule.map (LinearMap.toSpanSingleton R R (y k)) A := by
    apply le_antisymm
    · intro z hz
      have hz' : z = ∑ k, (z * x k) * y k := by
        calc z = z * 1 := (mul_one z).symm
          _ = _ := by rw [← hsum, Finset.mul_sum]; simp only [mul_assoc]
      rw [hz']
      refine sum_mem fun k _ => ?_
      obtain ⟨a, ha, l, hl, hal⟩ := Submodule.mem_sup.mp (hIAL (hI z hz (x k)))
      rw [← hal, add_mul, hy k l hl, add_zero]
      exact Submodule.mem_iSup_of_mem k (Submodule.mem_map.mpr ⟨a, ha, by simp⟩)
    · exact iSup_le fun k => Submodule.map_le_iff_le_comap.mpr fun a ha => by
        simpa [Submodule.mem_comap] using hI a (hAI ha) (y k)
  rw [heq]
  exact Submodule.fg_iSup _ fun k => Submodule.FG.map _ hA

/-- A left ideal inside the socle has a complement inside the socle. -/
theorem exists_compl_in_socle (N : Ideal R) :
    ∃ L : Ideal R, L ≤ Ring.socle R ∧ N ⊓ L = ⊥ ∧ Ring.socle R ≤ N ⊔ L := by
  set S := Ring.socle R
  obtain ⟨P, hP⟩ := exists_isCompl (Submodule.comap S.subtype N)
  refine ⟨P.map S.subtype, fun _ ⟨p, _, hp⟩ => hp ▸ p.property, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxN, ⟨p, hpP, rfl⟩⟩
    have : p ∈ Submodule.comap S.subtype N ⊓ P := ⟨hxN, hpP⟩
    rw [hP.inf_eq_bot, Submodule.mem_bot] at this
    simp [this]
  · intro x hx
    have : (⟨x, hx⟩ : S) ∈ Submodule.comap S.subtype N ⊔ P := hP.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp this
    refine Submodule.mem_sup.mpr ⟨a, ha, b, ⟨b, hb, rfl⟩, ?_⟩
    simpa using congrArg Subtype.val hab

/-- The core `{x | x R ⊆ L}` of a left ideal, a two-sided ideal inside `L`. -/
def core (L : Ideal R) : Ideal R where
  carrier := {x | ∀ s, x * s ∈ L}
  add_mem' ha hb s := by rw [add_mul]; exact add_mem (ha s) (hb s)
  zero_mem' s := by rw [zero_mul]; exact zero_mem _
  smul_mem' c x hx s := by rw [smul_eq_mul, mul_assoc]; exact L.smul_mem c (hx s)

theorem core_le (L : Ideal R) : core L ≤ L := fun x hx => by simpa using hx 1

theorem rightClosed_core (L : Ideal R) : RightClosed (core L) := fun x hx r s => by
  rw [mul_assoc]; exact hx (r * s)

/-- Independent sets of ideals extend by a disjoint ideal. -/
theorem sSupIndep_insert {s : Set (Ideal R)} (hs : sSupIndep s) {a : Ideal R}
    (ha : Disjoint a (sSup s)) : sSupIndep (insert a s) := by
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    refine ha.mono_right (sSup_le_sSup fun y hy => ?_)
    rcases hy.1 with h | h
    · exact absurd h hy.2
    · exact h
  · have hxs : x ∈ s := (Set.mem_insert_iff.mp hx).resolve_left hxa
    have hle : sSup (insert a s \ {x}) ≤ sSup (s \ {x}) ⊔ a := sSup_le fun y hy => by
      rcases hy.1 with h | h
      · exact h ▸ le_sup_right
      · exact le_sup_of_le_left (le_sSup ⟨h, hy.2⟩)
    refine Disjoint.mono_right hle (Disjoint.disjoint_sup_right_of_disjoint_sup_left (hs hxs) ?_)
    refine ha.symm.mono_left (sup_le (le_sSup hxs) (sSup_le_sSup Set.sdiff_subset))

/-- Ideals in the socle that are f.g., two-sided and nonzero. -/
def Good (A : Ideal R) : Prop := A ≤ Ring.socle R ∧ RightClosed A ∧ A ≠ ⊥ ∧ A.FG

/-- **Assembly** of `fg_socle`. -/
theorem fg_socle_of_local (hfpf : P_79.left R)
    (hW : ∀ I : ℕ → Ideal R, (∀ n, Good (I n)) → ¬ iSupIndep I)
    (hloc : ∀ K : Ideal R, K ≤ Ring.socle R → RightClosed K → K ≠ ⊥ → ∃ A ≤ K, Good A) :
    (Ring.socle R).FG := by
  classical
  let 𝒮 : Set (Set (Ideal R)) := {𝔉 | (∀ A ∈ 𝔉, Good A) ∧ sSupIndep 𝔉}
  obtain ⟨𝔉, h𝔉⟩ : ∃ 𝔉, Maximal (· ∈ 𝒮) 𝔉 := by
    refine zorn_subset 𝒮 fun c hc hchain => ⟨⋃₀ c, ⟨fun A hA => ?_, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hAs⟩ := Set.mem_sUnion.mp hA
      exact (hc hs).1 A hAs
    · exact iSupIndep_sUnion_of_directed hchain.directedOn fun s hs => (hc hs).2
  have hfin : 𝔉.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding 𝔉 hinf
    refine hW (fun n => (e n : Ideal R)) (fun n => h𝔉.1.1 _ (e n).property) ?_
    exact ((sSupIndep_iff 𝔉).mp h𝔉.1.2).comp e.injective
  have : Finite 𝔉 := hfin.to_subtype
  set A₀ := sSup 𝔉 with hA₀
  have hA₀eq : A₀ = ⨆ A : 𝔉, (A : Ideal R) := sSup_eq_iSup' 𝔉
  have hA₀fg : A₀.FG := by rw [hA₀eq]; exact Submodule.fg_iSup _ fun A => (h𝔉.1.1 _ A.property).2.2.2
  have hA₀rc : RightClosed A₀ := by
    rw [hA₀eq]; exact rightClosed_iSup fun A => (h𝔉.1.1 _ A.property).2.1
  have hA₀s : A₀ ≤ Ring.socle R := sSup_le fun A hA => (h𝔉.1.1 _ hA).1
  -- essential
  have hess : ∀ K : Ideal R, K ≤ Ring.socle R → RightClosed K → K ⊓ A₀ = ⊥ → K = ⊥ := by
    intro K hK hKrc hKA
    by_contra hK0
    obtain ⟨A', hA'K, hA'⟩ := hloc K hK hKrc hK0
    have hdis : Disjoint A' A₀ := by
      rw [disjoint_iff, eq_bot_iff, ← hKA]; exact inf_le_inf_right _ hA'K
    have hnot : A' ∉ 𝔉 := fun hm => hA'.2.2.1 (by
      have := hdis.eq_bot_of_le (le_sSup hm); exact this)
    have hmem : insert A' 𝔉 ∈ 𝒮 := ⟨fun A hA => by
      rcases hA with rfl | hA
      · exact hA'
      · exact h𝔉.1.1 A hA, sSupIndep_insert h𝔉.1.2 hdis⟩
    exact hnot (h𝔉.2 hmem (Set.subset_insert _ _) (Set.mem_insert _ _))
  obtain ⟨L, hLs, hAL, hsL⟩ := exists_compl_in_socle A₀
  refine fg_of_le_sup hfpf rightClosed_socle hA₀fg hA₀s hsL fun x hx => ?_
  have hc : core L = ⊥ := hess _ ((core_le L).trans hLs) (rightClosed_core L) (by
    rw [eq_bot_iff, ← hAL, inf_comm]; exact inf_le_inf_left _ (core_le L))
  have : x ∈ core L := hx
  rw [hc] at this
  simpa using this

/-! ### `Hom(σ, R)` for a minimal left ideal `σ` -/

/-- A surjection out of a semisimple module splits. -/
theorem exists_section {M P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [IsSemisimpleModule R M] (π : M →ₗ[R] P) (hπ : Function.Surjective π) :
    ∃ t : P →ₗ[R] M, ∀ p, π (t p) = p := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker π)
  have hbij : Function.Bijective (π.domRestrict C) := by
    refine ⟨fun a b h => ?_, fun p => ?_⟩
    · have : (a : M) - b ∈ LinearMap.ker π ⊓ C := ⟨by
        simpa [LinearMap.mem_ker, sub_eq_zero] using h, sub_mem a.property b.property⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at this
      exact Subtype.ext this
    · obtain ⟨m, rfl⟩ := hπ p
      have : m ∈ LinearMap.ker π ⊔ C := hC.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp this
      exact ⟨⟨c, hc⟩, by simp [LinearMap.mem_ker.mp hk]⟩
  let e := LinearEquiv.ofBijective _ hbij
  exact ⟨C.subtype ∘ₗ e.symm.toLinearMap, fun p => e.apply_symm_apply p⟩

variable (σ : Ideal R)

/-- `End(σ)ᵐᵒᵖ` acts on `Hom(σ, R)` by precomposition. -/
instance precompModule : Module (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R) where
  smul δ g := g ∘ₗ δ.unop
  one_smul g := LinearMap.comp_id g
  mul_smul _ _ _ := rfl
  smul_zero _ := LinearMap.zero_comp _
  smul_add _ _ _ := LinearMap.add_comp _ _ _
  add_smul _ _ _ := LinearMap.comp_add _ _ _
  zero_smul g := LinearMap.comp_zero g

theorem op_smul_apply (δ : (Module.End R σ)ᵐᵒᵖ) (g : σ →ₗ[R] R) (x : σ) :
    (δ • g) x = g (δ.unop x) := rfl

/-- Right multiplication by `r` on `Hom(σ, R)`. -/
def rmul (r : R) : (σ →ₗ[R] R) →ₗ[(Module.End R σ)ᵐᵒᵖ] (σ →ₗ[R] R) where
  toFun g := LinearMap.toSpanSingleton R R r ∘ₗ g
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := rfl

theorem rmul_apply (r : R) (g : σ →ₗ[R] R) (x : σ) : rmul σ r g x = g x * r := by
  simp [rmul]

theorem rmul_one (g : σ →ₗ[R] R) : rmul σ 1 g = g := LinearMap.ext fun x => by
  rw [rmul_apply, mul_one]

theorem rmul_rmul (r s : R) (g : σ →ₗ[R] R) : rmul σ s (rmul σ r g) = rmul σ (r * s) g :=
  LinearMap.ext fun x => by simp only [rmul_apply, mul_assoc]

/-- An invariant subspace (= a sub-bimodule). -/
def IsInv (B : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)) : Prop :=
  ∀ r, ∀ g ∈ B, rmul σ r g ∈ B

/-- The left ideal `σ ⊗ B = ∑_{g ∈ B} g(σ)`. -/
def img (B : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)) : Ideal R :=
  ⨆ g : B, LinearMap.range (g : σ →ₗ[R] R)

/-- Maps landing in `K`. -/
def homInto (K : Ideal R) : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R) where
  carrier := {g | ∀ x, g x ∈ K}
  add_mem' ha hb x := add_mem (ha x) (hb x)
  zero_mem' _ := zero_mem _
  smul_mem' _ _ hg _ := hg _

theorem isInv_span (S : Set (σ →ₗ[R] R)) (hS : ∀ r, ∀ g ∈ S, rmul σ r g ∈ S) :
    IsInv σ (Submodule.span _ S) := by
  intro r g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hS r x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem img_le_socle (B : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)) [IsSimpleModule R σ] :
    img σ B ≤ Ring.socle R :=
  iSup_le fun _ => TauCeti.le_socle_iff_isSemisimpleModule.mpr (IsSemisimpleModule.range _)

variable {σ}

/-- An element of `σ ⊗ V` as a finite sum `∑ hᵢ(yᵢ)`. -/
theorem exists_sum_of_mem_img {V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} {z : R}
    (hz : z ∈ img σ V) : ∃ (s : Finset V) (y : V → σ), z = ∑ i ∈ s, (i : σ →ₗ[R] R) (y i) := by
  classical
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hz
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  choose y hy using fun i => LinearMap.mem_range.mp (μ i).property
  exact ⟨s, y, by rw [← hμ]; exact Finset.sum_congr rfl fun i _ => (hy i).symm⟩

/-- `∑ hᵢ ∘ prᵢ : σ^s → R`. -/
def sumMap {V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} (s : Finset V) :
    (s → σ) →ₗ[R] R :=
  ∑ i : s, ((i.val : σ →ₗ[R] R)) ∘ₗ LinearMap.proj i

theorem sumMap_apply {V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} (s : Finset V)
    (y : s → σ) : sumMap s y = ∑ i : s, (i.val : σ →ₗ[R] R) (y i) := by
  simp [sumMap]

/-- If `g(σ) ⊆ σ ⊗ V` then `g ∈ V`. -/
theorem mem_of_forall_mem_img [IsSimpleModule R σ]
    {V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} {g : σ →ₗ[R] R}
    (hg : ∀ x, g x ∈ img σ V) : g ∈ V := by
  classical
  have := IsSimpleModule.nontrivial R σ
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : σ)
  obtain ⟨s, y, hy⟩ := exists_sum_of_mem_img (hg u₀)
  have hrange : ∀ x, g x ∈ LinearMap.range (sumMap s) := by
    intro x
    have hx : x ∈ Submodule.span R {u₀} := by
      rw [IsSimpleModule.span_singleton_eq_top R hu₀]; trivial
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c • fun i => y i.val, ?_⟩
    rw [map_smul, map_smul, sumMap_apply, hy, ← Finset.sum_coe_sort s]
  obtain ⟨t, ht⟩ := exists_section (sumMap s).rangeRestrict (sumMap s).surjective_rangeRestrict
  let g' : σ →ₗ[R] LinearMap.range (sumMap s) := g.codRestrict _ hrange
  let δ : s → Module.End R σ := fun i => LinearMap.proj i ∘ₗ t ∘ₗ g'
  have hgeq : g = ∑ i : s, MulOpposite.op (δ i) • (i.val : σ →ₗ[R] R) := by
    ext x
    have h1 : sumMap s (t (g' x)) = g x := congrArg Subtype.val (ht (g' x))
    rw [LinearMap.sum_apply]
    simp only [op_smul_apply, MulOpposite.unop_op]
    rw [← sumMap_apply, ← h1]
    rfl
  rw [hgeq]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ i.val.property

/-- A nonzero left ideal inside `σ ⊗ V` receives a nonzero map from `σ`. -/
theorem exists_ne_zero_of_le_img [IsSimpleModule R σ]
    {V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} {J : Ideal R}
    (hJ : J ≤ img σ V) (hJ0 : J ≠ ⊥) : ∃ g : σ →ₗ[R] R, g ≠ 0 ∧ ∀ x, g x ∈ J := by
  classical
  obtain ⟨τ, hτ, hτJ⟩ := SocleAtom.exists_isAtom_le_of_le_socle
    (hJ.trans (img_le_socle σ V)) hJ0
  have : IsSimpleModule R τ := (isSimpleModule_iff_isAtom).mpr hτ
  have := IsSimpleModule.nontrivial R τ
  have := IsSimpleModule.nontrivial R σ
  obtain ⟨z, hz⟩ := exists_ne (0 : τ)
  obtain ⟨s, y, hy⟩ := exists_sum_of_mem_img (hJ (hτJ z.property))
  let P : Submodule R (s → σ) := Submodule.comap (sumMap s) τ
  let ψ : P →ₗ[R] τ := ((sumMap s).domRestrict P).codRestrict τ fun p => (show sumMap s p ∈ τ from p.property)
  have hyP : (fun i : s => y i.val) ∈ P := by
    change sumMap s _ ∈ τ
    rw [sumMap_apply, Finset.sum_coe_sort s (fun i => (i : σ →ₗ[R] R) (y i)), ← hy]
    exact z.property
  have hψ : Function.Surjective ψ := by
    have hr : LinearMap.range ψ = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h => hz ?_
      have : ψ ⟨_, hyP⟩ ∈ LinearMap.range ψ := LinearMap.mem_range_self _ _
      rw [h, Submodule.mem_bot] at this
      refine Subtype.ext ?_
      have h2 : sumMap s (fun i => y i.val) = 0 := congrArg Subtype.val this
      rw [sumMap_apply, Finset.sum_coe_sort s (fun i => (i : σ →ₗ[R] R) (y i)), ← hy] at h2
      exact h2
    exact LinearMap.range_eq_top.mp hr
  obtain ⟨t, ht⟩ := exists_section ψ hψ
  have ht0 : P.subtype ∘ₗ t ≠ 0 := by
    intro h
    apply hz
    have := ht z
    have h0 : t z = 0 := Subtype.ext (by simpa using LinearMap.congr_fun h z)
    rw [h0, map_zero] at this
    exact this.symm
  obtain ⟨i, hi⟩ : ∃ i : s, LinearMap.proj i ∘ₗ P.subtype ∘ₗ t ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ht0
    ext w i
    simpa using LinearMap.congr_fun (hall i) w
  let e := LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)
  refine ⟨τ.subtype ∘ₗ e.symm.toLinearMap, ?_, fun x => hτJ (e.symm x).property⟩
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : σ)
  apply hx
  have := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply,
    ZeroMemClass.coe_eq_zero, LinearEquiv.coe_toLinearMap] at this
  simpa using congrArg e this

/-- Over a left FPF ring, an invariant subspace `B ≤ Hom(σ, R)` carrying a
core-free functional is finite-dimensional. (`L = σ ⊗ ker f` is a core-free left ideal by
`mem_of_forall_mem_img` and `exists_ne_zero_of_le_img`,
`1 = ∑ xₖ yₖ` with `L yₖ = 0`, and `B ⊆ span {g₀ yₖ}` for any `g₀ ∉ ker f`.) -/
theorem rank_lt_aleph0_of_coreFree [IsSimpleModule R σ]
    (hfpf : P_79.left R) {B : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)} (hB : IsInv σ B)
    (f : B →ₗ[(Module.End R σ)ᵐᵒᵖ] (Module.End R σ)ᵐᵒᵖ)
    (hf : ∀ w : B, w ≠ 0 → ∃ r, f ⟨rmul σ r w, hB r w w.property⟩ ≠ 0) :
    Module.rank (Module.End R σ)ᵐᵒᵖ B < Cardinal.aleph0 := by
  classical
  let V : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R) := (LinearMap.ker f).map B.subtype
  let L := img σ V
  have hL : ∀ x : R, (∀ s, x * s ∈ L) → x = 0 := by
    intro x hx
    by_contra hx0
    have hJ0 : core L ≠ ⊥ := fun h => hx0 (by
      have : x ∈ core L := hx
      rw [h] at this; simpa using this)
    obtain ⟨g, hg0, hgJ⟩ := exists_ne_zero_of_le_img (V := V) (core_le L) hJ0
    have hrV : ∀ r, rmul σ r g ∈ V := fun r => mem_of_forall_mem_img fun y => by
      rw [rmul_apply]; exact core_le L (rightClosed_core L _ (hgJ y) r)
    have hgB : g ∈ B := by
      obtain ⟨w, -, hw⟩ := Submodule.mem_map.mp (hrV 1)
      rw [rmul_one] at hw; exact hw ▸ w.property
    obtain ⟨r, hr⟩ := hf ⟨g, hgB⟩ (fun h => hg0 (congrArg Subtype.val h))
    obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.mp (hrV r)
    apply hr
    have : (⟨rmul σ r g, hB r g hgB⟩ : B) = w := Subtype.ext hwe.symm
    rw [this]; exact hw
  obtain ⟨n, x, y, hy, hsum⟩ := exists_one_eq_sum hfpf L hL
  have hkill : ∀ k, ∀ h ∈ V, rmul σ (y k) h = 0 := fun k h hh => LinearMap.ext fun a => by
    rw [rmul_apply, LinearMap.zero_apply]
    exact hy k _ (Submodule.mem_iSup_of_mem ⟨h, hh⟩ (LinearMap.mem_range_self _ a))
  have hdecomp : ∀ g : σ →ₗ[R] R, g = ∑ k, rmul σ (y k) (rmul σ (x k) g) := fun g =>
    LinearMap.ext fun a => by
      simp only [LinearMap.sum_apply, rmul_apply, mul_assoc, ← Finset.mul_sum, hsum, mul_one]
  by_cases hB0 : ∀ w : B, f w = 0
  · -- then `B = 0`
    have : B = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      by_contra hne
      obtain ⟨r, hr⟩ := hf ⟨g, hg⟩ (fun h => hne (by simpa using congrArg Subtype.val h))
      exact hr (hB0 _)
    have : Module.rank (Module.End R σ)ᵐᵒᵖ B = 0 := by rw [this]; exact rank_bot _ _
    rw [this]; exact Cardinal.aleph0_pos
  push Not at hB0
  obtain ⟨g₀, hg₀⟩ := hB0
  let N : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R) := Submodule.span (Module.End R σ)ᵐᵒᵖ (Set.range fun k => rmul σ (y k) g₀)
  have hBN : B ≤ N := by
    intro g hg
    rw [hdecomp g]
    refine sum_mem fun k _ => ?_
    set h := rmul σ (x k) g
    have hhB : h ∈ B := hB _ g hg
    let c : (Module.End R σ)ᵐᵒᵖ := f ⟨h, hhB⟩ * (f g₀)⁻¹
    have hker : (⟨h, hhB⟩ : B) - c • g₀ ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]
      have e1 := f.map_sub ⟨h, hhB⟩ (c • g₀)
      have e2 := f.map_smul c g₀
      rw [e1, e2, smul_eq_mul, inv_mul_cancel_right₀ hg₀, sub_self]
    have hV : h - c • (g₀ : σ →ₗ[R] R) ∈ V := ⟨_, hker, by simp⟩
    have : rmul σ (y k) h = c • rmul σ (y k) g₀ := by
      have := hkill k _ hV
      rw [map_sub, map_smul, sub_eq_zero] at this
      exact this
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h1 : Module.rank (Module.End R σ)ᵐᵒᵖ B ≤ Module.rank (Module.End R σ)ᵐᵒᵖ N := Submodule.rank_mono hBN
  have h2 : Module.rank (Module.End R σ)ᵐᵒᵖ N < Cardinal.aleph0 :=
    (rank_span_le _).trans_lt (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range _))
  exact h1.trans_lt h2

/-- **The local claim.** In a left FPF ring every nonzero two-sided ideal inside the socle
contains a nonzero f.g. two-sided ideal. (A minimal-dimension nonzero invariant subspace `B` of
`Hom(σ, K)` is finite-dimensional, by `rank_lt_aleph0_of_coreFree`; then `σ ⊗ B` is f.g.) -/
theorem exists_good_le (hfpf : P_79.left R) {K : Ideal R} (hKs : K ≤ Ring.socle R)
    (hKrc : RightClosed K) (hK0 : K ≠ ⊥) : ∃ A ≤ K, Good A := by
  classical
  obtain ⟨σ, hσ, hσK⟩ := SocleAtom.exists_isAtom_le_of_le_socle hKs hK0
  have : IsSimpleModule R σ := (isSimpleModule_iff_isAtom).mpr hσ
  have := IsSimpleModule.nontrivial R σ
  let 𝔅 : Set (Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R)) := {B | IsInv σ B ∧ B ≠ ⊥ ∧ B ≤ homInto σ K}
  -- the invariant subspace generated by `g` stays in `𝔅`
  have hgen : ∀ B ∈ 𝔅, ∀ g ∈ B, g ≠ 0 →
      Submodule.span (Module.End R σ)ᵐᵒᵖ (Set.range fun r => rmul σ r g) ∈ 𝔅 := by
    intro B hB g hg hg0
    refine ⟨isInv_span σ _ fun r _ ⟨s, hs⟩ => ⟨s * r, by rw [← hs, rmul_rmul]⟩, ?_, ?_⟩
    · intro h
      apply hg0
      have : rmul σ 1 g ∈ Submodule.span (Module.End R σ)ᵐᵒᵖ (Set.range fun r => rmul σ r g) :=
        Submodule.subset_span ⟨1, rfl⟩
      rw [h, rmul_one, Submodule.mem_bot] at this
      exact this
    · exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r => hB.1 r g hg)).trans hB.2.2
  have h𝔅 : 𝔅.Nonempty := by
    let ι : σ →ₗ[R] R := σ.subtype
    have hι : ι ∈ homInto σ K := fun x => hσK x.property
    let B₀ := Submodule.span (Module.End R σ)ᵐᵒᵖ (Set.range fun r => rmul σ r ι)
    have hι0 : ι ≠ 0 := fun h => by
      obtain ⟨x, hx⟩ := exists_ne (0 : σ)
      exact hx (Subtype.ext (LinearMap.congr_fun h x))
    refine ⟨B₀, isInv_span σ _ fun r _ ⟨s, hs⟩ => ⟨s * r, by rw [← hs, rmul_rmul]⟩, ?_, ?_⟩
    · intro h
      apply hι0
      have : rmul σ 1 ι ∈ B₀ := Submodule.subset_span ⟨1, rfl⟩
      rw [h, rmul_one, Submodule.mem_bot] at this
      exact this
    · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r x => ?_)
      rw [rmul_apply]; exact hKrc _ (hι x) r
  obtain ⟨B, hB, hmin⟩ := (InvImage.wf (fun B : Submodule (Module.End R σ)ᵐᵒᵖ (σ →ₗ[R] R) => Module.rank (Module.End R σ)ᵐᵒᵖ B)
    wellFounded_lt).has_min 𝔅 h𝔅
  have hfin : Module.rank (Module.End R σ)ᵐᵒᵖ B < Cardinal.aleph0 := by
    by_contra hinf
    push Not at hinf
    let 𝒜 : Set (B →ₗ[(Module.End R σ)ᵐᵒᵖ] B) := Set.range fun r => (rmul σ r).restrict (hB.1 r)
    obtain ⟨f, hf⟩ := CoreFreeFunctional.exists_coreFree_functional (W := B) 𝒜 hinf (fun w hw => by
      have hw' : (w : σ →ₗ[R] R) ≠ 0 := fun h => hw (Subtype.ext h)
      have hC := hgen B hB w w.property hw'
      have hmap : (Submodule.span (Module.End R σ)ᵐᵒᵖ ((fun a => a w) '' 𝒜)).map B.subtype =
          Submodule.span (Module.End R σ)ᵐᵒᵖ (Set.range fun r => rmul σ r w) := by
        rw [Submodule.map_span]
        congr 1
        ext z
        simp only [Set.mem_image, Set.mem_range, 𝒜, exists_exists_eq_and, Submodule.subtype_apply,
          LinearMap.coe_restrict_apply]
      have hrk := (Submodule.equivMapOfInjective B.subtype B.injective_subtype
        (Submodule.span (Module.End R σ)ᵐᵒᵖ ((fun a => a w) '' 𝒜))).rank_eq
      rw [hrk, hmap]
      exact not_lt.mp (hmin _ hC))
    have := rank_lt_aleph0_of_coreFree hfpf hB.1 f (fun w hw => by
      obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hf w hw
      exact ⟨r, hr⟩)
    exact absurd this (not_lt.mpr hinf)
  -- `B` is finite-dimensional: `σ ⊗ B` is f.g.
  have : Module.Free (Module.End R σ)ᵐᵒᵖ B := Module.Free.of_divisionRing (Module.End R σ)ᵐᵒᵖ B
  have : Module.Finite (Module.End R σ)ᵐᵒᵖ B := Module.rank_lt_aleph0_iff.mp hfin
  obtain ⟨T, hT⟩ : B.FG := Module.Finite.iff_fg.mp this
  let A : Ideal R := ⨆ t : T, LinearMap.range (t : σ →ₗ[R] R)
  have hTB : ∀ t ∈ T, t ∈ B := fun t ht => hT ▸ Submodule.subset_span ht
  have hrange : ∀ g ∈ B, LinearMap.range g ≤ A := by
    intro g hg
    rw [← hT] at hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact le_iSup (fun t : T => LinearMap.range (t : σ →ₗ[R] R)) ⟨x, hx⟩
    | zero => simp
    | add x y _ _ hx hy => exact (LinearMap.range_add_le _ _).trans (sup_le hx hy)
    | smul c x _ hx => exact (LinearMap.range_comp_le_range _ _).trans hx
  have hAK : A ≤ K := iSup_le fun t => by
    rintro _ ⟨x, rfl⟩; exact hB.2.2 (hTB t t.property) x
  refine ⟨A, hAK, hAK.trans hKs, fun z hz r => ?_, ?_, ?_⟩
  · induction hz using Submodule.iSup_induction' with
    | mem t z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact hrange _ (hB.1 r _ (hTB t t.property)) ⟨x, (rmul_apply σ r t x)⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  · intro hA
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB.2.1
    apply hg0
    ext x
    have := hrange g hg ⟨x, rfl⟩
    rw [hA, Submodule.mem_bot] at this
    simpa using this
  · exact Submodule.fg_iSup _ fun t => by
      rw [LinearMap.range_eq_map]
      have : Module.Finite R σ := by
        obtain ⟨x, hx⟩ := exists_ne (0 : σ)
        exact ⟨⟨{x}, by simpa using IsSimpleModule.span_singleton_eq_top R hx⟩⟩
      exact (Module.Finite.fg_top).map _

/-- A left FPF ring with no infinite independent family of nonzero f.g. two-sided
ideals inside its left socle has f.g. left socle. -/
theorem fg_socle (hfpf : P_79.left R)
    (hW : ∀ I : ℕ → Ideal R, (∀ n, Good (I n)) → ¬ iSupIndep I) : (Ring.socle R).FG :=
  fg_socle_of_local hfpf hW fun _ hK hKrc hK0 => exists_good_le hfpf hK hKrc hK0

/-! ### No infinite independent family -/

/-- For an independent sequence of two-sided ideals `I j` in a left FPF ring and any `E ⊆ ℕ`,
some `b` acts on the right as the projection onto `⨁_{j ∈ E} I j`. -/
theorem exists_proj (hfpf : P_79.left R) {I : ℕ → Ideal R} (hrc : ∀ n, RightClosed (I n))
    (hind : iSupIndep I) (E : Set ℕ) :
    ∃ b : R, ∀ j, ∀ x ∈ I j, (j ∈ E → x * b = x) ∧ (j ∉ E → x * b = 0) := by
  classical
  have hrcU : ∀ F : Set ℕ, RightClosed (⨆ j ∈ F, I j) := fun F =>
    rightClosed_iSup fun j => rightClosed_iSup fun _ => hrc j
  have hdis := hind.disjoint_biSup_biSup (s := E) (t := Eᶜ) disjoint_compl_right
  obtain ⟨n, s₁, z₁, s₂, z₂, h1, h2, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful hfpf (⨆ j ∈ E, I j) (⨆ j ∈ Eᶜ, I j) fun r hr1 hr2 => by
      have : r ∈ (⨆ j ∈ E, I j) ⊓ ⨆ j ∈ Eᶜ, I j := ⟨by simpa using hr1 1, by simpa using hr2 1⟩
      rwa [hdis.eq_bot, Submodule.mem_bot] at this
  refine ⟨∑ i, s₂ i * z₂ i, fun j x hx => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have hsplit : x = x * (∑ i, s₁ i * z₁ i) + x * ∑ i, s₂ i * z₂ i := by
      rw [← mul_add, ← Finset.sum_add_distrib, hsum, mul_one]
    have hxE : x ∈ ⨆ j ∈ E, I j := Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hx)
    have : x * (∑ i, s₁ i * z₁ i) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc]; exact h1 i _ (hrcU E _ hxE _)
    rw [this, zero_add] at hsplit
    exact hsplit.symm
  · have hxE : x ∈ ⨆ j ∈ Eᶜ, I j := Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hx)
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc]; exact h2 i _ (hrcU Eᶜ _ hxE _)

/-- An infinite `E ⊆ ℕ` contains two disjoint infinite subsets. -/
theorem exists_split {E : Set ℕ} (hE : E.Infinite) :
    ∃ E₁ E₂ : Set ℕ, E₁ ⊆ E ∧ E₂ ⊆ E ∧ Disjoint E₁ E₂ ∧ E₁.Infinite ∧ E₂.Infinite := by
  have hE' : (Set.ofPred (· ∈ E)).Infinite := hE
  have hinj := Nat.nth_injective hE'
  refine ⟨Set.range fun k => Nat.nth (· ∈ E) (2 * k),
    Set.range fun k => Nat.nth (· ∈ E) (2 * k + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact Nat.nth_mem_of_infinite hE' _
  · rintro _ ⟨k, rfl⟩; exact Nat.nth_mem_of_infinite hE' _
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨m, hm⟩
    have := hinj hm
    omega
  · exact Set.infinite_range_of_injective fun a b h => by have := hinj h; omega
  · exact Set.infinite_range_of_injective fun a b h => by have := hinj h; omega

/-- **The Zorn step** (abstract). A left semi-Artinian ring carries no family
`b : Set ℕ → S` of "central idempotents modulo a left ideal `A`" with `b_E ∉ A` for `E ≠ ∅`,
`b_F ≡ b_F b_E` for `F ⊆ E` and `b_{E₁} b_{E₂} ≡ 0` for disjoint `E₁, E₂`.

Proof (replacing the least-Loewy-index argument): take by Zorn a left ideal `L ⊇ A` maximal with
no `b_E` (`E` infinite) in it; semi-Artinian gives `M ⊋ L` with `M / L` simple, so some
`b_E ∈ M`. With `E₁, E₂ ⊆ E` disjoint infinite, `b_{Eᵢ} ≡ b_{Eᵢ} b_E ∈ M`, so
`M = L + R b_{E₁}`, and `b_{E₂} = l + r b_{E₁}` times `b_{E₂}` puts `b_{E₂}` in `L`. -/
theorem false_of_proj_family {S : Type*} [Ring S] (hsa : P_177.left S) (A : Ideal S)
    (b : Set ℕ → S) (hbA : ∀ E : Set ℕ, E.Nonempty → b E ∉ A)
    (h1 : ∀ F E : Set ℕ, F ⊆ E → b F - b F * b E ∈ A)
    (h2 : ∀ E, b E * b E - b E ∈ A)
    (h3 : ∀ E l, l * b E - b E * l ∈ A)
    (h4 : ∀ E₁ E₂ : Set ℕ, Disjoint E₁ E₂ → ∀ r, r * b E₁ * b E₂ ∈ A) : False := by
  let 𝓛 : Set (Ideal S) := {L | A ≤ L ∧ ∀ E : Set ℕ, E.Infinite → b E ∉ L}
  obtain ⟨L, hAL, hLmax⟩ : ∃ L, A ≤ L ∧ Maximal (· ∈ 𝓛) L := by
    obtain ⟨L, -, hL⟩ := zorn_le_nonempty₀ 𝓛 (fun c hc hchain y hy => by
      refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), fun E hE hbE => ?_⟩,
        fun z hz => le_sSup hz⟩
      obtain ⟨L', hL'c, hL'⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩
        hchain.directedOn).mp hbE
      exact (hc hL'c).2 E hE hL') A ⟨le_rfl, fun E hE => hbA E hE.nonempty⟩
    exact ⟨L, hL.prop.1, hL⟩
  have hLtop : L ≠ ⊤ := fun h => hLmax.prop.2 Set.univ Set.infinite_univ (h ▸ Submodule.mem_top)
  obtain ⟨M, hLM, hML, hmin⟩ := hsa L hLtop
  obtain ⟨E, hE, hbE⟩ : ∃ E : Set ℕ, E.Infinite ∧ b E ∈ M := by
    by_contra hcon
    push Not at hcon
    exact hML (le_antisymm (hLmax.2 ⟨hAL.trans hLM, hcon⟩ hLM) hLM)
  obtain ⟨E₁, E₂, h1E, h2E, h12, h1i, h2i⟩ := exists_split hE
  have hmemM : ∀ F ⊆ E, b F ∈ M := fun F hF => by
    have := add_mem (hAL.trans hLM (h1 F E hF)) (M.smul_mem (b F) hbE)
    simpa using this
  have h1L : b E₁ ∉ L := hLmax.prop.2 E₁ h1i
  have h2L : b E₂ ∉ L := hLmax.prop.2 E₂ h2i
  have hM : L ⊔ Ideal.span {b E₁} = M := by
    rcases hmin _ le_sup_left (sup_le hLM ((Ideal.span_singleton_le_iff_mem _).mpr
      (hmemM E₁ h1E))) with h | h
    · exact absurd (h ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)) h1L
    · exact h
  have h2M : b E₂ ∈ L ⊔ Ideal.span {b E₁} := hM ▸ hmemM E₂ h2E
  obtain ⟨l, hl, t, ht, hlt⟩ := Submodule.mem_sup.mp h2M
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  apply h2L
  have key : b E₂ = b E₂ * l + (l * b E₂ - b E₂ * l) + r * b E₁ * b E₂ -
      (b E₂ * b E₂ - b E₂) := by
    have : b E₂ * b E₂ = l * b E₂ + r * b E₁ * b E₂ := by
      rw [← add_mul, hlt]
    rw [this]; abel
  rw [key]
  exact sub_mem (add_mem (add_mem (L.smul_mem _ hl) (hAL (h3 E₂ l))) (hAL (h4 E₁ E₂ h12 r)))
    (hAL (h2 E₂))

/-- The identities behind `no_infinite_indep`, in `R`: with `bₑ` the projections of `exists_proj`
and `y ∈ A ⟺ I y = 0`, everything is checked on each `x ∈ I j`. -/
theorem proj_facts {I : ℕ → Ideal R} (hrc : ∀ n, RightClosed (I n)) (b : Set ℕ → R)
    (hb : ∀ (E : Set ℕ) (j : ℕ), ∀ x ∈ I j, (j ∈ E → x * b E = x) ∧ (j ∉ E → x * b E = 0))
    (j : ℕ) {x : R} (hx : x ∈ I j) :
    (∀ F E : Set ℕ, F ⊆ E → x * (b F - b F * b E) = 0 ∧ x * (b F - b E * b F) = 0) ∧
    (∀ E, x * (b E * b E - b E) = 0) ∧
    (∀ E l, x * (l * b E - b E * l) = 0) ∧
    (∀ E₁ E₂ : Set ℕ, Disjoint E₁ E₂ → ∀ r, x * (r * b E₁ * b E₂) = 0 ∧
      x * (b E₂ * b E₁ * r) = 0) := by
  have hbI : ∀ E, x * b E ∈ I j := fun E => by
    by_cases hj : j ∈ E
    · rw [(hb E j x hx).1 hj]; exact hx
    · rw [(hb E j x hx).2 hj]; exact zero_mem _
  refine ⟨fun F E hFE => ⟨?_, ?_⟩, fun E => ?_, fun E l => ?_, fun E₁ E₂ h12 r => ⟨?_, ?_⟩⟩
  · rw [mul_sub, ← mul_assoc]
    by_cases hj : j ∈ F
    · rw [(hb F j x hx).1 hj, (hb E j x hx).1 (hFE hj), sub_self]
    · rw [(hb F j x hx).2 hj, zero_mul, sub_zero]
  · rw [mul_sub, ← mul_assoc]
    by_cases hj : j ∈ F
    · rw [(hb E j x hx).1 (hFE hj), (hb F j x hx).1 hj, sub_self]
    · rw [(hb F j x hx).2 hj, (hb F j _ (hbI E)).2 hj, sub_self]
  · rw [mul_sub, ← mul_assoc]
    by_cases hj : j ∈ E
    · rw [(hb E j x hx).1 hj, (hb E j x hx).1 hj, sub_self]
    · rw [(hb E j x hx).2 hj, zero_mul, sub_zero]
  · rw [mul_sub, ← mul_assoc, ← mul_assoc]
    by_cases hj : j ∈ E
    · rw [(hb E j _ (hrc j x hx l)).1 hj, (hb E j x hx).1 hj, sub_self]
    · rw [(hb E j _ (hrc j x hx l)).2 hj, (hb E j x hx).2 hj, zero_mul, sub_self]
  · rw [← mul_assoc, ← mul_assoc]
    by_cases hj : j ∈ E₁
    · rw [(hb E₁ j _ (hrc j x hx r)).1 hj, (hb E₂ j _ (hrc j x hx r)).2
        (Set.disjoint_left.mp h12 hj)]
    · rw [(hb E₁ j _ (hrc j x hx r)).2 hj, zero_mul]
  · rw [← mul_assoc, ← mul_assoc]
    by_cases hj : j ∈ E₂
    · rw [(hb E₂ j x hx).1 hj, (hb E₁ j x hx).2 (Set.disjoint_right.mp h12 hj), zero_mul]
    · rw [(hb E₂ j x hx).2 hj, zero_mul, zero_mul]

/-- `{y | I y = 0}` for a family of two-sided ideals: a two-sided ideal. -/
def annFamily {I : ℕ → Ideal R} (hrc : ∀ n, RightClosed (I n)) : Ideal R where
  carrier := {y | ∀ j, ∀ x ∈ I j, x * y = 0}
  add_mem' ha hb j x hx := by rw [mul_add, ha j x hx, hb j x hx, add_zero]
  zero_mem' _ x _ := mul_zero x
  smul_mem' c y hy j x hx := by rw [smul_eq_mul, ← mul_assoc]; exact hy j _ (hrc j x hx c)

theorem annFamily_mul_mem {I : ℕ → Ideal R} (hrc : ∀ n, RightClosed (I n)) {y : R}
    (hy : y ∈ annFamily hrc) (s : R) : y * s ∈ annFamily hrc := fun j x hx => by
  rw [← mul_assoc, hy j x hx, zero_mul]

theorem proj_notMem {I : ℕ → Ideal R} {hrc : ∀ n, RightClosed (I n)} (h0 : ∀ n, I n ≠ ⊥)
    (b : Set ℕ → R)
    (hb : ∀ (E : Set ℕ) (j : ℕ), ∀ x ∈ I j, (j ∈ E → x * b E = x) ∧ (j ∉ E → x * b E = 0))
    (E : Set ℕ) (hE : E.Nonempty) : b E ∉ annFamily hrc := by
  obtain ⟨j, hj⟩ := hE
  intro hbE
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h0 j)
  have := hbE j x hx
  rw [(hb E j x hx).1 hj] at this
  exact hx0 this

/-- A left FPF, left semi-Artinian ring has no infinite independent family of
nonzero two-sided ideals. -/
theorem no_infinite_indep (hfpf : P_79.left R) (hsa : P_177.left R) (I : ℕ → Ideal R)
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) : ¬ iSupIndep I := by
  intro hind
  choose b hb using exists_proj hfpf hrc hind
  have hf := fun j x (hx : x ∈ I j) => proj_facts hrc b hb j hx
  exact false_of_proj_family hsa (annFamily hrc) b (proj_notMem h0 b hb)
    (fun F E hFE j x hx => ((hf j x hx).1 F E hFE).1) (fun E j x hx => (hf j x hx).2.1 E)
    (fun E l j x hx => (hf j x hx).2.2.1 E l)
    (fun E₁ E₂ h12 r j x hx => ((hf j x hx).2.2.2 E₁ E₂ h12 r).1)

/-- **Right semi-Artinian form.** A left FPF, right semi-Artinian ring has no infinite
independent family of nonzero two-sided ideals (the Zorn step runs in `Rᵐᵒᵖ`). -/
theorem no_infinite_indep_of_right (hfpf : P_79.left R) (hsa : P_177.right R) (I : ℕ → Ideal R)
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) : ¬ iSupIndep I := by
  intro hind
  choose b hb using exists_proj hfpf hrc hind
  have hf := fun j x (hx : x ∈ I j) => proj_facts hrc b hb j hx
  let A := annFamily hrc
  let A' : Ideal Rᵐᵒᵖ :=
    { carrier := {y | y.unop ∈ A}
      add_mem' := fun {a c} ha hc => show (a + c).unop ∈ A from add_mem ha hc
      zero_mem' := show (0 : Rᵐᵒᵖ).unop ∈ A from zero_mem A
      smul_mem' := fun c y hy => annFamily_mul_mem hrc hy c.unop }
  have hmem : ∀ y : R, MulOpposite.op y ∈ A' ↔ y ∈ A := fun _ => Iff.rfl
  refine false_of_proj_family hsa A' (fun E => MulOpposite.op (b E))
    (fun E hE h => proj_notMem h0 b hb E hE ((hmem _).mp h)) (fun F E hFE => ?_) (fun E => ?_)
    (fun E l => ?_) (fun E₁ E₂ h12 r => ?_)
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_sub, hmem]
    exact fun j x hx => ((hf j x hx).1 F E hFE).2
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_sub, hmem]
    exact fun j x hx => (hf j x hx).2.1 E
  · rw [← MulOpposite.op_unop l, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
      ← MulOpposite.op_sub, hmem]
    have : b E * l.unop - l.unop * b E = -(l.unop * b E - b E * l.unop) := by abel
    rw [this]
    exact neg_mem fun j x hx => (hf j x hx).2.2.1 E l.unop
  · rw [← MulOpposite.op_unop r, ← MulOpposite.op_mul, ← MulOpposite.op_mul, hmem]
    exact fun j x hx => by rw [← mul_assoc (b E₂)]; exact ((hf j x hx).2.2.2 E₁ E₂ h12 r.unop).2

/-- Left FPF ∧ semi-Artinian on either side ⟹ f.g. left socle. -/
theorem fg_socle_of_P_177 (hfpf : P_79.left R) (hsa : P_177.left R ∨ P_177.right R) :
    (Ring.socle R).FG :=
  fg_socle hfpf fun I hI => by
    rcases hsa with h | h
    · exact no_infinite_indep hfpf h I (fun n => (hI n).2.1) fun n => (hI n).2.2.1
    · exact no_infinite_indep_of_right hfpf h I (fun n => (hI n).2.1) fun n => (hI n).2.2.1

/-- A two-sided ideal `I` (given as a left ideal with `RightClosed I`), viewed as a right ideal,
i.e. a left ideal of `Rᵐᵒᵖ`. -/
def opIdeal (I : Ideal R) (h : RightClosed I) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {y | y.unop ∈ I}
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem I
  smul_mem' c _ hy := h _ hy c.unop

@[simp] theorem mem_opIdeal {I : Ideal R} {h : RightClosed I} {y : Rᵐᵒᵖ} :
    y ∈ opIdeal I h ↔ y.unop ∈ I := Iff.rfl

theorem toAddSubmonoid_opIdeal (I : Ideal R) (h : RightClosed I) :
    (opIdeal I h).toAddSubmonoid =
      I.toAddSubmonoid.map (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom := by
  ext y
  simp only [Submodule.mem_toAddSubmonoid, AddSubmonoid.mem_map]
  constructor
  · intro hy
    exact ⟨y.unop, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- An independent family of two-sided ideals stays independent as a family of right ideals. -/
theorem iSupIndep_opIdeal {ι : Type*} (I : ι → Ideal R) (h : ∀ i, RightClosed (I i))
    (hind : iSupIndep I) : iSupIndep fun i => opIdeal (I i) (h i) := by
  rw [iSupIndep_def] at hind ⊢
  intro i
  rw [Submodule.disjoint_def]
  intro y hy hy'
  have hmem : y.unop ∈ ⨆ (j) (_ : j ≠ i), I j := by
    rw [← Submodule.mem_toAddSubmonoid, Submodule.iSup_toAddSubmonoid] at hy'
    simp only [Submodule.iSup_toAddSubmonoid, toAddSubmonoid_opIdeal] at hy'
    rw [← Submodule.mem_toAddSubmonoid]
    simp only [Submodule.iSup_toAddSubmonoid]
    simp only [← AddSubmonoid.map_iSup] at hy'
    obtain ⟨x, hx, rfl⟩ := AddSubmonoid.mem_map.mp hy'
    exact hx
  have := (Submodule.disjoint_def.mp (hind i)) _ hy hmem
  simpa using congrArg MulOpposite.op this

end DartLean.FPFSocle
