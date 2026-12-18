module

public import DartLean.Slop.RingTheorems.T_102273.Duals
public import DartLean.Slop.ChainConditions.BassPrincipalLeft
public import DartLean.Slop.Radicals.SemilocalMaxIdeals
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.SimpleRing.Congr

/-! # T_102273: full top support forces Bézout

Part of the formalization of `T_102273` (left hereditary right quasi-continuous rings are right
semi-Noetherian), the Bézout step (step 5 in the docstring of `T_102273.lean`) of this project's
own proof; no published source is known. As in `Duals.lean`, `A` is the opposite ring, a right
hereditary **left** Ore domain with division ring of left fractions `Q A`.

`isBezout_of_trace_eq_top`: if `A` is moreover semilocal (`P_24`) and every nonzero finitely
generated left ideal `P` has trace ideal `trace P = ⊤`, then every finitely generated left ideal
is principal (`IsBezout A`).

Ingredients (namespace `DartLean.HeredOre.Bezout`):

* **Tops and multiplicities.** For a maximal two-sided ideal `M` and an `A`-module `X`,
  `top M X = X ⧸ M X` is a module over the simple Artinian ring `A ⧸ M`, so it is a finite power
  of the unique simple `A ⧸ M`-module (Mathlib's Wedderburn–Artin isotypic API) when `X` is
  finitely generated (`exists_simple`). Its length `mu M X` is therefore finite
  (`exists_mu_eq`), additive on powers (`mu_pi`), and a larger top maps onto a smaller one
  (`exists_surjective_top`).
* **Lifting.** By the Chinese remainder theorem for the finitely many maximal two-sided ideals
  (`exists_crt`, `surjective_pi_top`) and projectivity, surjections of all tops lift to a map
  `X → Y` that is surjective modulo every `M Y`; it is surjective because the annihilator of a
  simple module over a semilocal ring is a maximal two-sided ideal (`isCoatom_annIdeal`,
  `eq_top_of_forall_sup`).
* **Coordinate generator lemma** (`smul_top_ne_top`): a nonzero finitely generated `Z ⊆ Aⁿ` has a
  nonzero coordinate image `I`, and `trace I = ⊤` forbids `I = M I`, hence `Z ≠ M Z`.
* **Comparison** (`nonempty_linearEquiv_of_mu`): if `mu M (Aᵇ) ≤ mu M (Pᵃ)` for all `M`, with
  equality at one `M₀`, then the lifted surjection `Pᵃ → Aᵇ` splits and its kernel `Z` has
  `Z = M₀ Z`, so `Z = 0` and `Pᵃ ≅ Aᵇ`.
* **Rank over `Q A`** (`eq_of_linearEquiv`): `Pᵃ ≅ Aᵇ` gives mutually inverse `a × b` and `b × a`
  matrices over the division ring `Q A` (every functional on `P` is right multiplication by an
  element of `Q A`), so `a = b`.
-/

@[expose] public section

universe u v

namespace DartLean.HeredOre

open Semilocal

namespace Bezout

open Submodule

variable {A : Type u} [Ring A]

/-- The top `X ⧸ M X` of a module at a two-sided ideal `M`. -/
abbrev top (M : TwoSidedIdeal A) (X : Type v) [AddCommGroup X] [Module A X] : Type v :=
  X ⧸ (M.asIdeal • (⊤ : Submodule A X))

/-- The multiplicity `length (X ⧸ M X)` of the top of `X` at `M`. -/
noncomputable def mu (M : TwoSidedIdeal A) (X : Type v) [AddCommGroup X] [Module A X] : ℕ∞ :=
  Module.length A (top M X)

theorem length_top_eq (M : TwoSidedIdeal A) (X : Type v) [AddCommGroup X] [Module A X] :
    Module.length A (top M X) = Module.length (A ⧸ M.asIdeal) (top M X) := by
  let f := (Module.isTorsionBySet_quotient_ideal_smul X M.asIdeal).semilinearMap
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f Function.bijective_id)]

/-- The quotient by a maximal two-sided ideal of a semilocal ring is simple Artinian. -/
theorem isSimpleRing_isArtinianRing (h24 : P_24 A) {M : TwoSidedIdeal A} (hM : IsCoatom M) :
    IsSimpleRing (A ⧸ M.asIdeal) ∧ IsArtinianRing (A ⧸ M.asIdeal) := by
  obtain ⟨hs, ha⟩ := isSimpleRing_quotient h24 hM
  let φ : M.ringCon.Quotient →+* A ⧸ M.asIdeal :=
    M.ringCon.lift (Ideal.Quotient.mk M.asIdeal) fun x y hxy => by
      change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y
      rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.rel_iff]
      exact hxy
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨M.ringCon.mk' x, rfl⟩
  have : Nontrivial (A ⧸ M.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr fun h => hM.1 (by
    ext x; simp [← TwoSidedIdeal.mem_asIdeal, h])
  exact ⟨IsSimpleRing.of_surjective φ hs hφ, hφ.isArtinianRing⟩

/-- Over a maximal two-sided ideal `M` of a semilocal ring, the tops of all finitely generated
modules are finite powers of one simple `A ⧸ M`-module. -/
theorem exists_simple (h24 : P_24 A) {M : TwoSidedIdeal A} (hM : IsCoatom M) :
    ∃ T : Ideal (A ⧸ M.asIdeal), IsSimpleModule (A ⧸ M.asIdeal) T ∧
      ∀ (X : Type v) [AddCommGroup X] [Module A X] [Module.Finite A X],
        ∃ n : ℕ, Nonempty (top M X ≃ₗ[A ⧸ M.asIdeal] (Fin n → T)) := by
  obtain ⟨hs, ha⟩ := isSimpleRing_isArtinianRing h24 hM
  obtain ⟨T, hT⟩ := IsAtomic.exists_atom (Ideal (A ⧸ M.asIdeal))
  rw [← isSimpleModule_iff_isAtom] at hT
  refine ⟨T, hT, fun X _ _ _ => ?_⟩
  have : Module.Finite (A ⧸ M.asIdeal) (top M X) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ M.asIdeal) _
  exact ((IsSimpleRing.isIsotypic (A ⧸ M.asIdeal) (A ⧸ M.asIdeal)).isIsotypicOfType
    (top M X) T).linearEquiv_fun

theorem mu_eq_of_equiv {M : TwoSidedIdeal A} {X : Type v} [AddCommGroup X] [Module A X]
    {T : Ideal (A ⧸ M.asIdeal)} [IsSimpleModule (A ⧸ M.asIdeal) T] {n : ℕ}
    (e : top M X ≃ₗ[A ⧸ M.asIdeal] (Fin n → T)) : mu M X = n := by
  rw [mu, length_top_eq, e.length_eq, Module.length_pi, Module.length_eq_one, mul_one,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

theorem exists_mu_eq (h24 : P_24 A) {M : TwoSidedIdeal A} (hM : IsCoatom M) (X : Type v)
    [AddCommGroup X] [Module A X] [Module.Finite A X] : ∃ n : ℕ, mu M X = n := by
  obtain ⟨T, hT, H⟩ := exists_simple.{u, v} h24 hM
  obtain ⟨n, ⟨e⟩⟩ := H X
  exact ⟨n, mu_eq_of_equiv e⟩

/-- **Comparison of tops**: at a maximal two-sided ideal of a semilocal ring, a top of larger
length maps onto a top of smaller length. -/
theorem exists_surjective_top (h24 : P_24 A) {M : TwoSidedIdeal A} (hM : IsCoatom M)
    (X Y : Type v) [AddCommGroup X] [Module A X] [Module.Finite A X] [AddCommGroup Y]
    [Module A Y] [Module.Finite A Y] (h : mu M Y ≤ mu M X) :
    ∃ g : top M X →ₗ[A] top M Y, Function.Surjective g := by
  obtain ⟨T, hT, H⟩ := exists_simple.{u, v} h24 hM
  obtain ⟨n, ⟨eX⟩⟩ := H X
  obtain ⟨m, ⟨eY⟩⟩ := H Y
  rw [mu_eq_of_equiv eX, mu_eq_of_equiv eY, Nat.cast_le] at h
  let g : top M X →ₗ[A ⧸ M.asIdeal] top M Y := eY.symm.toLinearMap ∘ₗ
    LinearMap.funLeft (A ⧸ M.asIdeal) T (Fin.castLE h) ∘ₗ eX.toLinearMap
  refine ⟨g.restrictScalars A, ?_⟩
  exact eY.symm.surjective.comp ((LinearMap.funLeft_surjective_of_injective (A ⧸ M.asIdeal) T _
    (Fin.castLE_injective h)).comp eX.surjective)

theorem map_smul_top_equiv (I : Ideal A) {X Y : Type*} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) :
    (I • (⊤ : Submodule A X)).map (e : X →ₗ[A] Y) = I • ⊤ := by
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

theorem mu_congr (M : TwoSidedIdeal A) {X Y : Type v} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) : mu M X = mu M Y :=
  (Submodule.Quotient.equiv _ _ e (map_smul_top_equiv _ e)).length_eq

theorem smul_top_pi (I : Ideal A) (ι : Type*) [Finite ι] (X : Type*)
    [AddCommGroup X] [Module A X] :
    I • (⊤ : Submodule A (ι → X)) = Submodule.pi Set.univ fun _ => I • (⊤ : Submodule A X) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (Submodule.smul_le.mpr fun r hr x _ i _ => ?_) fun x hx => ?_
  · exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : Pi.single i (x i) ∈ (I • (⊤ : Submodule A X)).map (LinearMap.single A (fun _ => X) i) :=
      ⟨x i, hx i (Set.mem_univ i), rfl⟩
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

theorem mu_pi (M : TwoSidedIdeal A) (n : ℕ) (X : Type v) [AddCommGroup X] [Module A X] :
    mu M (Fin n → X) = n * mu M X := by
  classical
  let Φ : (Fin n → X) →ₗ[A] (Fin n → top M X) :=
    LinearMap.pi fun i => (M.asIdeal • ⊤ : Submodule A X).mkQ ∘ₗ LinearMap.proj i
  have hΦ : Function.Surjective Φ := fun y => by
    choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
    exact ⟨x, funext hx⟩
  have hker : LinearMap.ker Φ = M.asIdeal • ⊤ := by
    rw [smul_top_pi]
    ext x
    simp [Φ, Submodule.mem_pi, funext_iff, Submodule.Quotient.mk_eq_zero]
  rw [mu, ← (Submodule.quotEquivOfEq _ _ hker).length_eq,
    (LinearMap.quotKerEquivOfSurjective Φ hΦ).length_eq, Module.length_pi,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, mu]

/-- The annihilator `{a | a Y ⊆ N}` of `Y ⧸ N`, as a two-sided ideal. -/
def annIdeal {Y : Type v} [AddCommGroup Y] [Module A Y] (N : Submodule A Y) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a | ∀ y, a • y ∈ N} (fun y => by simp) (fun ha hb y => by
      rw [add_smul]; exact add_mem (ha y) (hb y)) (fun ha y => by rw [neg_smul]; exact neg_mem (ha y))
    (fun {x _} hb y => by rw [mul_smul]; exact N.smul_mem x (hb y))
    (fun {_ y} ha m => by rw [mul_smul]; exact ha _)

theorem mem_annIdeal {Y : Type v} [AddCommGroup Y] [Module A Y] {N : Submodule A Y} {a : A} :
    a ∈ annIdeal N ↔ ∀ y, a • y ∈ N :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The annihilator of a simple module over a semilocal ring is a maximal two-sided ideal. -/
theorem isCoatom_annIdeal (h24 : P_24 A) {Y : Type v} [AddCommGroup Y] [Module A Y]
    {N : Submodule A Y} (hN : IsCoatom N) : IsCoatom (annIdeal N) := by
  refine isCoatom_of_prime h24 (fun h => hN.1 ?_) (fun a b hab => ?_) fun j hj => ?_
  · refine eq_top_iff.mpr fun y _ => ?_
    have h1 : (1 : A) ∈ annIdeal N := h ▸ TwoSidedIdeal.mem_top A
    have := mem_annIdeal.mp h1 y
    rwa [one_smul] at this
  · by_contra h
    rw [not_or, mem_annIdeal, mem_annIdeal] at h
    push Not at h
    obtain ⟨⟨y₁, hy₁⟩, ⟨y₀, hy₀⟩⟩ := h
    have hsup : N ⊔ Submodule.span A {b • y₀} = ⊤ :=
      hN.2 _ (lt_of_le_of_ne le_sup_left fun he =>
        hy₀ (he ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : y₁ ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    refine hy₁ ?_
    rw [smul_add, smul_smul, smul_smul]
    exact add_mem (N.smul_mem a hn) (mem_annIdeal.mp (hab c) y₀)
  · rw [TwoSidedIdeal.mem_asIdeal, mem_annIdeal]
    intro y
    exact sInf_le (show N ∈ {m | IsCoatom m} from hN)
      (Ring.jacobson_smul_top_le A Y (Submodule.smul_mem_smul hj Submodule.mem_top))

/-- A form of Nakayama's lemma: a submodule of a finitely generated module over a semilocal ring
that is supplemented by `M Y` for every maximal two-sided ideal `M` is everything. -/
theorem eq_top_of_forall_sup (h24 : P_24 A) {Y : Type v} [AddCommGroup Y] [Module A Y]
    [Module.Finite A Y] (N : Submodule A Y)
    (hN : ∀ M : TwoSidedIdeal A, IsCoatom M → N ⊔ M.asIdeal • ⊤ = ⊤) : N = ⊤ := by
  by_contra hNt
  obtain ⟨N', hN', hNN'⟩ := (IsCoatomic.eq_top_or_exists_le_coatom N).resolve_left hNt
  have hle : N ⊔ (annIdeal N').asIdeal • ⊤ ≤ N' :=
    sup_le hNN' (Submodule.smul_le.mpr fun r hr y _ =>
      mem_annIdeal.mp (TwoSidedIdeal.mem_asIdeal.mp hr) y)
  rw [hN _ (isCoatom_annIdeal h24 hN')] at hle
  exact hN'.1 (top_le_iff.mp hle)

/-- **Chinese remainder element**: for a maximal two-sided ideal `M` of a semilocal ring there is
`e ≡ 1 (mod M)` lying in every other maximal two-sided ideal. -/
theorem exists_crt (h24 : P_24 A) {M : TwoSidedIdeal A} (hM : IsCoatom M) :
    ∃ e : A, 1 - e ∈ M ∧ ∀ M' : TwoSidedIdeal A, IsCoatom M' → M' ≠ M → e ∈ M' := by
  classical
  let s := (finite_coatoms h24).toFinset.erase M
  have key : ∀ t : Finset (TwoSidedIdeal A), (∀ M' ∈ t, IsCoatom M' ∧ M' ≠ M) →
      ¬ t.inf id ≤ M := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ h => hM.1 (top_le_iff.mp h)
    | insert a t _ ih =>
      intro ht h
      rw [Finset.inf_insert] at h
      rcases le_or_le_of_inf_le_of_isCoatom hM h with h | h
      · obtain ⟨ha, hne⟩ := ht a (Finset.mem_insert_self a t)
        rcases ha.le_iff.mp h with h' | h'
        · exact hM.1 h'
        · exact hne h'.symm
      · exact ih (fun M' hM' => ht M' (Finset.mem_insert_of_mem hM')) h
  obtain ⟨m, hm, e, he, hme⟩ := exists_add_eq_one_of_isCoatom hM (key s fun M' hM' => by
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hM'
    exact ⟨hM'.2, hM'.1⟩)
  refine ⟨e, by rwa [← hme, add_sub_cancel_right], fun M' hM' hne => ?_⟩
  have : M' ∈ s := by rw [Finset.mem_erase, Set.Finite.mem_toFinset]; exact ⟨hne, hM'⟩
  exact Finset.inf_le (f := id) this he

/-- Over a semilocal ring, `Y → ∏_M Y ⧸ M Y` (over the maximal two-sided ideals `M`) is
surjective. -/
theorem surjective_pi_top (h24 : P_24 A) (Y : Type v) [AddCommGroup Y] [Module A Y] :
    Function.Surjective (LinearMap.pi fun M : {M : TwoSidedIdeal A | IsCoatom M} =>
      (M.val.asIdeal • ⊤ : Submodule A Y).mkQ) := by
  classical
  have : Fintype {M : TwoSidedIdeal A | IsCoatom M} := (finite_coatoms h24).fintype
  intro y
  choose x hx using fun M : {M : TwoSidedIdeal A | IsCoatom M} =>
    Submodule.mkQ_surjective _ (y M)
  choose e he using fun M : {M : TwoSidedIdeal A | IsCoatom M} => exists_crt h24 M.property
  refine ⟨∑ M, e M • x M, funext fun M₀ => ?_⟩
  rw [LinearMap.pi_apply, ← hx M₀, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀), add_sub_right_comm,
    show e M₀ • x M₀ - x M₀ = -((1 - e M₀) • x M₀) by rw [sub_smul, one_smul, neg_sub]]
  refine add_mem ?_ (Submodule.sum_mem _ fun M hM => Submodule.smul_mem_smul ?_ Submodule.mem_top)
  · exact neg_mem (Submodule.smul_mem_smul (TwoSidedIdeal.mem_asIdeal.mpr (he M₀).1)
      Submodule.mem_top)
  · exact TwoSidedIdeal.mem_asIdeal.mpr ((he M).2 M₀ M₀.property fun h =>
      (Finset.mem_erase.mp hM).1 (Subtype.ext h.symm))

/-- **Lifting tops**: surjections of tops at every maximal two-sided ideal lift to a surjection
`X → Y` when `X` is projective and `Y` finitely generated. -/
theorem exists_surjective_of_tops (h24 : P_24 A) {X Y : Type v} [AddCommGroup X] [Module A X]
    [Module.Projective A X] [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
    (g : ∀ M : TwoSidedIdeal A, IsCoatom M → top M X →ₗ[A] top M Y)
    (hg : ∀ M hM, Function.Surjective (g M hM)) : ∃ f : X →ₗ[A] Y, Function.Surjective f := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _
    (LinearMap.pi fun M : {M : TwoSidedIdeal A | IsCoatom M} =>
      g M.val M.property ∘ₗ (M.val.asIdeal • ⊤ : Submodule A X).mkQ) (surjective_pi_top h24 Y)
  refine ⟨f, LinearMap.range_eq_top.mp (eq_top_of_forall_sup h24 _ fun M hM => ?_)⟩
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x', hx'⟩ := hg M hM (Submodule.Quotient.mk y)
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x'
  have h := congr_fun (LinearMap.congr_fun hf x) ⟨M, hM⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply] at h
  rw [← h, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx'
  have := Submodule.sub_mem_sup (LinearMap.mem_range_self f x) hx'
  rwa [sub_sub_cancel] at this

section Generator

variable [OreLocalization.OreSet (nonZeroDivisors A)]

/-- If `I = M • I` for a two-sided ideal `M`, then the trace ideal of `I` lies in `M`. -/
theorem trace_le_of_le_smul {I : Ideal A} {M : TwoSidedIdeal A} (hIM : I ≤ M.asIdeal • I) :
    trace I ≤ M.asIdeal := by
  refine Ideal.span_le.mpr fun x ⟨p, hp, q, hq, hx⟩ => ?_
  have key : ∃ y ∈ M.asIdeal, ι y = ι p * q := by
    refine Submodule.smul_induction_on (p := fun p => ∃ y ∈ M.asIdeal, ι y = ι p * q)
      (hIM hp) (fun m hm p' hp' => ?_) fun a b ⟨ya, hya, ha⟩ ⟨yb, hyb, hb⟩ => ?_
    · obtain ⟨c, hc⟩ := hq p' hp'
      refine ⟨m * c, ?_, by rw [map_mul, hc, smul_eq_mul, map_mul, mul_assoc]⟩
      rw [TwoSidedIdeal.mem_asIdeal] at hm ⊢
      exact M.mul_mem_right _ _ hm
    · exact ⟨ya + yb, add_mem hya hyb, by rw [map_add, ha, hb, map_add, add_mul]⟩
  obtain ⟨y, hy, hy'⟩ := key
  rwa [SetLike.mem_coe, ι_injective (hx.trans hy'.symm)]

/-- **Coordinate generator lemma**: if every nonzero finitely generated left ideal has trace `⊤`,
then a nonzero finitely generated submodule `Z` of a free module `Aⁿ` satisfies `M Z ≠ Z` for
every maximal two-sided ideal `M`. -/
theorem smul_top_ne_top (hgen : ∀ P : Ideal A, P.FG → P ≠ ⊥ → trace P = ⊤)
    {M : TwoSidedIdeal A} (hM : IsCoatom M) {Z : Type v} [AddCommGroup Z] [Module A Z]
    [Module.Finite A Z] [Nontrivial Z] {n : ℕ} (i : Z →ₗ[A] (Fin n → A))
    (hi : Function.Injective i) : M.asIdeal • (⊤ : Submodule A Z) ≠ ⊤ := by
  intro hZ
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  have hiz : i z ≠ 0 := by simpa using hi.ne hz
  obtain ⟨j, hj⟩ : ∃ j, i z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hiz (funext h)
  let φ : Z →ₗ[A] A := LinearMap.proj j ∘ₗ i
  have hIfg : (LinearMap.range φ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map φ
  have hI0 : LinearMap.range φ ≠ ⊥ := fun h => hj (by
    have : φ z ∈ LinearMap.range φ := ⟨z, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact this)
  have hIM : LinearMap.range φ ≤ M.asIdeal • LinearMap.range φ := by
    have : (⊤ : Submodule A Z).map φ = M.asIdeal • (⊤ : Submodule A Z).map φ := by
      rw [← Submodule.map_smul'', hZ]
    rw [LinearMap.range_eq_map]
    exact this.le
  have h1 : (1 : A) ∈ M.asIdeal :=
    trace_le_of_le_smul hIM ((hgen _ hIfg hI0).symm ▸ Submodule.mem_top)
  exact hM.1 ((TwoSidedIdeal.one_mem_iff M).mp (TwoSidedIdeal.mem_asIdeal.mp h1))

/-- **Comparison of powers**: if the tops of `Aᵇ` are at most those of `Pᵃ` everywhere, with
equality at one maximal two-sided ideal, then `Pᵃ ≅ Aᵇ`. A surjection `Pᵃ → Aᵇ` is lifted from the
tops; it splits, and its kernel has zero top at the place of equality, so it vanishes by the
coordinate generator lemma. -/
theorem nonempty_linearEquiv_of_mu (h71 : P_71.left A) (h24 : P_24 A)
    (hgen : ∀ P : Ideal A, P.FG → P ≠ ⊥ → trace P = ⊤) {P : Ideal A} (hfg : P.FG) (a b : ℕ)
    (hle : ∀ M : TwoSidedIdeal A, IsCoatom M → mu M (Fin b → A) ≤ mu M (Fin a → P))
    {M₀ : TwoSidedIdeal A} (hM₀ : IsCoatom M₀) (heq : mu M₀ (Fin b → A) = mu M₀ (Fin a → P)) :
    Nonempty ((Fin a → P) ≃ₗ[A] (Fin b → A)) := by
  have : Module.Projective A P := h71 P hfg
  have : Module.Finite A P := Module.Finite.iff_fg.mpr hfg
  choose g hg using fun M (hM : IsCoatom M) =>
    exists_surjective_top.{u, u} h24 hM (Fin a → P) (Fin b → A) (hle M hM)
  obtain ⟨f, hf⟩ := exists_surjective_of_tops h24 g hg
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hfs : ∀ y, f (s y) = y := fun y => LinearMap.congr_fun hs y
  -- the projection onto the kernel
  let π : (Fin a → P) →ₗ[A] LinearMap.ker f :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ f) fun x => by simp [hfs]
  have hπ : ∀ z : LinearMap.ker f, π z = z := fun z => Subtype.ext (by
    simp [π, LinearMap.mem_ker.mp z.property])
  refine ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp ?_, hf⟩⟩
  by_contra hker
  have : Nontrivial (LinearMap.ker f) := Submodule.nontrivial_iff_ne_bot.mpr hker
  have : Module.Finite A (LinearMap.ker f) :=
    Module.Finite.of_surjective π fun z => ⟨z, hπ z⟩
  let i : LinearMap.ker f →ₗ[A] (Fin a → A) :=
    (LinearMap.pi fun k => P.subtype ∘ₗ LinearMap.proj k) ∘ₗ (LinearMap.ker f).subtype
  have hi : Function.Injective i := fun z w hzw => Subtype.ext (funext fun k => Subtype.ext
    (congr_fun hzw k))
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (smul_top_ne_top hgen hM₀ i hi))
  -- the induced map of tops at `M₀` is surjective between modules of the same finite length
  let fbar : top M₀ (Fin a → P) →ₗ[A] top M₀ (Fin b → A) :=
    Submodule.mapQ _ _ f (by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top)
  have hfbar : Function.Surjective fbar := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  obtain ⟨n, hn⟩ := exists_mu_eq h24 hM₀ (Fin b → A)
  have hlen := Module.length_eq_add_of_exact _ _ (LinearMap.ker fbar).injective_subtype hfbar
    (LinearMap.exact_subtype_ker_map fbar)
  have hX : Module.length A (top M₀ (Fin a → P)) = n := by rw [← mu, ← heq, hn]
  rw [hX, show Module.length A (top M₀ (Fin b → A)) = n from hn] at hlen
  have h0 : Module.length A (LinearMap.ker fbar) = 0 := by
    generalize Module.length A (LinearMap.ker fbar) = L at hlen ⊢
    induction L using ENat.recTopCoe with
    | top => simp at hlen
    | coe m => norm_cast at hlen ⊢; omega
  have hsub := Module.length_eq_zero_iff.mp h0
  have hzX : ((z : Fin a → P)) ∈ M₀.asIdeal • (⊤ : Submodule A (Fin a → P)) := by
    have hmem : (Submodule.Quotient.mk (z : Fin a → P) : top M₀ (Fin a → P)) ∈
        LinearMap.ker fbar := by
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (f z) = 0
      rw [LinearMap.mem_ker.mp z.property, Submodule.Quotient.mk_zero]
    have := congr_arg Subtype.val (Subsingleton.elim (⟨_, hmem⟩ : LinearMap.ker fbar) 0)
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  refine hz ?_
  rw [← hπ z]
  have : (M₀.asIdeal • (⊤ : Submodule A (Fin a → P))).map π ≤ M₀.asIdeal • ⊤ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact this ⟨_, hzX, rfl⟩

end Generator

section Rank

variable [IsDomain A] [OreLocalization.OreSet (nonZeroDivisors A)]

/-- **Rank over `Q`**: `Pᵃ ≅ Aᵇ` for a nonzero left ideal `P` forces `a = b`. The isomorphism and
its inverse are given by matrices over the division ring `Q A` that are mutually inverse. -/
theorem eq_of_linearEquiv {P : Ideal A} (hP : P ≠ ⊥) {a b : ℕ}
    (e : (Fin a → P) ≃ₗ[A] (Fin b → A)) : a = b := by
  classical
  obtain ⟨p₀, hp₀, hp₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  choose q hq using fun i j => exists_mul_eq_of_linearMap
    (LinearMap.proj j ∘ₗ e.toLinearMap ∘ₗ LinearMap.single A (fun _ : Fin a => P) i)
  let c : Fin b → Fin a → A := fun j l => (e.symm (Pi.single j 1) l : A)
  have h1 : ∀ (x : Fin a → P) j, ι (e x j) = ∑ i, ι (x i : A) * q i j := by
    intro x j
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Finset.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => hq i j (x i)
  have h2 : ∀ (y : Fin b → A) l, (e.symm y l : A) = ∑ j, y j * c j l := by
    intro y l
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (y j) = y j • (Pi.single j 1 : Fin b → A) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
    rfl
  let Qm : Matrix (Fin a) (Fin b) (Q A) := Matrix.of fun i j => q i j
  let Cm : Matrix (Fin b) (Fin a) (Q A) := Matrix.of fun j l => ι (c j l)
  have hQC : Qm * Cm = 1 := by
    refine Matrix.ext fun i l => ?_
    let x : Fin a → P := Pi.single i ⟨p₀, hp₀⟩
    have hx := congr_arg (fun v => ι (v l : A)) (e.symm_apply_apply x)
    rw [h2, map_sum] at hx
    have : ∀ j, ι (e x j) = ι p₀ * q i j := fun j => by
      rw [h1, Finset.sum_eq_single i (fun i' _ hi' => by simp [x, Pi.single_eq_of_ne hi'])
        (by simp)]
      simp [x]
    simp_rw [map_mul, this, mul_assoc, ← Finset.mul_sum] at hx
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine mul_left_cancel₀ (ι_ne_zero hp₀0) (hx.trans ?_)
    by_cases hil : i = l
    · subst hil; simp [x]
    · simp [x, hil]
  have hCQ : Cm * Qm = 1 := by
    refine Matrix.ext fun j m => ?_
    have hy := congr_arg (fun v => ι (v m)) (e.apply_symm_apply (Pi.single j 1))
    rw [h1] at hy
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine hy.trans ?_
    by_cases hjm : j = m
    · subst hjm; simp only [Pi.single_eq_same, map_one, ↓reduceIte]
    · simp [hjm]
  let L : (Fin a → Q A) ≃ₗ[Q A] (Fin b → Q A) :=
    LinearEquiv.ofLinearMap Qm.vecMulLinear Cm.vecMulLinear
      (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul, hCQ])
      (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul, hQC])
  have := L.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

end Rank

end Bezout

variable {A : Type u} [Ring A]

open Bezout in
/-- **Full top support forces Bézout** (the Bézout step of `T_102273`). Let `A` be a semilocal
right hereditary left Ore domain in which every nonzero finitely generated left ideal `P` has
trace ideal `⊤`. Then every finitely generated left ideal of `A` is principal.

Write `p_M`, `r_M` for the lengths of the tops of `P` and `A` at the finitely many maximal
two-sided ideals `M`; both are positive by the coordinate generator lemma. Pick `k` maximizing
`r_M / p_M`. Then `P^{r_k} ≅ A^{p_k}` (`nonempty_linearEquiv_of_mu`), so `r_k = p_k` by rank over
`Q A`, whence `p_M = r_M` for all `M`, and a second application gives `P ≅ A`. -/
theorem isBezout_of_trace_eq_top [IsDomain A] [OreLocalization.OreSet (nonZeroDivisors A)]
    (h70 : P_70.right A) (h24 : P_24 A)
    (hgen : ∀ P : Ideal A, P.FG → P ≠ ⊥ → trace P = ⊤) : IsBezout A := by
  classical
  have h71 := P_71_left_of h70 ⟨inferInstance, ⟨inferInstance⟩⟩
  refine ⟨fun P hfg => ?_⟩
  rcases eq_or_ne P ⊥ with rfl | hP
  · exact ⟨⟨0, by simp⟩⟩
  have : Module.Finite A P := Module.Finite.iff_fg.mpr hfg
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hP
  -- the multiplicities are positive natural numbers
  have hmu : ∀ (X : Type u) [AddCommGroup X] [Module A X] [Module.Finite A X] [Nontrivial X]
      (n : ℕ) (i : X →ₗ[A] (Fin n → A)), Function.Injective i →
      ∀ M : TwoSidedIdeal A, IsCoatom M → ∃ k : ℕ, 0 < k ∧ mu M X = k := by
    intro X _ _ _ _ n i hi M hM
    obtain ⟨k, hk⟩ := exists_mu_eq h24 hM X
    refine ⟨k, Nat.pos_of_ne_zero fun h0 => smul_top_ne_top hgen hM i hi ?_, hk⟩
    rwa [h0, Nat.cast_zero, mu, Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]
      at hk
  choose p hp hpμ using hmu P 1 (LinearMap.pi fun _ => P.subtype)
    fun x y h => Subtype.ext (congr_fun h 0)
  choose r hr hrμ using hmu A 1 (LinearMap.pi fun _ => LinearMap.id) fun x y h => congr_fun h 0
  have hne : {M : TwoSidedIdeal A | IsCoatom M}.Nonempty := by
    obtain ⟨M, hM, -⟩ := exists_isCoatom_ge (I := (⊥ : TwoSidedIdeal A)) fun h => by
      have : (1 : A) ∈ (⊥ : TwoSidedIdeal A) := h ▸ TwoSidedIdeal.mem_top A
      exact one_ne_zero ((TwoSidedIdeal.mem_bot A).mp this)
    exact ⟨M, hM⟩
  obtain ⟨k, hk, hmax⟩ := Set.exists_max_image _
    (fun M => if h : IsCoatom M then (r M h : ℚ) / p M h else 0) (finite_coatoms h24) hne
  have hk' : IsCoatom k := hk
  have hle1 : ∀ (M : TwoSidedIdeal A) (hM : IsCoatom M),
      mu M (Fin (p k hk') → A) ≤ mu M (Fin (r k hk') → P) := by
    intro M hM
    have := hmax M hM
    simp only [hM, hk', ↓reduceDIte] at this
    rw [div_le_div_iff₀ (by exact_mod_cast hp M hM) (by exact_mod_cast hp k hk')] at this
    rw [mu_pi, mu_pi, hrμ M hM, hpμ M hM]
    norm_cast
    have : r M hM * p k hk' ≤ r k hk' * p M hM := by exact_mod_cast this
    linarith
  obtain ⟨e₁⟩ := nonempty_linearEquiv_of_mu h71 h24 hgen hfg _ _ hle1 hk' (by
    rw [mu_pi, mu_pi, hrμ k hk', hpμ k hk', mul_comm])
  have hab := eq_of_linearEquiv hP e₁
  have hpr : ∀ (M : TwoSidedIdeal A) (hM : IsCoatom M), p M hM = r M hM := by
    intro M hM
    have := mu_congr M e₁
    rw [mu_pi, mu_pi, hrμ M hM, hpμ M hM, hab] at this
    exact Nat.eq_of_mul_eq_mul_left (hp k hk') (by exact_mod_cast this)
  obtain ⟨e₂⟩ := nonempty_linearEquiv_of_mu h71 h24 hgen hfg 1 1
    (fun M hM => by rw [mu_pi, mu_pi, hrμ M hM, hpμ M hM, hpr]) hk' (by
      rw [mu_pi, mu_pi, hrμ k hk', hpμ k hk', hpr])
  let e : P ≃ₗ[A] A := (LinearEquiv.funUnique (Fin 1) A P).symm ≪≫ₗ e₂ ≪≫ₗ
    LinearEquiv.funUnique (Fin 1) A A
  refine ⟨⟨(e.symm 1 : A), le_antisymm (fun x hx => ?_) ?_⟩⟩
  · rw [Submodule.mem_span_singleton]
    refine ⟨e ⟨x, hx⟩, ?_⟩
    have := congr_arg Subtype.val (e.symm.map_smul (e ⟨x, hx⟩) 1)
    rw [smul_eq_mul, mul_one, e.symm_apply_apply] at this
    exact this.symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (e.symm 1).property

end DartLean.HeredOre
