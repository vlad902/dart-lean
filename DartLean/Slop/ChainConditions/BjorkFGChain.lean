module

public import DartLean.Slop.Modules.Coherent
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

/-! # Björk's theorem: DCC on cyclic submodules ⟹ DCC on finitely generated submodules

C. Faith, *Algebra II: Ring Theory*, Grundlehren 191, Springer 1976, **Theorem 22.30 (Björk)**
(J.-E. Björk, *Rings satisfying a minimum condition on principal ideals*, J. Reine Angew. Math.
236 (1969) 112–119): if a module `M` satisfies the descending chain condition on cyclic
submodules, then it satisfies the descending chain condition on finitely generated submodules.

* `IsDCCCyclic A M` — DCC on cyclic submodules, in sequence form (`f (n+1) ∈ A ∙ f n`).
* `Bjork.dccFG_of_isDCCCyclic` — Björk's theorem (Zorn on submodules all of whose f.g. submodules
  satisfy DCC; a minimal cyclic module `A y ⊄ L` over a maximal such `L`; Faith's Sublemmas 2–3).
* `Bjork.isDCCCyclic_op_of_isDCCPrincipalRight` — Bass's DCC on principal right ideals of `R` is
  `IsDCCCyclic Rᵐᵒᵖ Rᵐᵒᵖ`; with `IsLeftPerfectRing.isDCCPrincipalRight` this gives Faith 18.27.5
  (Björk): a left perfect ring has DCC on f.g. right ideals.
* `Bjork.fg_leftAnnihilator_finset` — over a left coherent ring, left annihilators of finite sets
  are finitely generated.
* `Bjork.P_89_left_of_coherent_op_of_isDCCPrincipalRight` — **right coherent + DCC on principal
  right ideals (e.g. left perfect) ⟹ ACC on left annihilators** (`P_89.left`).
-/

namespace DartLean

universe u v

section Cyclic

variable (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module A M]

/-- DCC on cyclic submodules of `M`, in sequence form: a chain `A f₀ ⊇ A f₁ ⊇ ⋯` (written as
`f (n+1) ∈ A ∙ f n`) stabilises. -/
def IsDCCCyclic : Prop :=
  ∀ f : ℕ → M, (∀ n, f (n + 1) ∈ A ∙ f n) → ∃ n, ∀ m, n ≤ m → f n ∈ A ∙ f m

end Cyclic

namespace Bjork

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- Strict inclusion of cyclic submodules, on generators. -/
def CycLT (A : Type u) [Ring A] {M : Type v} [AddCommGroup M] [Module A M] (y' y : M) : Prop :=
  y' ∈ A ∙ y ∧ y ∉ A ∙ y'

theorem wellFounded_cycLT (h : IsDCCCyclic A M) : WellFounded (CycLT A (M := M)) := by
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
  obtain ⟨n, hn⟩ := h f (fun n => (hf n).1)
  exact (hf n).2 (hn (n + 1) (Nat.le_succ n))

/-- `L` has DCC on finitely generated submodules (sequence form). -/
def DCCFGBelow (L : Submodule A M) : Prop :=
  ∀ g : ℕ → Submodule A M, (∀ n, (g n).FG) → (∀ n, g (n + 1) ≤ g n) → g 0 ≤ L →
    ∃ N, ∀ n, N ≤ n → g n = g N

theorem DCCFGBelow.tail {L : Submodule A M} (hL : DCCFGBelow L) {g : ℕ → Submodule A M}
    (hfg : ∀ n, (g n).FG) (hg : ∀ n, g (n + 1) ≤ g n) {N₀ : ℕ} (hN₀ : g N₀ ≤ L) :
    ∃ N, ∀ n, N ≤ n → g n = g N := by
  obtain ⟨N, hN⟩ := hL (fun k => g (N₀ + k)) (fun k => hfg _) (fun k => hg _) (by simpa using hN₀)
  refine ⟨N₀ + N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := hN (N + k) (Nat.le_add_right _ _)
  rwa [← add_assoc] at this

/-- **Cutting lemma** (Faith's Sublemma 2, second half): if `N` is finitely generated, `y ∈ N` and
`N ≤ A y ⊔ X`, then `N = A y ⊔ E` for a finitely generated `E ≤ X ⊓ N`. -/
theorem exists_fg_cut {N X : Submodule A M} (hN : N.FG) {y : M} (hy : y ∈ N)
    (hle : N ≤ A ∙ y ⊔ X) :
    ∃ E : Submodule A M, E.FG ∧ E ≤ X ∧ E ≤ N ∧ N = A ∙ y ⊔ E := by
  classical
  obtain ⟨s, rfl⟩ := hN
  have hc : ∀ g ∈ s, ∃ c : A, g - c • y ∈ X := by
    intro g hg
    obtain ⟨u, hu, x, hx, hux⟩ := Submodule.mem_sup.1 (hle (Submodule.subset_span hg))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    exact ⟨c, by rw [← hux]; simpa using hx⟩
  choose! c hc using hc
  refine ⟨Submodule.span A ↑(s.image fun g => g - c g • y), ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
    exact hc g hg
  · rw [Submodule.span_le]
    intro z hz
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
    exact Submodule.sub_mem _ (Submodule.subset_span hg) (Submodule.smul_mem _ _ hy)
  · refine le_antisymm ?_ (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hy) ?_)
    · rw [Submodule.span_le]
      intro g hg
      have : g = c g • y + (g - c g • y) := by abel
      rw [SetLike.mem_coe, this]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
        (Submodule.subset_span (Finset.mem_image_of_mem _ hg))
    · rw [Submodule.span_le]
      intro z hz
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hz
      exact Submodule.sub_mem _ (Submodule.subset_span hg) (Submodule.smul_mem _ _ hy)

theorem dccFGBelow_bot : DCCFGBelow (⊥ : Submodule A M) := by
  intro g _ hg h0
  refine ⟨0, fun n _ => ?_⟩
  have hanti : Antitone g := antitone_nat_of_succ_le hg
  have h0' : g 0 = ⊥ := le_bot_iff.1 h0
  exact le_antisymm (hanti (Nat.zero_le n)) (h0'.le.trans bot_le)

theorem dccFGBelow_sSup {c : Set (Submodule A M)} (hc : ∀ L ∈ c, DCCFGBelow L)
    (hchain : IsChain (· ≤ ·) c) (hne : c.Nonempty) : DCCFGBelow (sSup c) := by
  intro g hfg hg h0
  obtain ⟨L, hLc, hL⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le _).1
      ((Submodule.fg_iff_compact _).1 (hfg 0)) c hne hchain.directedOn h0
  exact hc L hLc g hfg hg hL

/-- **Björk's theorem** (Faith, *Algebra II*, Thm 22.30): DCC on cyclic submodules implies DCC on
finitely generated submodules. -/
theorem dccFG_of_isDCCCyclic (h : IsDCCCyclic A M) : DCCFGBelow (⊤ : Submodule A M) := by
  classical
  obtain ⟨L, -, hLs, hLmax⟩ := zorn_le_nonempty₀ {L : Submodule A M | DCCFGBelow L}
    (fun c hcs hchain y hy => ⟨sSup c, dccFGBelow_sSup hcs hchain ⟨y, hy⟩,
      fun z hz => le_sSup hz⟩) ⊥ dccFGBelow_bot
  have hLs : DCCFGBelow L := hLs
  by_cases hLtop : L = ⊤
  · exact hLtop ▸ hLs
  exfalso
  obtain ⟨y₀, -, hy₀⟩ := (IsConcreteLE.lt_iff_le_and_exists.1 (lt_top_iff_ne_top.2 hLtop)).2
  have hwf := wellFounded_cycLT h
  obtain ⟨y, hyL, hymin⟩ := hwf.has_min {y | y ∉ L} ⟨y₀, hy₀⟩
  have hymin' : ∀ y', y' ∉ L → y' ∈ A ∙ y → y ∈ A ∙ y' := fun y' h1 h2 => by
    by_contra h3; exact hymin y' h1 ⟨h2, h3⟩
  -- Key fact: every `z ∈ A y ⊔ L` outside `L` regenerates `y` modulo `L`.
  have K : ∀ z ∈ A ∙ y ⊔ L, z ∉ L → ∃ a : A, a • z - y ∈ L := by
    intro z hz hzL
    obtain ⟨u, hu, x', hx', rfl⟩ := Submodule.mem_sup.1 hz
    have huL : u ∉ L := fun hu' => hzL (L.add_mem hu' hx')
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hymin' u huL hu)
    refine ⟨a, ?_⟩
    rw [smul_add, ha, add_sub_cancel_left]
    exact L.smul_mem _ hx'
  have hsupL : ∀ y', y' - y ∈ L → A ∙ y' ⊔ L = A ∙ y ⊔ L := by
    intro y' hy'
    have h1 : y' ∈ A ∙ y ⊔ L := by
      have : y' = y + (y' - y) := by abel
      rw [this]; exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self y) hy'
    have h2 : y ∈ A ∙ y' ⊔ L := by
      have : y = y' + -(y' - y) := by abel
      rw [this]; exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self y') (L.neg_mem hy')
    exact le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 h1) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 h2) le_sup_right)
  -- Sublemma 2.
  have S2 : ∀ N : Submodule A M, N.FG → N ≤ A ∙ y ⊔ L → ¬ N ≤ L →
      ∃ y' ∈ N, y' - y ∈ L ∧ ∃ E : Submodule A M, E.FG ∧ E ≤ L ∧ N = A ∙ y' ⊔ E := by
    intro N hN hNle hNL
    obtain ⟨z, hzN, hzL⟩ := Set.not_subset.1 hNL
    obtain ⟨a, ha⟩ := K z (hNle hzN) hzL
    refine ⟨a • z, N.smul_mem _ hzN, ha, ?_⟩
    obtain ⟨E, hE, hEX, -, hEq⟩ := exists_fg_cut hN (N.smul_mem a hzN)
      (hNle.trans (hsupL _ ha).ge)
    exact ⟨E, hE, hEX, hEq⟩
  -- `A y ⊔ L` has DCC on f.g. submodules.
  have hnew : DCCFGBelow (A ∙ y ⊔ L) := by
    intro g hfg hg h0
    by_cases hcase : ∃ N₀, g N₀ ≤ L
    · obtain ⟨N₀, hN₀⟩ := hcase
      exact hLs.tail hfg hg hN₀
    push Not at hcase
    have hanti : Antitone g := antitone_nat_of_succ_le hg
    have hgle : ∀ n, g n ≤ A ∙ y ⊔ L := fun n => (hanti (Nat.zero_le n)).trans h0
    let Cand : ℕ → M → Prop := fun n y' => y' - y ∈ L ∧ y' ∈ g n ∧
      ∃ E : Submodule A M, E.FG ∧ E ≤ L ∧ g n = A ∙ y' ⊔ E
    have hCne : ∀ n, {y' | Cand n y'}.Nonempty := by
      intro n
      obtain ⟨y', hy'N, hy', E, hE⟩ := S2 (g n) (hfg n) (hgle n) (hcase n)
      exact ⟨y', hy', hy'N, E, hE⟩
    choose yy hyyC hyymin using fun n => hwf.has_min {y' | Cand n y'} (hCne n)
    -- Sublemma 3.
    have S3 : ∀ n (X : Submodule A M), X ≤ L → g n = A ∙ yy n ⊔ X →
        g n = A ∙ yy (n + 1) ⊔ X := by
      intro n X hXL hgX
      have hy1 : yy (n + 1) ∈ g n := hg n (hyyC (n + 1)).2.1
      rw [hgX] at hy1
      obtain ⟨u, hu, ξ, hξ, hux⟩ := Submodule.mem_sup.1 hy1
      have huy : u - y ∈ L := by
        have : u - y = (yy (n + 1) - y) - ξ := by rw [← hux]; abel
        rw [this]; exact L.sub_mem (hyyC (n + 1)).1 (hXL hξ)
      have hun : yy n ∈ g n := (hyyC n).2.1
      have hug : u ∈ g n := by
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hu
        exact (g n).smul_mem _ hun
      have huL : u ∉ L := fun h' => hyL (by
        have := L.sub_mem h' huy; rwa [sub_sub_cancel] at this)
      have huyL : u ∈ A ∙ y ⊔ L := by
        rw [← hsupL u huy]
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self (R := A) u)
      obtain ⟨a, ha⟩ := K u huyL huL
      have hm : yy n - a • u ∈ L := by
        have : yy n - a • u = (yy n - y) - (a • u - y) := by abel
        rw [this]; exact L.sub_mem (hyyC n).1 ha
      obtain ⟨E, hEfg, hEL, hgE⟩ := (hyyC n).2.2
      have hCu : Cand n u := by
        refine ⟨huy, hug, A ∙ (yy n - a • u) ⊔ E, (Submodule.fg_span_singleton _).sup hEfg,
          sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hm) hEL, le_antisymm ?_ ?_⟩
        · conv_lhs => rw [hgE]
          refine sup_le ?_ (le_sup_right.trans le_sup_right)
          rw [Submodule.span_singleton_le_iff_mem]
          have hmem : a • u + (yy n - a • u) ∈ A ∙ u ⊔ (A ∙ (yy n - a • u) ⊔ E) :=
            Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
              (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          rwa [add_sub_cancel] at hmem
        · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hug) (sup_le ?_ ?_)
          · exact (Submodule.span_singleton_le_iff_mem _ _).2
              ((g n).sub_mem hun ((g n).smul_mem _ hug))
          · rw [hgE]; exact le_sup_right
      have hyu : yy n ∈ A ∙ u := by
        by_contra hcon; exact hyymin n u hCu ⟨hu, hcon⟩
      refine le_antisymm ?_ ?_
      · conv_lhs => rw [hgX]
        refine sup_le ?_ le_sup_right
        rw [Submodule.span_singleton_le_iff_mem]
        have hu' : u ∈ A ∙ yy (n + 1) ⊔ X := by
          rw [show u = yy (n + 1) + -ξ by rw [← hux]; abel]
          exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self (R := A) (yy (n + 1)))
            (X.neg_mem hξ)
        exact (Submodule.span_singleton_le_iff_mem _ _).2 hu' hyu
      · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (hg n (hyyC (n + 1)).2.1)) ?_
        rw [hgX]; exact le_sup_right
    -- The descending sequence of complements `Σ n`.
    let P : ℕ → Submodule A M → Prop := fun n E => E.FG ∧ E ≤ L ∧ g n = A ∙ yy n ⊔ E
    have hstep : ∀ n E, P n E → ∃ E', E' ≤ E ∧ P (n + 1) E' := by
      rintro n E ⟨hEfg, hEL, hgE⟩
      have h1 := S3 n E hEL hgE
      obtain ⟨E', hE'fg, hE'E, -, hE'eq⟩ := exists_fg_cut (hfg (n + 1)) (hyyC (n + 1)).2.1
        ((hg n).trans h1.le)
      exact ⟨E', hE'E, hE'fg, hE'E.trans hEL, hE'eq⟩
    choose st hst_le hst_P using hstep
    obtain ⟨E₀, hE₀⟩ : ∃ E, P 0 E := (hyyC 0).2.2
    let sig : (n : ℕ) → {E // P n E} := fun n => Nat.rec ⟨E₀, hE₀⟩
      (fun k ih => ⟨st k ih.val ih.property, hst_P k ih.val ih.property⟩) n
    have hsigucc : ∀ n, ((sig (n + 1)).val : Submodule A M) ≤ (sig n).val := fun n =>
      hst_le n (sig n).val (sig n).property
    obtain ⟨N, hN⟩ := hLs (fun n => (sig n).val) (fun n => (sig n).property.1) hsigucc (sig 0).property.2.1
    have hstep' : ∀ n, N ≤ n → g (n + 1) = g n := by
      intro n hn
      have e1 := (sig n).property.2.2
      have e2 := (sig (n + 1)).property.2.2
      have e3 : (sig (n + 1)).val = (sig n).val := (hN (n + 1) (by omega)).trans (hN n hn).symm
      rw [e2, e3, ← S3 n _ (sig n).property.2.1 e1, e1]
    refine ⟨N, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hstep' k hk, ih]
  have := hLmax hnew le_sup_right
  exact hyL (this (Submodule.mem_sup_left (Submodule.mem_span_singleton_self y)))

/-- Björk's theorem, usable form: an antitone sequence of finitely generated submodules of a
module with DCC on cyclic submodules is eventually constant. -/
theorem exists_eq_of_isDCCCyclic (h : IsDCCCyclic A M) {g : ℕ → Submodule A M}
    (hfg : ∀ n, (g n).FG) (hg : ∀ n, g (n + 1) ≤ g n) : ∃ N, ∀ n, N ≤ n → g n = g N :=
  dccFG_of_isDCCCyclic h g hfg hg le_top

end Bjork

namespace Bjork

variable {R : Type u} [Ring R]

/-- Bass's DCC on principal right ideals of `R` is DCC on cyclic submodules of `Rᵐᵒᵖ`. -/
theorem isDCCCyclic_op_of_isDCCPrincipalRight (h : IsDCCPrincipalRight R) :
    IsDCCCyclic Rᵐᵒᵖ Rᵐᵒᵖ := by
  intro f hf
  obtain ⟨n, hn⟩ := h (fun n => (f n).unop) (fun n => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hf n)
    exact ⟨a.unop, by rw [← ha, smul_eq_mul, MulOpposite.unop_mul]⟩)
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨r, hr⟩ := hn m hm
  exact Submodule.mem_span_singleton.2 ⟨MulOpposite.op r, by
    rw [smul_eq_mul]; apply MulOpposite.unop_injective; simp [hr]⟩

/-- Over a left coherent ring, the left annihilator of a finite set is finitely generated: by
induction, `l(F ∪ {s})` is the kernel of `l(F) → l(F) s`, `x ↦ x s`, whose target is a f.g. —
hence finitely presented — left ideal. -/
theorem fg_leftAnnihilator_finset (hcoh : IsLeftCoherentRing R) (F : Finset R) :
    (leftAnnihilator (F : Set R)).FG := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have : leftAnnihilator ((∅ : Finset R) : Set R) = ⊤ := by ext; simp
    rw [this]; exact Module.Finite.fg_top
  | insert s F _ ih =>
    have : Module.Finite R (leftAnnihilator (F : Set R)) := Module.Finite.iff_fg.2 ih
    let φ : leftAnnihilator (F : Set R) →ₗ[R] R :=
      (LinearMap.toSpanSingleton R R s).comp (leftAnnihilator (F : Set R)).subtype
    have hφ : ∀ y, φ y = (y : R) * s := fun y => rfl
    have hrange : (LinearMap.range φ).FG := by
      rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _
    have : Module.FinitePresentation R (LinearMap.range φ) := hcoh _ hrange
    have hker := Module.FinitePresentation.fg_ker φ.rangeRestrict φ.surjective_rangeRestrict
    have heq : leftAnnihilator ((insert s F : Finset R) : Set R) =
        (LinearMap.ker φ.rangeRestrict).map (leftAnnihilator (F : Set R)).subtype := by
      ext x
      rw [Submodule.mem_map, Finset.coe_insert, mem_leftAnnihilator]
      constructor
      · intro hx
        refine ⟨⟨x, fun t ht => hx t (Set.mem_insert_of_mem _ ht)⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        ext
        simp only [LinearMap.codRestrict_apply, ZeroMemClass.coe_zero]
        exact (hφ _).trans (hx s (Set.mem_insert _ _))
      · rintro ⟨y, hy, rfl⟩
        rw [LinearMap.mem_ker] at hy
        have h1 : φ y = 0 := congrArg Subtype.val hy
        rw [hφ] at h1
        intro t ht
        rcases (Set.mem_insert_iff.1 ht) with rfl | ht
        · exact h1
        · exact y.property t ht
    rw [heq]; exact hker.map _

/-- **Right coherent + DCC on principal right ideals ⟹ ACC on left annihilators.**

Work in `A = Rᵐᵒᵖ`, where right ideals of `R` are left ideals and right annihilators of `R` are
left annihilators.  `A` is left coherent and (Björk) has DCC on f.g. left ideals; left annihilators
of finite sets are f.g. (`fg_leftAnnihilator_finset`), so a minimal one among `l(F)`, `F ⊆ S`
finite, equals `l(S)`: every left annihilator of `A` is f.g., and they satisfy DCC.  Transported
back, right annihilators of `R` satisfy DCC, i.e. left annihilators of `R` satisfy ACC. -/
theorem P_89_left_of_coherent_op_of_isDCCPrincipalRight (hcoh : IsLeftCoherentRing Rᵐᵒᵖ)
    (hdcc : IsDCCPrincipalRight R) : P_89.left R := by
  classical
  have hc := isDCCCyclic_op_of_isDCCPrincipalRight hdcc
  -- Every left annihilator of `A = Rᵐᵒᵖ` is f.g.
  have hfgS : ∀ S : Set Rᵐᵒᵖ, (leftAnnihilator S).FG := by
    intro S
    let r : Finset Rᵐᵒᵖ → Finset Rᵐᵒᵖ → Prop := fun F' F =>
      leftAnnihilator (F' : Set Rᵐᵒᵖ) < leftAnnihilator (F : Set Rᵐᵒᵖ)
    have hwf : WellFounded r := by
      refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
      obtain ⟨N, hN⟩ := exists_eq_of_isDCCCyclic hc
        (g := fun n => leftAnnihilator (f n : Set Rᵐᵒᵖ))
        (fun n => fg_leftAnnihilator_finset hcoh _) (fun n => (hf n).le)
      exact (hf N).ne ((hN (N + 1) (Nat.le_succ N)).trans rfl)
    obtain ⟨F, hFS, hFmin⟩ := hwf.has_min {F : Finset Rᵐᵒᵖ | (F : Set Rᵐᵒᵖ) ⊆ S} ⟨∅, by simp⟩
    have heq : leftAnnihilator S = leftAnnihilator (F : Set Rᵐᵒᵖ) := by
      refine le_antisymm (leftAnnihilator_antitone hFS) fun x hx s hs => ?_
      have hsub : ((insert s F : Finset Rᵐᵒᵖ) : Set Rᵐᵒᵖ) ⊆ S := by
        simpa [Set.insert_subset_iff] using ⟨hs, hFS⟩
      have hle : leftAnnihilator ((insert s F : Finset Rᵐᵒᵖ) : Set Rᵐᵒᵖ) ≤
          leftAnnihilator (F : Set Rᵐᵒᵖ) := leftAnnihilator_antitone (by simp)
      have heq' := (eq_of_le_of_not_lt hle (hFmin _ hsub))
      rw [← heq'] at hx
      exact hx s (by simp)
    rw [heq]; exact fg_leftAnnihilator_finset hcoh F
  -- ACC on left annihilators of `R`.
  intro f hann hmono
  let S : ℕ → Set Rᵐᵒᵖ := fun n => MulOpposite.op '' f n
  obtain ⟨N, hN⟩ := exists_eq_of_isDCCCyclic hc (g := fun n => leftAnnihilator (S n))
    (fun n => hfgS _) (fun n => leftAnnihilator_antitone (Set.image_mono (hmono n)))
  refine ⟨N, fun a ha => ?_⟩
  obtain ⟨X, hX⟩ := hann N
  rw [hX]
  intro x hx
  -- `op x` lies in `l_A(S N) = l_A(S (N+1))`.
  have hxN : MulOpposite.op x ∈ leftAnnihilator (S N) := by
    rintro _ ⟨b, hb, rfl⟩
    rw [hX] at hb
    apply MulOpposite.unop_injective
    simp [hb x hx]
  rw [← hN (N + 1) (Nat.le_succ N)] at hxN
  have := hxN (MulOpposite.op a) ⟨a, ha, rfl⟩
  simpa using congrArg MulOpposite.unop this

end Bjork

end DartLean
