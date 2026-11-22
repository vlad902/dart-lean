module

public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import Mathlib.RingTheory.Finiteness.Cofinite

@[expose] public section

universe u

namespace DartLean

/-! # `T_100907` — left serial ∧ right self-injective ⟹ left linearly compact

**Proof** (no literature source found; DaRT's publications and the held linear-compactness papers
were searched).

1. *Algebraic compactness* (`exists_solution_of_injective`; Warfield, *Purity and algebraic
   compactness for modules*, Pacific J. Math. 28 (1969), Thm 2, for injective modules).  If `R_R`
   is injective, every finitely solvable system of linear equations over `R_R`, in any number of
   unknowns, is solvable: the relations define a map on a submodule of a free module, finite
   solvability makes it well defined, and injectivity extends it.  For congruences modulo
   finitely generated left ideals, `x - cₖ ∈ Σ_g R g` is the linear equation
   `x - Σ_g w_g g = cₖ` in `R_R`, so such a system is solvable (`exists_solution_fg`).
2. *Relative step* (`relLC_of_chain`).  Let `B ≤ C` be left ideals with `B` finitely generated
   and the interval `[B, C]` a chain.  A finitely solvable system `x ≡ cᵢ (mod Nᵢ)`,
   `B ≤ Nᵢ ≤ C`, is solved by `cᵢ` if some `Nᵢ` is least.  Otherwise, for every `i` there is `j`
   with `Nⱼ < Nᵢ`, and `z ∈ Nᵢ ∖ Nⱼ` gives the finitely generated `L = B + Rz` with
   `Nⱼ ≤ L ≤ Nᵢ`.  The system of all congruences `x ≡ cⱼ (mod B + Rz)` with `Nⱼ ≤ B + Rz` is
   finitely solvable, hence solvable by step 1, and its solution solves the original system.
3. *Extensions* (`RelLC.trans`, Zelinsky's argument relativized).
4. Write `R = ⊕ fᵢ` with uniserial `fᵢ`.  Finitely many summands suffice, each is finitely
   generated (a direct summand), and adding a uniserial summand to `B = ⊕_{i ∈ t} fᵢ` gives an
   interval `[B, B ⊕ fᵢ]` that is a chain (modular law).  Induct with steps 2 and 3.

Only "`R_R` is algebraically compact" and "`_R R` is a finite sum of uniserial left ideals with
finitely generated partial sums" are used. -/

namespace SerialInjectiveLC

/-- **Algebraic compactness of an injective module** (here `S` over itself): a finitely solvable
system of linear equations `∑ⱼ aₖⱼ yⱼ = mₖ` in arbitrarily many unknowns is solvable. -/
theorem exists_solution_of_injective {S : Type u} [Ring S] [Module.Injective S S]
    {κ J : Type u} (a : κ → J →₀ S) (m : κ → S)
    (hfin : ∀ s : Finset κ, ∃ y : J → S, ∀ k ∈ s, Finsupp.linearCombination S y (a k) = m k) :
    ∃ y : J → S, ∀ k, Finsupp.linearCombination S y (a k) = m k := by
  classical
  let Λ : (κ →₀ S) →ₗ[S] (J →₀ S) := Finsupp.linearCombination S a
  let ψ : (κ →₀ S) →ₗ[S] S := Finsupp.linearCombination S m
  have hker : LinearMap.ker Λ ≤ LinearMap.ker ψ := by
    intro t ht
    rw [LinearMap.mem_ker] at ht ⊢
    obtain ⟨y, hy⟩ := hfin t.support
    have h1 : Finsupp.linearCombination S y (Λ t) = ψ t := by
      simp only [Λ, ψ]
      rw [Finsupp.apply_linearCombination]
      simp only [Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun k hk => ?_
      simp [Function.comp, hy k hk]
    rw [← h1, ht, map_zero]
  let K : Submodule S (κ →₀ S) := LinearMap.ker Λ
  let Λ' : ((κ →₀ S) ⧸ K) →ₗ[S] (J →₀ S) := K.liftQ Λ le_rfl
  let ψ' : ((κ →₀ S) ⧸ K) →ₗ[S] S := K.liftQ ψ hker
  have hΛ' : Function.Injective Λ' := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  obtain ⟨h, hh⟩ := Module.Injective.out (R := S) (Q := S) Λ' hΛ' ψ'
  refine ⟨fun j => h (Finsupp.single j 1), fun k => ?_⟩
  have e1 : Finsupp.linearCombination S (fun j => h (Finsupp.single j 1)) = h := by
    ext j; simp
  rw [e1]
  have := hh (Submodule.Quotient.mk (Finsupp.single k 1))
  simpa [Λ', ψ', Λ, ψ] using this

variable {R : Type u} [Ring R]

/-- If `R_R` is injective, a finitely solvable system of congruences modulo finitely generated
left ideals is solvable. -/
theorem exists_solution_fg [Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ] {κ : Type u} (L : κ → Ideal R)
    (hL : ∀ k, (L k).FG) (c : κ → R)
    (hfin : ∀ s : Finset κ, ∃ x, ∀ k ∈ s, x - c k ∈ L k) : ∃ x, ∀ k, x - c k ∈ L k := by
  classical
  choose G hG using hL
  let a : κ → Option (Σ k : κ, {g : R // g ∈ G k}) →₀ Rᵐᵒᵖ := fun k =>
    Finsupp.single none 1 -
      ∑ g ∈ (G k).attach, Finsupp.single (some ⟨k, g⟩) (MulOpposite.op (g : R))
  have hev : ∀ (y : Option (Σ k : κ, {g : R // g ∈ G k}) → Rᵐᵒᵖ) k,
      Finsupp.linearCombination Rᵐᵒᵖ y (a k) =
        y none - ∑ g ∈ (G k).attach, MulOpposite.op (g : R) * y (some ⟨k, g⟩) := by
    intro y k
    simp [a, map_sub, map_sum, Finsupp.linearCombination_single]
  have hfin' : ∀ s : Finset κ, ∃ y : Option (Σ k : κ, {g : R // g ∈ G k}) → Rᵐᵒᵖ,
      ∀ k ∈ s, Finsupp.linearCombination Rᵐᵒᵖ y (a k) = MulOpposite.op (c k) := by
    intro s
    obtain ⟨x, hx⟩ := hfin s
    have hcoef : ∀ k, ∃ f : R → R, x - c k ∈ L k → ∑ g ∈ G k, f g • g = x - c k := by
      intro k
      by_cases hk : x - c k ∈ L k
      · rw [← hG k] at hk
        obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hk
        exact ⟨f, fun _ => hf⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose f hf using hcoef
    refine ⟨fun j => Option.elim j (MulOpposite.op x) (fun p => MulOpposite.op (f p.1 p.2)),
      fun k hk => ?_⟩
    rw [hev]
    apply MulOpposite.unop_injective
    have := hf k (hx k hk)
    rw [← Finset.sum_attach] at this
    simp only [MulOpposite.unop_sub, Finset.unop_sum, MulOpposite.unop_mul,
      MulOpposite.unop_op, Option.elim, smul_eq_mul] at this ⊢
    rw [this]; abel
  obtain ⟨y, hy⟩ :=
    exists_solution_of_injective (S := Rᵐᵒᵖ) a (fun k => MulOpposite.op (c k)) hfin'
  refine ⟨(y none).unop, fun k => ?_⟩
  have h := congrArg MulOpposite.unop ((hev y k).symm.trans (hy k))
  simp only [MulOpposite.unop_sub, Finset.unop_sum, MulOpposite.unop_mul,
    MulOpposite.unop_op] at h
  have : (y none).unop - c k = ∑ g ∈ (G k).attach, (y (some ⟨k, g⟩)).unop * (g : R) := by
    rw [← h]; abel
  rw [this, ← hG k]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span g.property)

/-- Relative linear compactness of the interval `[B, C]` of left ideals: every finitely solvable
system of congruences modulo left ideals between `B` and `C` is solvable. -/
def RelLC (B C : Ideal R) : Prop :=
  ∀ (ι : Type u) (N : ι → Ideal R) (c : ι → R), (∀ i, B ≤ N i) → (∀ i, N i ≤ C) →
    (∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c i ∈ N i) → ∃ x, ∀ i, x - c i ∈ N i

/-- Zelinsky's extension argument, relativized: `[A, B]` and `[B, C]` relatively linearly compact
give `[A, C]`. -/
theorem RelLC.trans {A B C : Ideal R} (hAB : A ≤ B) (hBC : B ≤ C) (h1 : RelLC A B)
    (h2 : RelLC B C) : RelLC A C := by
  classical
  intro ι N c hA hC hfin
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => isEmptyElim i⟩
  choose xs hxs using hfin
  let p : Finset ι → R := fun s => xs (insert i₀ s)
  let Ps : Finset ι → Ideal R := fun s => ⨅ i ∈ insert i₀ s, N i
  have hmemPs : ∀ s w, w ∈ Ps s ↔ ∀ i ∈ insert i₀ s, w ∈ N i := fun s w => by
    simp only [Ps, Submodule.mem_iInf]
  have hanti : ∀ s u : Finset ι, s ⊆ u → Ps u ≤ Ps s := fun s u hsu w hw =>
    (hmemPs _ _).mpr fun i hi => (hmemPs _ _).mp hw i (Finset.insert_subset_insert i₀ hsu hi)
  have hsub : ∀ s u : Finset ι, s ⊆ u → p u - p s ∈ Ps s := fun s u hsu =>
    (hmemPs _ _).mpr fun i hi => by
      have : p u - p s = (p u - c i) - (p s - c i) := by abel
      rw [this]
      exact sub_mem (hxs _ i (Finset.insert_subset_insert i₀ hsu hi)) (hxs _ i hi)
  have hPsC : ∀ s, Ps s ≤ C := fun s w hw =>
    hC i₀ ((hmemPs _ _).mp hw i₀ (Finset.mem_insert_self _ _))
  have hAPs : ∀ s, A ≤ Ps s := fun s w hw => (hmemPs _ _).mpr fun i _ => hA i hw
  obtain ⟨y, hy⟩ := h2 (Finset ι) (fun s => Ps s ⊔ B) p (fun _ => le_sup_right)
    (fun s => sup_le (hPsC s) hBC)
    (fun S => ⟨p (S.sup id), fun s hs =>
      Submodule.mem_sup_left (hsub s _ (Finset.le_sup (f := id) hs))⟩)
  have hd : ∀ s, ∃ d ∈ B, y - d - p s ∈ Ps s := fun s => by
    obtain ⟨n, hn, b, hb, hnb⟩ := Submodule.mem_sup.mp (hy s)
    refine ⟨b, hb, ?_⟩
    rwa [sub_right_comm, ← hnb, add_sub_cancel_right]
  choose d hdB hdP using hd
  obtain ⟨z, hz⟩ := h1 (Finset ι) (fun s => Ps s ⊓ B) d (fun s => le_inf (hAPs s) hAB)
    (fun _ => inf_le_right)
    (fun S => ⟨d (S.sup id), fun s hs => by
      refine Submodule.mem_inf.mpr ⟨?_, B.sub_mem (hdB _) (hdB _)⟩
      have hsu : s ⊆ S.sup id := Finset.le_sup (f := id) hs
      have : d (S.sup id) - d s = (y - d s - p s) - (y - d (S.sup id) - p (S.sup id)) -
          (p (S.sup id) - p s) := by abel
      rw [this]
      exact sub_mem (sub_mem (hdP s) (hanti _ _ hsu (hdP _))) (hsub _ _ hsu)⟩)
  refine ⟨y - z, fun i => ?_⟩
  let si : Finset ι := {i}
  have hi : i ∈ insert i₀ si := by simp [si]
  have e1 := (hmemPs _ _).mp (hdP si) i hi
  have e2 := (hmemPs _ _).mp (Submodule.mem_inf.mp (hz si)).1 i hi
  have e3 := hxs (insert i₀ si) i hi
  have : y - z - c i = (y - d si - p si) - (z - d si) + (p si - c i) := by abel
  rw [this]
  exact add_mem (sub_mem e1 e2) e3

/-- **The relative step**: if `R_R` is injective, `B` is finitely generated and the interval
`[B, C]` is a chain, then `[B, C]` is relatively linearly compact. -/
theorem relLC_of_chain [Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ] {B C : Ideal R} (hB : B.FG)
    (hchain : ∀ N N' : Ideal R, B ≤ N → N ≤ C → B ≤ N' → N' ≤ C → N ≤ N' ∨ N' ≤ N) :
    RelLC B C := by
  classical
  intro ι N c hBN hC hfin
  have hpair : ∀ i j, N j ≤ N i → c j - c i ∈ N i := fun i j hji => by
    obtain ⟨x, hx⟩ := hfin ({i, j} : Finset ι)
    have hi := hx i (by simp)
    have hj := hx j (by simp)
    have : c j - c i = (x - c i) - (x - c j) := by abel
    rw [this]; exact sub_mem hi (hji hj)
  by_cases hmin : ∃ i, ∀ j, N i ≤ N j
  · obtain ⟨i, hi⟩ := hmin
    exact ⟨c i, fun j => hpair j i (hi j)⟩
  push Not at hmin
  obtain ⟨x, hx⟩ := exists_solution_fg (κ := {q : ι × R // N q.1 ≤ B ⊔ Ideal.span {q.2}})
    (fun q => B ⊔ Ideal.span {q.val.2}) (fun q => Submodule.FG.sup hB (Submodule.fg_span_singleton _))
    (fun q => c q.val.1) (fun s => by
      obtain ⟨x, hx⟩ := hfin (s.image fun q => q.val.1)
      exact ⟨x, fun q hq => q.property (hx _ (Finset.mem_image_of_mem _ hq))⟩)
  refine ⟨x, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hmin i
  obtain ⟨z, hzi, hzj⟩ := IsConcreteLE.not_le_iff_exists.mp hj
  have hLC : B ⊔ Ideal.span {z} ≤ C :=
    sup_le ((hBN i).trans (hC i)) ((Ideal.span_singleton_le_iff_mem _).mpr (hC i hzi))
  have hLi : B ⊔ Ideal.span {z} ≤ N i :=
    sup_le (hBN i) ((Ideal.span_singleton_le_iff_mem _).mpr hzi)
  have hjL : N j ≤ B ⊔ Ideal.span {z} := by
    rcases hchain _ _ le_sup_left hLC (hBN j) (hC j) with h | h
    · exact absurd (h (Submodule.mem_sup_right (Ideal.mem_span_singleton_self z))) hzj
    · exact h
  have e1 := hLi (hx ⟨(j, z), hjL⟩)
  have e2 := hpair i j (hjL.trans hLi)
  have : x - c i = (x - c j) + (c j - c i) := by abel
  rw [this]
  exact add_mem e1 e2

/-- **Left serial ∧ right self-injective ⟹ left linearly compact.** -/
theorem P_170_left_of_P_77_left_of_P_80_right (h77 : P_77.left R) (h80 : P_80.right R) :
    P_170.left R := by
  classical
  have hinj : Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := h80
  obtain ⟨ι, f, hind, htop, hchain⟩ := h77
  have hfg : ∀ i, (f i).FG := fun i => by
    have hc : IsCompl (f i) (⨆ (j) (_ : j ≠ i), f j) :=
      ⟨hind i, codisjoint_iff.mpr (by rw [← iSup_split_single, htop])⟩
    exact Submodule.CoFG.fg_of_isCompl hc.symm Submodule.CoFG.of_finite
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (htop ▸ Submodule.mem_top (x := (1 : R)))
  have hs' : (⨆ i ∈ s, f i) = ⊤ := (Ideal.eq_top_iff_one _).mpr hs
  have key : ∀ t : Finset ι, (⨆ i ∈ t, f i).FG ∧ RelLC (⊥ : Ideal R) (⨆ i ∈ t, f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      exact ⟨Submodule.fg_bot, relLC_of_chain Submodule.fg_bot
        fun N N' _ h2 h3 _ => Or.inl (h2.trans h3)⟩
    | insert i t hi ih =>
      rw [Finset.iSup_insert]
      obtain ⟨hfgt, hrel⟩ := ih
      refine ⟨Submodule.FG.sup (hfg i) hfgt, RelLC.trans bot_le le_sup_right hrel (relLC_of_chain hfgt ?_)⟩
      have eq : ∀ N : Ideal R, (⨆ j ∈ t, f j) ≤ N → N ≤ f i ⊔ ⨆ j ∈ t, f j →
          N = (⨆ j ∈ t, f j) ⊔ (f i ⊓ N) := fun N hN hNC => by
        rw [← sup_inf_assoc_of_le _ hN, sup_comm, inf_eq_right.mpr hNC]
      intro N N' hN hNC hN' hN'C
      rw [eq N hN hNC, eq N' hN' hN'C]
      rcases hchain i (f i ⊓ N) (f i ⊓ N') inf_le_left inf_le_left with h | h
      · exact Or.inl (sup_le_sup_left h _)
      · exact Or.inr (sup_le_sup_left h _)
  have hrel := (key s).2
  rw [hs'] at hrel
  intro κ N c hfin
  exact hrel κ N c (fun _ => bot_le) (fun _ => le_top) hfin

end SerialInjectiveLC

variable {R : Type u} [Ring R]

/-- **T_100907** (DaRT side codes `2 ∧ 3 ⟹ 2`): *left serial ∧ right self-injective ⟹ left linearly
compact*. -/
@[dart_ring_theorem]
theorem T_100907 : P_77.left R ∧ P_80.right R → P_170.left R :=
  fun ⟨h77, h80⟩ => SerialInjectiveLC.P_170_left_of_P_77_left_of_P_80_right h77 h80

/-- Mirror of **T_100907**: *right serial ∧ left self-injective ⟹ right linearly compact*. -/
theorem T_100907_mirror : P_77.right R ∧ P_80.left R → P_170.right R := fun ⟨h77, h80⟩ =>
  SerialInjectiveLC.P_170_left_of_P_77_left_of_P_80_right (R := Rᵐᵒᵖ) h77
    ((RingProperty.left_iff_right_op (P := P_80) R).mp h80)

end DartLean
