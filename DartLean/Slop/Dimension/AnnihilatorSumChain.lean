module

public import DartLean.Slop.Dimension.TwoStepFlatChain
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

/-!
# Infinite weak global dimension from annihilators that are direct sums of principal ideals

Let `B` be a ring with a family of elements `g : L → B` and, for each `u : L`, a nonempty set
`Up u ⊆ L` such that the left annihilator of `g u` is the **internal direct sum** of the principal
left ideals `B · g h`, `h ∈ Up u`:

* `hkill`: `g h * g u = 0` for `h ∈ Up u`;
* `hann`: `b * g u = 0 → b ∈ span {g h | h ∈ Up u}`;
* `hdirect`: a vanishing finite sum `∑ bₖ g hₖ` over distinct `hₖ ∈ Up u` vanishes termwise.

Then `B ⧸ ann(g u) ≅ B g u` has syzygy `ann(g u) ≅ ⊕_{h ∈ Up u} B ⧸ ann(g h)`, so the class of direct
sums `⊕ᵢ B ⧸ ann(g (f i))` is closed under taking syzygies.  If moreover each `B ⧸ ann(g u)` is
not flat (`hbase`: some `v ∈ ann(g u)` has `v ∉ v · ann(g u)`), then `weakGlobalDim B = ⊤`
(`TwoStepFlatChain.Chain.weakGlobalDim_eq_top`).

This is the noncommutative, infinitely-branching form of the periodic-syzygy argument; it is
what monomial relations `s · y_S = 0` (`s ∈ S`) in a free algebra produce.
-/

universe u

open CategoryTheory

namespace DartLean

namespace AnnSumChain

variable {B : Type u} [Ring B] {L : Type u} (g : L → B)

/-- The left annihilator of `g u`. -/
def J (u : L) : Submodule B B := LinearMap.ker (LinearMap.toSpanSingleton B B (g u))

theorem mem_J {u : L} {b : B} : b ∈ J g u ↔ b * g u = 0 := by
  simp [J]

/-- `{c : ι →₀ B | ∀ i, c i ∈ ann (g (f i))}`, the kernel of `B^{(ι)} → ⊕ᵢ B ⧸ ann(g (f i))`. -/
def N {ι : Type u} (f : ι → L) : Submodule B (ι →₀ B) where
  carrier := {c | ∀ i, c i * g (f i) = 0}
  add_mem' {a b} ha hb i := by simp [add_mul, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' r c hc i := by simp [mul_assoc, hc i]

theorem mem_N {ι : Type u} {f : ι → L} {c : ι →₀ B} : c ∈ N g f ↔ ∀ i, c i * g (f i) = 0 :=
  Iff.rfl

/-- The class: modules isomorphic to a nonempty direct sum `⊕ᵢ B ⧸ ann(g (f i))`. -/
def Cls (M : ModuleCat.{u} B) : Prop :=
  ∃ (ι : Type u) (f : ι → L), Nonempty ι ∧ Nonempty (M ≃ₗ[B] (ι →₀ B) ⧸ N g f)

variable {g}

/-- `B ⧸ ann(g u)` is not flat as soon as some `v ∈ ann(g u)` has `v ∉ v · ann(g u)`. -/
theorem not_isFlat_quotient {u : L} {v : B} (hv : v * g u = 0)
    (hvl : ∀ l : B, l * g u = 0 → v * l ≠ v) : ¬ IsFlat B (B ⧸ J g u) := fun h ↦
  GlobalDimNonReduced.not_injective_rightDual_quotient (J g u) ((mem_J g).2 hv)
    (fun l hl ↦ hvl l ((mem_J g).1 hl)) (baer_rightDual_of_isFlat h).injective

/-- A nonempty direct sum of the `B ⧸ ann(g u)` is not flat: it has one of them as a retract. -/
theorem not_isFlat_sum (hbase : ∀ u, ∃ v, v * g u = 0 ∧ ∀ l : B, l * g u = 0 → v * l ≠ v)
    {ι : Type u} (f : ι → L) (i₀ : ι) : ¬ IsFlat B ((ι →₀ B) ⧸ N g f) := by
  classical
  intro hflat
  obtain ⟨v, hv, hvl⟩ := hbase (f i₀)
  apply not_isFlat_quotient hv hvl
  have hp : J g (f i₀) ≤ LinearMap.ker ((N g f).mkQ ∘ₗ Finsupp.lsingle i₀) := by
    intro b hb
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    intro i
    by_cases hi : i = i₀
    · subst hi; simpa using (mem_J g).1 hb
    · simp [Ne.symm hi]
  have hq : N g f ≤ LinearMap.ker ((J g (f i₀)).mkQ ∘ₗ FunLike.evalLinearMap B (ι →₀ B) i₀) := by
    intro c hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, mem_J]
    exact hc i₀
  have hpq : ∀ x, (N g f).liftQ _ hq ((J g (f i₀)).liftQ _ hp x) = x := by
    intro x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [FunLike.evalLinearMap_apply]
  exact @IsFlat.of_retract _ _ _ _ _ _ _ _ hflat _ _ hpq

section Step

variable (g) (Up : L → Set L) {ι : Type u} (f : ι → L)

/-- The index set `{(i, h) | h ∈ Up (f i)}` of the syzygy. -/
abbrev Idx : Type u := {p : ι × L // p.2 ∈ Up (f p.1)}

/-- `B^{(κ)} → B^{(ι)}`, `e_{(i,h)} ↦ g h · e_i`. -/
noncomputable def psi : (Idx Up f →₀ B) →ₗ[B] (ι →₀ B) :=
  Finsupp.linearCombination B (fun p : Idx Up f ↦ Finsupp.single p.val.1 (g p.val.2))

variable {g Up f}

open Classical in
theorem psi_apply (c : Idx Up f →₀ B) (i : ι) :
    psi g Up f c i = ∑ p ∈ c.support, if p.val.1 = i then c p * g p.val.2 else 0 := by
  classical
  simp only [psi, Finsupp.linearCombination_apply, Finsupp.sum, sum_apply,
    _root_.smul_apply, Finsupp.single_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.val.1 = i
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, mul_zero]

theorem psi_mem (hkill : ∀ u, ∀ h ∈ Up u, g h * g u = 0) (c : Idx Up f →₀ B) :
    psi g Up f c ∈ N g f := by
  classical
  intro i
  rw [psi_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with hp
  · rw [mul_assoc, ← hp, hkill _ _ p.property, mul_zero]
  · rw [zero_mul]

theorem le_range_psi (hann : ∀ u (b : B), b * g u = 0 → b ∈ Submodule.span B (g '' Up u)) :
    N g f ≤ LinearMap.range (psi g Up f) := by
  intro c hc
  have hsingle : ∀ i, ∀ x ∈ Submodule.span B (g '' Up (f i)),
      Finsupp.single i x ∈ LinearMap.range (psi g Up f) := by
    intro i x hx
    have hle : Submodule.span B (g '' Up (f i)) ≤
        (LinearMap.range (psi g Up f)).comap (Finsupp.lsingle i) := by
      rw [Submodule.span_le]
      rintro _ ⟨h, hh, rfl⟩
      exact ⟨Finsupp.single (⟨(i, h), hh⟩ : Idx Up f) 1, by
        rw [psi, Finsupp.linearCombination_single, one_smul]; rfl⟩
    exact hle hx
  rw [← Finsupp.sum_single c]
  exact Submodule.finsuppSum_mem _ _ _ _ fun i _ ↦ hsingle i _ (hann _ _ (hc i))

theorem psi_eq_zero_iff
    (hdirect : ∀ u {κ : Type u} (s : Finset κ) (h : κ → L) (b : κ → B), Set.InjOn h s →
      (∀ k ∈ s, h k ∈ Up u) → ∑ k ∈ s, b k * g (h k) = 0 → ∀ k ∈ s, b k * g (h k) = 0)
    (c : Idx Up f →₀ B) :
    psi g Up f c = 0 ↔ c ∈ N g (fun p : Idx Up f ↦ p.val.2) := by
  classical
  rw [mem_N g]
  constructor
  · intro h0 p₀
    have h1 : psi g Up f c p₀.val.1 = 0 := by simp [h0]
    rw [psi_apply, ← Finset.sum_filter] at h1
    by_cases hp₀ : p₀ ∈ c.support
    · have hinj : Set.InjOn (fun p : Idx Up f ↦ p.val.2)
          (c.support.filter fun p ↦ p.val.1 = p₀.val.1 : Finset (Idx Up f)) := by
        intro p hp q hq hpq
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
        exact Subtype.ext (Prod.ext (hp.2.trans hq.2.symm) hpq)
      have hUp : ∀ p ∈ (c.support.filter fun p ↦ p.val.1 = p₀.val.1 : Finset (Idx Up f)),
          p.val.2 ∈ Up (f p₀.val.1) := by
        intro p hp
        have h2 : p.val.1 = p₀.val.1 := (Finset.mem_filter.1 hp).2
        have h3 := p.property
        rw [h2] at h3
        exact h3
      exact hdirect (f p₀.val.1) (c.support.filter fun p ↦ p.val.1 = p₀.val.1) (fun p ↦ p.val.2) c hinj
        hUp h1 p₀ (Finset.mem_filter.2 ⟨hp₀, rfl⟩)
    · rw [Finsupp.notMem_support_iff.1 hp₀, zero_mul]
  · intro h0
    ext i
    rw [psi_apply, FunLike.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs
    · exact h0 p
    · rfl

end Step

/-- **One syzygy step**: `N g f ≅ (κ →₀ B) ⧸ N g f'` for `κ = {(i, h) | h ∈ Up (f i)}`. -/
theorem step (Up : L → Set L) (hne : ∀ u, (Up u).Nonempty)
    (hkill : ∀ u, ∀ h ∈ Up u, g h * g u = 0)
    (hann : ∀ u (b : B), b * g u = 0 → b ∈ Submodule.span B (g '' Up u))
    (hdirect : ∀ u {κ : Type u} (s : Finset κ) (h : κ → L) (b : κ → B), Set.InjOn h s →
      (∀ k ∈ s, h k ∈ Up u) → ∑ k ∈ s, b k * g (h k) = 0 → ∀ k ∈ s, b k * g (h k) = 0)
    {ι : Type u} (f : ι → L) [Nonempty ι] :
    ∃ (κ : Type u) (f' : κ → L), Nonempty κ ∧ Nonempty (N g f ≃ₗ[B] (κ →₀ B) ⧸ N g f') := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨h₀, hh₀⟩ := hne (f i₀)
  have hrange : LinearMap.range (psi g Up f) = N g f :=
    le_antisymm (by rintro _ ⟨c, rfl⟩; exact psi_mem hkill c) (le_range_psi hann)
  have hker : LinearMap.ker (psi g Up f) = N g (fun p : Idx Up f ↦ p.val.2) := by
    ext c; exact psi_eq_zero_iff hdirect c
  have e := ((psi g Up f).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)).symm
  rw [hker] at e
  exact ⟨Idx Up f, fun p ↦ p.val.2, ⟨⟨(i₀, h₀), hh₀⟩⟩, ⟨e⟩⟩

/-- **Infinite weak global dimension from direct-sum annihilators.** -/
theorem weakGlobalDim_eq_top (Up : L → Set L) (hne : ∀ u, (Up u).Nonempty)
    (hkill : ∀ u, ∀ h ∈ Up u, g h * g u = 0)
    (hann : ∀ u (b : B), b * g u = 0 → b ∈ Submodule.span B (g '' Up u))
    (hdirect : ∀ u {κ : Type u} (s : Finset κ) (h : κ → L) (b : κ → B), Set.InjOn h s →
      (∀ k ∈ s, h k ∈ Up u) → ∑ k ∈ s, b k * g (h k) = 0 → ∀ k ∈ s, b k * g (h k) = 0)
    (hbase : ∀ u, ∃ v, v * g u = 0 ∧ ∀ l : B, l * g u = 0 → v * l ≠ v) (u₀ : L) :
    weakGlobalDim B = ⊤ := by
  have hP : TwoStepFlatChain.Chain (Cls g) := by
    refine ⟨fun M ⟨ι, f, ⟨i₀⟩, ⟨e⟩⟩ hM ↦ not_isFlat_sum hbase f i₀ (hM.of_linearEquiv e), ?_⟩
    rintro M ⟨ι, f, hι, ⟨e⟩⟩
    obtain ⟨κ, f', hκ, ⟨e'⟩⟩ := step Up hne hkill hann hdirect f
    obtain ⟨κ', f'', hκ', ⟨e''⟩⟩ := step Up hne hkill hann hdirect f'
    -- `0 → N f' → κ →₀ B → ι →₀ B → M → 0`
    let p₁ : (ι →₀ B) →ₗ[B] M := e.symm.toLinearMap ∘ₗ (N g f).mkQ
    let p₂ : (κ →₀ B) →ₗ[B] (ι →₀ B) := (N g f).subtype ∘ₗ e'.symm.toLinearMap ∘ₗ (N g f').mkQ
    refine ⟨ModuleCat.of B (N g f'), ModuleCat.of B (κ →₀ B), ModuleCat.of B (ι →₀ B),
      (N g f').subtype, p₂, p₁, isFlat_finsupp κ, isFlat_finsupp ι, Subtype.val_injective,
      ?_, ?_, ?_, ⟨κ', f'', hκ', ⟨e''⟩⟩⟩
    · intro x
      simp only [p₂, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap, ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
    · intro y
      simp only [p₁, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        obtain ⟨q, hq⟩ := (e'.symm.surjective.comp (Submodule.mkQ_surjective (N g f')))
          ⟨y, hy⟩
        exact ⟨q, by simp only [p₂, LinearMap.coe_comp, Function.comp_apply,
          Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]; exact congrArg Subtype.val hq⟩
      · rintro ⟨q, rfl⟩
        exact (e'.symm ((N g f').mkQ q)).property
    · exact e.symm.surjective.comp (Submodule.mkQ_surjective _)
  exact hP.weakGlobalDim_eq_top (M := ModuleCat.of B ((PUnit.{u + 1} →₀ B) ⧸ N g fun _ ↦ u₀))
    ⟨PUnit, fun _ ↦ u₀, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩

end AnnSumChain

end DartLean
