module

public import DartLean.Slop.Injectivity.FIInjective
public import DartLean.Slop.Modules.FinitelyCogenerated
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100839` — left simple-injective ∧ ¬ f.g. left socle ⟹ ¬ ACC and ¬ DCC on left annihilators

**Proof.**  Elementary, no literature source.
The left socle `S` is a direct sum of minimal left ideals; if it is not finitely generated there
are infinitely many summands `W₀, W₁, …`.  The projection `pᵢ : S → Wᵢ` is left linear with
simple image, so left simple-injectivity makes it right multiplication by some `cᵢ`.  Pick
`0 ≠ xᵢ ∈ Wᵢ`: then `xⱼ cᵢ = 0` for `j ≠ i` and `xᵢ cᵢ = xᵢ ≠ 0`.  Hence `xⱼ` lies in the left
annihilator `l({cᵢ : i ∈ I})` iff `j ∉ I`.  The left annihilators of `{cᵢ : i > n}` ascend strictly
(`xₙ₊₁` enters at step `n + 1`), and those of `{cᵢ : i < n}` descend strictly (`xₙ` leaves at step
`n + 1`).  So both chain conditions fail on left annihilators (and, by `T_120`, on right
annihilators too).
-/

namespace SISocleAnnihilator

open IdealHomExtension

variable {R : Type u} [Ring R]

/-- In a left simple-injective ring with infinitely generated left socle there are `xᵢ ≠ 0, cᵢ`
(`i : ℕ`) with `xᵢ cᵢ = xᵢ` and `xⱼ cᵢ = 0` for `j ≠ i` (`cᵢ` acts as the projection onto the
`i`-th simple summand of the socle). -/
theorem exists_dual_family_proj (h107 : P_107.left R) (hfg : ¬ (Ring.socle R).FG) :
    ∃ x c : ℕ → R, (∀ i, x i ≠ 0) ∧ (∀ i, x i * c i = x i) ∧ ∀ i j, j ≠ i → x j * c i = 0 := by
  classical
  obtain ⟨s, hind, hsup, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R ↥(Ring.socle R)
  have hinf : s.Infinite := by
    intro hfin
    apply hfg
    have : Module.Finite R ↥(Ring.socle R) := by
      refine Module.finite_def.mpr ?_
      rw [← hsup, sSup_eq_iSup']
      have : Finite s := hfin
      exact Submodule.fg_iSup _ fun p => fg_of_isSimpleModule _ (hsimple p p.property)
    exact Module.Finite.iff_fg.mp this
  set ε : ℕ ↪ s := hinf.natEmbedding with hε
  set W : ℕ → Submodule R ↥(Ring.socle R) := fun n => ((ε n : s) : Submodule R _) with hW
  have hWs : ∀ n, W n ∈ s := fun n => (ε n).property
  have hWinj : ∀ {i j}, W i = W j → i = j := fun h => ε.injective (Subtype.ext h)
  set C : ℕ → Submodule R ↥(Ring.socle R) := fun n => sSup (s \ {W n}) with hC
  have hWC : ∀ n, IsCompl (W n) (C n) := fun n => by
    refine ⟨hind (hWs n), ?_⟩
    rw [codisjoint_iff, ← sSup_insert, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (hWs n), hsup]
  set P : ℕ → Module.End R ↥(Ring.socle R) := fun n => (W n).projection (C n) (hWC n) with hP
  have hWC' : ∀ {i j}, i ≠ j → W i ≤ C j := fun hij =>
    le_sSup ⟨hWs _, fun h => hij (hWinj h)⟩
  -- nonzero elements of the summands
  have hx : ∀ n, ∃ y : ↥(Ring.socle R), y ∈ W n ∧ y ≠ 0 := fun n => by
    have : IsSimpleModule R (W n) := hsimple _ (hWs n)
    have hnt : Nontrivial (W n) := IsSimpleModule.nontrivial R _
    obtain ⟨y, hy⟩ := exists_ne (0 : W n)
    exact ⟨y, y.property, fun h => hy (Subtype.ext h)⟩
  choose y hyW hy0 using hx
  have hPne : ∀ n, P n ≠ 0 := by
    intro n h0
    have := LinearMap.congr_fun h0 (y n)
    rw [hP, Submodule.projection_apply_of_mem_left _ (hyW n)] at this
    exact hy0 n this
  -- each projection is right multiplication by some `c n`
  have hc : ∀ n, ∃ c : R, ∀ z : ↥(Ring.socle R), ((P n z : ↥(Ring.socle R)) : R) = z * c := by
    intro n
    set f : Ring.socle R →ₗ[R] R := (Ring.socle R).subtype ∘ₗ P n with hf
    set W' : Ideal R := (W n).map (Ring.socle R).subtype with hW'
    have hW's : IsSimpleModule R W' :=
      haveI : IsSimpleModule R (W n) := hsimple _ (hWs n)
      IsSimpleModule.congr
        (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) (W n)).symm
    have hle : LinearMap.range f ≤ W' := by
      rintro _ ⟨x, rfl⟩
      exact ⟨P n x, Submodule.projection_apply_mem _ _, rfl⟩
    have hrange : LinearMap.range f = W' := by
      rcases (isSimpleModule_iff_isAtom.mp hW's).le_iff.mp hle with h0 | h1
      · exfalso
        apply hPne n
        ext x
        have : f x = 0 := LinearMap.range_eq_bot.mp h0 ▸ rfl
        simpa [hf] using this
      · exact h1
    obtain ⟨c, hc⟩ := (FIInjective.extends_iff_exists_mul f).mp
      (h107 _ f (by rw [hrange]; exact hW's))
    exact ⟨c, fun z => by simpa [hf] using hc z z.property⟩
  choose c hcP using hc
  refine ⟨fun n => (y n : R), c, fun i h => hy0 i (Subtype.ext h), fun i => ?_,
    fun i j hji => ?_⟩
  · rw [← hcP i, hP]
    simp only
    rw [Submodule.projection_apply_of_mem_left _ (hyW i)]
  · rw [← hcP i]
    have : P i (y j) = 0 :=
      (Submodule.projection_apply_eq_zero_iff (hWC i)).mpr (hWC' hji (hyW j))
    rw [this]
    rfl

/-- In a left simple-injective ring with infinitely generated left socle there are `xᵢ, cᵢ`
(`i : ℕ`) with `xᵢ cᵢ ≠ 0` and `xⱼ cᵢ = 0` for `j ≠ i`. -/
theorem exists_dual_family (h107 : P_107.left R) (hfg : ¬ (Ring.socle R).FG) :
    ∃ x c : ℕ → R, (∀ i, x i * c i ≠ 0) ∧ ∀ i j, j ≠ i → x j * c i = 0 := by
  obtain ⟨x, c, hx0, hxc, hxc'⟩ := exists_dual_family_proj h107 hfg
  exact ⟨x, c, fun i => by rw [hxc i]; exact hx0 i, hxc'⟩

/-- The core of T_100839: both chain conditions on left annihilators fail. -/
theorem not_P_89_left_and_not_P_90_left (h107 : P_107.left R) (hfg : ¬ (Ring.socle R).FG) :
    ¬ P_89.left R ∧ ¬ P_90.left R := by
  obtain ⟨x, c, hii, hij⟩ := exists_dual_family h107 hfg
  -- `x j` lies in the left annihilator of `{c i | p i}` iff `¬ p j`
  have hmem : ∀ (p : ℕ → Prop) (j : ℕ),
      x j ∈ {a : R | ∀ z ∈ {z | ∃ i, p i ∧ z = c i}, a * z = 0} ↔ ¬ p j := by
    intro p j
    constructor
    · intro h hj
      exact hii j (h _ ⟨j, hj, rfl⟩)
    · rintro hj _ ⟨i, hi, rfl⟩
      exact hij i j fun h => hj (h ▸ hi)
  constructor
  · intro h89
    obtain ⟨n, hn⟩ := h89 (fun n => {a : R | ∀ z ∈ {z | ∃ i, n < i ∧ z = c i}, a * z = 0})
      (fun n => ⟨_, rfl⟩) (fun n a ha z ⟨i, hi, hz⟩ => ha z ⟨i, by omega, hz⟩)
    have h1 := (hmem (fun i => n + 1 < i) (n + 1)).mpr (by omega)
    exact (hmem (fun i => n < i) (n + 1)).mp (hn h1) (by omega)
  · intro h90
    obtain ⟨n, hn⟩ := h90 (fun n => {a : R | ∀ z ∈ {z | ∃ i, i < n ∧ z = c i}, a * z = 0})
      (fun n => ⟨_, rfl⟩) (fun n a ha z ⟨i, hi, hz⟩ => ha z ⟨i, by omega, hz⟩)
    have h1 := (hmem (fun i => i < n) n).mpr (by omega)
    exact (hmem (fun i => i < n + 1) n).mp (hn h1) (by omega)

end SISocleAnnihilator

variable {R : Type u} [Ring R]

/-- **T_100839** (matching `T_100839/LOG.yaml`, side codes `2:107 ∧ ¬2:99 ⟹ ¬2:89 ∧ ¬2:90`):
*a left simple-injective ring with infinitely generated left socle has neither ACC nor DCC on left
annihilators.* -/
@[dart_ring_theorem]
theorem T_100839 : P_107.left R ∧ ¬ P_99.left R → ¬ P_89.left R ∧ ¬ P_90.left R :=
  fun ⟨h107, h99⟩ => SISocleAnnihilator.not_P_89_left_and_not_P_90_left h107 h99

/-- **T_100839, mirror** (side codes `3:107 ∧ ¬3:99 ⟹ ¬3:89 ∧ ¬3:90`). -/
theorem T_100839_right : P_107.right R ∧ ¬ P_99.right R → ¬ P_89.right R ∧ ¬ P_90.right R :=
  fun ⟨h107, h99⟩ => SISocleAnnihilator.not_P_89_left_and_not_P_90_left (R := Rᵐᵒᵖ) h107 h99

end DartLean
