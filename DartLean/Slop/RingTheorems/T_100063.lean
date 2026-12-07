module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_85.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100063` — a countable right primitive right V-ring has finite right uniform dimension

## The proof (left-handed)

Let `S` be a faithful simple left module; it is injective (`P75.baer_of_simple`) and countable
(a quotient of the countable `R`).  Suppose `⊕ₙ Iₙ` is an independent family of nonzero left
ideals.  Faithfulness gives, for each `n`, some `yₙ ∈ Iₙ` and `mₙ ∈ S` with `yₙ • mₙ ≠ 0`, hence
the nonzero map `φₙ : Iₙ → S`, `z ↦ z • mₙ`.  For every `A ⊆ ℕ` the maps `φₙ` (`n ∈ A`) and `0`
(`n ∉ A`) assemble to a map on `⨆ₙ Iₙ ≅ ⊕ₙ Iₙ`, which Baer extends to `R`, i.e. to `x ↦ x • w_A`.
Distinct `A` give distinct `w_A` (test on `yₙ` for `n` in the symmetric difference), so
`Set ℕ ↪ S`, contradicting `|S| ≤ ℵ₀ < 2^ℵ₀`.  This is the cardinality argument of Lawrence's
theorem (`T_618`) with the faithful simple module doing the work of the domain.
-/

namespace VPrimitive

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100063`**. -/
theorem P_85_left_of_countable_of_P_74_left [Countable R] (hP : P_74.left R)
    (hV : P_75.left R) : P_85.left R := by
  classical
  have hV' : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      sInf {K : Submodule R N | IsCoatom K} = ⊥ := hV
  obtain ⟨S, _, _, hsimple, hfaith⟩ := hP
  have hB : Module.Baer R S := P75.baer_of_simple hV'
  -- `S` is countable: it is cyclic
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  have hSc : Countable S := by
    obtain ⟨m, hm⟩ := exists_ne (0 : S)
    have htop : Submodule.span R {m} = ⊤ :=
      (eq_bot_or_eq_top (Submodule.span R {m})).resolve_left (by simpa using hm)
    refine Function.Surjective.countable (f := fun r : R => r • m) fun y => ?_
    have : y ∈ Submodule.span R {m} := htop ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨r, hr⟩
  rintro ⟨f, hne, hind⟩
  -- witnesses `y n ∈ f n`, `m n ∈ S` with `y n • m n ≠ 0`
  have hwit : ∀ n, ∃ y ∈ f n, ∃ m : S, y • m ≠ 0 := by
    intro n
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne n)
    refine ⟨y, hy, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hy0 (eq_of_smul_eq_smul (α := S) fun m => by rw [hcon m, zero_smul])
  choose y hy m hym using hwit
  let φ : ∀ n, f n →ₗ[R] S := fun n => (LinearMap.toSpanSingleton R S (m n)).comp (f n).subtype
  -- `⨆ f ≅ ⊕ f`
  let L := DFinsupp.lsum ℕ fun n => (f n).subtype
  let E := LinearEquiv.ofInjective L hind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ n, f n := (Submodule.iSup_eq_range_dfinsupp_lsum f).symm
  let E' : (Π₀ n, f n) ≃ₗ[R] ↥(⨆ n, f n) := E.trans (LinearEquiv.ofEq _ _ hrange)
  let g : Set ℕ → (↥(⨆ n, f n) →ₗ[R] S) := fun A =>
    (DFinsupp.lsum ℕ fun n => if n ∈ A then φ n else 0).comp E'.symm.toLinearMap
  have hyI : ∀ n, y n ∈ ⨆ k, f k := fun n => Submodule.mem_iSup_of_mem n (hy n)
  have hE' : ∀ n, E'.symm ⟨y n, hyI n⟩ = DFinsupp.single n ⟨y n, hy n⟩ := by
    intro n
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change y n = L (DFinsupp.single n ⟨y n, hy n⟩)
    simp [L]
  have hg : ∀ A n, g A ⟨y n, hyI n⟩ = if n ∈ A then y n • m n else 0 := by
    intro A n
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hE', DFinsupp.lsum_single]
    split_ifs <;> simp [φ]
  choose G hG using fun A => hB (⨆ n, f n) (g A)
  have hinj : Function.Injective fun A : Set ℕ => G A 1 := by
    intro A B hAB
    simp only at hAB
    have hGeq : ∀ r : R, G A r = G B r := fun r => by
      rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, hAB]
    ext n
    have h := hGeq (y n)
    rw [hG A _ (hyI n), hG B _ (hyI n), hg, hg] at h
    constructor <;> intro hmem
    · by_contra hBn
      simp only [hmem, hBn, ↓reduceIte] at h
      exact hym n h
    · by_contra hAn
      simp only [hmem, hAn, ↓reduceIte] at h
      exact hym n h.symm
  have hcs : Countable (Set ℕ) := hinj.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

end VPrimitive

variable {R : Type u} [Ring R]

/-- **T_100063** (DaRT side code `3`): *countable ∧ right primitive ∧ right V-ring ⟹ right finite
uniform dimension*. -/
@[dart_ring_theorem]
theorem T_100063 : P_149 R ∧ P_74.right R ∧ P_75.right R → P_85.right R := by
  rintro ⟨hc, hP, hV⟩
  have : Countable Rᵐᵒᵖ := P_149.symmetric hc
  exact VPrimitive.P_85_left_of_countable_of_P_74_left hP hV

/-- The side-`2` mirror of `T_100063`. -/
theorem T_100063_left : P_149 R ∧ P_74.left R ∧ P_75.left R → P_85.left R := by
  rintro ⟨hc, hP, hV⟩
  have : Countable R := hc
  exact VPrimitive.P_85_left_of_countable_of_P_74_left hP hV

end DartLean
