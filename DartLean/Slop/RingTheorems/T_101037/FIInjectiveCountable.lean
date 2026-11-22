module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents
public import DartLean.Slop.RingProperties.P_108.Def
public import DartLean.Slop.RingProperties.P_9.Def

@[expose] public section

universe u

namespace DartLean

/-! # A countable prime FI-injective ring has finite uniform dimension

The counting argument of `MaxRingIND.exists_injective_set_of_baer`
(`MaxRingOrthogonalIdempotents.lean`) also runs with
FI-injectivity (`P_108`) in place of an injective module.  Let `(f n)` be an independent family of
nonzero left ideals in a prime ring `R`.  Pick `0 ≠ g ∈ f 0` and, for `n ≥ 1`, `y n ∈ f n` and
`t n ∈ R g` with `y n * t n ≠ 0` (primeness: `y n * r * g ≠ 0` for some `r`).  On
`T = R g ⊕ ⨁_{n ≥ 1} f n` and for `B ⊆ ℕ`, the map `rg ↦ rg`, `z ↦ z * t n` (`n - 1 ∈ B`), `z ↦ 0` (otherwise) has range exactly `R g`, which is
finitely generated.  FI-injectivity extends it to right multiplication by some `m_B`, and
`y n * m_B ≠ 0` iff `n - 1 ∈ B`.  So `Set ℕ ↪ R` and `R` is uncountable.

This gives `¬ FI-injective` for `R_183` from its infinite uniform dimension. -/

namespace FIInjectiveCountable

variable {R : Type u} [Ring R]

/-- **Countable prime left FI-injective rings have finite left uniform dimension.**  Only
primeness is used (`y R g ≠ 0` for `y, g ≠ 0`), which is where the simple case used simplicity. -/
theorem P_85_left_of_countable_of_prime_of_P_108_left [Countable R] (hp : P_9 R)
    (hFI : P_108.left R) : P_85.left R := by
  classical
  have hFI' : ∀ (T : Ideal R) (f : T →ₗ[R] R), (LinearMap.range f).FG →
      IdealHomExtension.Extends f := hFI
  rintro ⟨f, hne, hind⟩
  obtain ⟨g, hg, hg0⟩ := (Submodule.ne_bot_iff _).mp (hne 0)
  set Rg : Submodule R R := Submodule.span R {g} with hRg
  let I : ℕ → Submodule R R := fun n => if n = 0 then Rg else f n
  have hIle : I ≤ f := fun n => by
    by_cases hn : n = 0
    · subst hn
      simpa [I, Rg] using (Submodule.span_singleton_le_iff_mem _ _).mpr hg
    · simp [I, hn]
  have hIind : iSupIndep I := hind.mono hIle
  -- witnesses
  have hwit : ∀ n, n ≠ 0 → ∃ y ∈ f n, ∃ t ∈ Rg, y * t ≠ 0 := by
    intro n _
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hne n)
    have hp' : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := hp
    obtain ⟨r, hr⟩ : ∃ r : R, y * r * g ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact (hp' y g hcon).elim hy0 hg0
    exact ⟨y, hy, r * g, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self g),
      by rwa [← mul_assoc]⟩
  choose! y hy t ht hyt using hwit
  -- the multipliers
  let c : Set ℕ → ℕ → R := fun B n => if n = 0 then 1 else if n - 1 ∈ B then t n else 0
  have hc : ∀ B n (z : R), z ∈ I n → z * c B n ∈ Rg := by
    intro B n z hz
    by_cases hn : n = 0
    · subst hn
      simpa [c, I] using hz
    · simp only [c, hn, ↓reduceIte]
      split_ifs
      · exact Rg.smul_mem z (ht n hn)
      · simp
  let comps : Set ℕ → ∀ n, I n →ₗ[R] R := fun B n =>
    (LinearMap.toSpanSingleton R R (c B n)).comp (I n).subtype
  let L := DFinsupp.lsum ℕ fun n => (I n).subtype
  let E₀ := LinearEquiv.ofInjective L hIind.dfinsupp_lsum_injective
  have hrange : LinearMap.range L = ⨆ n, I n := (Submodule.iSup_eq_range_dfinsupp_lsum I).symm
  let E' : (Π₀ n, I n) ≃ₗ[R] ↥(⨆ n, I n) := E₀.trans (LinearEquiv.ofEq _ _ hrange)
  let φ : Set ℕ → (↥(⨆ n, I n) →ₗ[R] R) := fun B =>
    (DFinsupp.lsum ℕ (comps B)).comp E'.symm.toLinearMap
  have hmemI : ∀ n {z : R}, z ∈ I n → z ∈ ⨆ k, I k := fun n _ hz => Submodule.mem_iSup_of_mem n hz
  have hE' : ∀ n (z : R) (hz : z ∈ I n),
      E'.symm ⟨z, hmemI n hz⟩ = DFinsupp.single n ⟨z, hz⟩ := by
    intro n z hz
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    change z = L (DFinsupp.single n ⟨z, hz⟩)
    simp [L]
  have hφ : ∀ B n (z : R) (hz : z ∈ I n), φ B ⟨z, hmemI n hz⟩ = z * c B n := by
    intro B n z hz
    change DFinsupp.lsum ℕ (comps B) (E'.symm ⟨z, hmemI n hz⟩) = _
    rw [hE' n z hz, DFinsupp.lsum_single]
    rfl
  have hgI : g ∈ I 0 := by simp [I, Rg, Submodule.mem_span_singleton_self]
  have hFG : ∀ B, (LinearMap.range (φ B)).FG := by
    intro B
    have hle : LinearMap.range (φ B) ≤ Rg := by
      rintro _ ⟨x, rfl⟩
      change DFinsupp.lsum ℕ (comps B) (E'.symm x) ∈ Rg
      induction E'.symm x using DFinsupp.induction with
      | h0 => simp
      | ha i b p _ _ ih =>
        rw [map_add, DFinsupp.lsum_single]
        exact add_mem (hc B i b b.property) ih
    have hge : Rg ≤ LinearMap.range (φ B) := by
      rw [hRg, Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨⟨g, hmemI 0 hgI⟩, ?_⟩
      rw [hφ B 0 g hgI]
      simp [c]
    rw [le_antisymm hle hge]
    exact Submodule.fg_span_singleton g
  choose G hG using fun B => hFI' _ (φ B) (hFG B)
  have hinj : Function.Injective fun B : Set ℕ => G B 1 := by
    intro A B hAB
    simp only at hAB
    have hGeq : ∀ r : R, G A r = G B r := fun r => by
      rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, hAB]
    ext k
    have hyI : y (k + 1) ∈ I (k + 1) := by simpa [I] using hy (k + 1) (Nat.succ_ne_zero k)
    have h := hGeq (y (k + 1))
    rw [hG A _ (hmemI _ hyI), hG B _ (hmemI _ hyI), hφ _ _ _ hyI, hφ _ _ _ hyI] at h
    have hyt' := hyt (k + 1) (Nat.succ_ne_zero k)
    have hcX : ∀ X : Set ℕ, c X (k + 1) = if k ∈ X then t (k + 1) else 0 := fun X => by
      simp [c]
    rw [hcX, hcX] at h
    constructor <;> intro hmem
    · by_contra hBk
      simp only [hmem, hBk, ↓reduceIte, mul_zero] at h
      exact hyt' h
    · by_contra hAk
      simp only [hmem, hAk, ↓reduceIte, mul_zero] at h
      exact hyt' h.symm
  have hcs : Countable (Set ℕ) := hinj.countable
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcs
  have h2 : Cardinal.aleph0 < Cardinal.mk (Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor _
  exact absurd h1 (not_le.mpr h2)

/-- A simple ring is prime (`P_9`): for `y ≠ 0`, `R y R = R` reaches every nonzero `b` through
`R b`. -/
theorem P_9_of_isSimpleRing [IsSimpleRing R] : P_9 R := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb⟩ := hcon
  have : Nontrivial (Submodule.span R {b}) := ⟨⟨⟨b, Submodule.mem_span_singleton_self b⟩, 0, by
    simpa [Subtype.ext_iff] using hb⟩⟩
  obtain ⟨m, hm⟩ := MaxRingIND.exists_smul_ne_zero_of_isSimpleRing
    (M := Submodule.span R {b}) ha
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp m.property
  apply hm
  apply Subtype.ext
  change a * (m : R) = 0
  rw [← hr, smul_eq_mul, ← mul_assoc]
  exact hab r

/-- **Countable simple left FI-injective rings have finite left uniform dimension** (the prime
case `P_85_left_of_countable_of_prime_of_P_108_left`, since simple rings are prime). -/
theorem P_85_left_of_countable_of_P_108_left [Countable R] [IsSimpleRing R]
    (hFI : P_108.left R) : P_85.left R :=
  P_85_left_of_countable_of_prime_of_P_108_left P_9_of_isSimpleRing hFI

/-- Right-handed mirror of `P_85_left_of_countable_of_prime_of_P_108_left`. -/
theorem P_85_right_of_countable_of_prime_of_P_108_right [Countable R] (hp : P_9 R)
    (hFI : P_108.right R) : P_85.right R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact P_85_left_of_countable_of_prime_of_P_108_left (R := Rᵐᵒᵖ) (P_9.symmetric hp) hFI

/-- Right-handed mirror of `P_85_left_of_countable_of_P_108_left`. -/
theorem P_85_right_of_countable_of_P_108_right [Countable R] [IsSimpleRing R]
    (hFI : P_108.right R) : P_85.right R := by
  have : Countable Rᵐᵒᵖ := MulOpposite.opEquiv.symm.injective.countable
  exact P_85_left_of_countable_of_P_108_left (R := Rᵐᵒᵖ) hFI

end FIInjectiveCountable

/-- **Rule lead** (side `2`): *simple ∧ countable ∧ left FI-injective ⟹ left finite uniform
dimension*. -/
theorem P_85_left_of_P_3_of_P_149_of_P_108_left {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_108.left R → P_85.left R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact FIInjectiveCountable.P_85_left_of_countable_of_P_108_left hm

/-- **Rule lead** (side `3`): *simple ∧ countable ∧ right FI-injective ⟹ right finite uniform
dimension*. -/
theorem P_85_right_of_P_3_of_P_149_of_P_108_right {R : Type u} [Ring R] :
    P_3 R ∧ P_149 R ∧ P_108.right R → P_85.right R := by
  rintro ⟨hs, hc, hm⟩
  have : IsSimpleRing R := hs
  have : Countable R := hc
  exact FIInjectiveCountable.P_85_right_of_countable_of_P_108_right hm

end DartLean
