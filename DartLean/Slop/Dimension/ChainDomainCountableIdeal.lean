module

public import DartLean.Slop.Dimension.CountablyPresentedFlat

@[expose] public section

/-! # Countably generated left ideals of a left chain domain have `pd ≤ 1`

Let `R` be a domain whose principal left ideals form a chain (`Ra ⊆ Rb` or `Rb ⊆ Ra`).  A
countably generated left ideal `I ≠ 0` is then the union of an increasing chain of principal
left ideals `Rg₀ ⊆ Rg₁ ⊆ ⋯` (`exists_chain`: keep the larger of the running generator and the
next one), with `gₙ = rₙ gₙ₊₁`.  The telescope

`0 → ⊕ₙ R --χ--> ⊕ₙ R --ψ--> I → 0`,  `χ(eₙ) = eₙ - rₙ eₙ₊₁`,  `ψ(eₙ) = gₙ`,

is exact (`χ` is injective for any `rₙ`, and a relation `∑ cₙ gₙ = 0` can be pushed along `χ`
to a single `c e_N`, whence `c g_N = 0` and `c = 0`), so `pd I ≤ 1`.  Consequently a chain
domain all of whose left ideals are countably generated has left global dimension `≤ 2`
(`globalDimension_le_two_of_chain`); this is the countably-generated case of Osofsky's
theorem on valuation rings, with no flatness or countability of `R` needed.
-/

universe u

open CategoryTheory

namespace DartLean

namespace ChainCountable

open CountablyPresentedFlat

variable {R : Type u} [Ring R]

/-- The telescope shift `eₙ ↦ rₙ eₙ₊₁` (via `CountablyPresentedFlat.shift`). -/
noncomputable def alphaR (r : ℕ → R) : ℕ → R →ₗ[R] R := fun n => LinearMap.toSpanSingleton R R (r n)

theorem chi_single (r : ℕ → R) (n : ℕ) (c : R) :
    chi (alphaR r) (Finsupp.single n c) =
      Finsupp.single n c - Finsupp.single (n + 1) (c * r n) := by
  simp [chi, shift_single, alphaR]

/-- Pushing a single coordinate up the telescope. -/
theorem push (r : ℕ → R) (n : ℕ) (c : R) (k : ℕ) :
    ∃ c' : R, Finsupp.single n c - Finsupp.single (n + k) c' ∈
      LinearMap.range (chi (alphaR r)) := by
  induction k with
  | zero => exact ⟨c, by simp⟩
  | succ k ih =>
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c' * r (n + k), ?_⟩
    have h2 : chi (alphaR r) (Finsupp.single (n + k) c') ∈ LinearMap.range (chi (alphaR r)) :=
      LinearMap.mem_range_self _ _
    rw [chi_single] at h2
    have := add_mem hc' h2
    rw [← add_assoc n k 1]
    convert this using 1
    abel

theorem exists_single (r : ℕ → R) (x : ℕ →₀ R) :
    ∃ N, ∀ M, N ≤ M → ∃ c : R, x - Finsupp.single M c ∈ LinearMap.range (chi (alphaR r)) := by
  induction x using Finsupp.induction with
  | zero => exact ⟨0, fun M _ => ⟨0, by simp⟩⟩
  | single_add a b f _ _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N a, fun M hM => ?_⟩
    obtain ⟨c1, hc1⟩ := hN M (le_of_max_le_left hM)
    obtain ⟨c2, hc2⟩ := push r a b (M - a)
    rw [Nat.add_sub_cancel' (le_of_max_le_right hM)] at hc2
    refine ⟨c2 + c1, ?_⟩
    have := add_mem hc2 hc1
    convert this using 1
    rw [Finsupp.single_add]
    abel

/-- **The telescope presentation.**  If `gₙ = rₙ gₙ₊₁` are nonzero elements of the left ideal
`I` of a domain and every element of `I` is a left multiple of some `gₙ`, then `pd I ≤ 1`. -/
theorem hasProjectiveDimensionLE_one_of_chain [NoZeroDivisors R] (I : Ideal R) (g : ℕ → R)
    (hgI : ∀ n, g n ∈ I) (hg0 : ∀ n, g n ≠ 0) (r : ℕ → R) (hr : ∀ n, g n = r n * g (n + 1))
    (hcov : ∀ y ∈ I, ∃ n c, y = c * g n) :
    HasProjectiveDimensionLE (ModuleCat.of R I) 1 := by
  let ψ : (ℕ →₀ R) →ₗ[R] I := Finsupp.linearCombination R fun n => (⟨g n, hgI n⟩ : I)
  have hψs : ∀ n c, ((ψ (Finsupp.single n c) : I) : R) = c * g n := fun n c => by
    simp [ψ]
  have hcomp : ψ ∘ₗ chi (alphaR r) = 0 := by
    refine Finsupp.lhom_ext fun n c => ?_
    apply Subtype.ext
    rw [LinearMap.comp_apply, chi_single, map_sub, Submodule.coe_sub, hψs, hψs, hr n,
      mul_assoc, sub_self]
    rfl
  refine hasProjectiveDimensionLE_one_of_exact (chi (alphaR r)) ψ ?_ (chi_injective _) ?_
  · intro x
    constructor
    · intro hx
      obtain ⟨N, hN⟩ := exists_single r x
      obtain ⟨c, hc⟩ := hN N le_rfl
      have hker : ψ (x - Finsupp.single N c) = 0 := by
        obtain ⟨y, hy⟩ := hc
        rw [← hy, ← LinearMap.comp_apply, hcomp, LinearMap.zero_apply]
      rw [map_sub, hx, zero_sub, neg_eq_zero] at hker
      have hc0 : c * g N = 0 := by rw [← hψs, hker]; rfl
      have : c = 0 := (mul_eq_zero.mp hc0).resolve_right (hg0 N)
      rw [this, Finsupp.single_zero, sub_zero] at hc
      exact hc
    · rintro ⟨y, rfl⟩
      rw [← LinearMap.comp_apply, hcomp, LinearMap.zero_apply]
  · rintro ⟨y, hy⟩
    obtain ⟨n, c, rfl⟩ := hcov y hy
    exact ⟨Finsupp.single n c, Subtype.ext (hψs n c)⟩

/-- **Arranging countably many generators into a chain** (left chain ring). -/
theorem exists_chain (hcomp : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b)) (I : Ideal R)
    (h : ℕ → R) (hmem : ∀ n, h n ∈ I) (hspan : I ≤ Submodule.span R (Set.range h)) :
    ∃ g : ℕ → R, (∀ n, g n ∈ I) ∧ (∀ n, ∃ r, g n = r * g (n + 1)) ∧
      (∀ n, ∃ c, h 0 = c * g n) ∧ (∀ y ∈ I, ∃ n c, y = c * g n) := by
  classical
  let g : ℕ → R := fun n => Nat.rec (h 0)
    (fun n gn => if ∃ c, c * gn = h (n + 1) then gn else h (n + 1)) n
  have g0 : g 0 = h 0 := rfl
  have gs : ∀ n, g (n + 1) = if ∃ c, c * g n = h (n + 1) then g n else h (n + 1) := fun _ => rfl
  have hgh : ∀ n, ∃ k, g n = h k := by
    intro n
    induction n with
    | zero => exact ⟨0, g0⟩
    | succ n ih =>
      rw [gs]
      split_ifs
      · exact ih
      · exact ⟨n + 1, rfl⟩
  have step : ∀ n, ∃ r, g n = r * g (n + 1) := by
    intro n
    rw [gs]
    split_ifs with hc
    · exact ⟨1, (one_mul _).symm⟩
    · rcases hcomp (g n) (h (n + 1)) with ⟨c, hc'⟩ | hc'
      · exact ⟨c, hc'.symm⟩
      · exact absurd hc' hc
  have mono : ∀ m k, ∃ c, g m = c * g (m + k) := by
    intro m k
    induction k with
    | zero => exact ⟨1, (one_mul _).symm⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨r, hr⟩ := step (m + k)
      exact ⟨c * r, by rw [hc, hr, mul_assoc, ← add_assoc]⟩
  have hhg : ∀ n, ∃ c, h n = c * g n := by
    intro n
    cases n with
    | zero => exact ⟨1, by rw [one_mul, g0]⟩
    | succ n =>
      rw [gs]
      split_ifs with hc
      · obtain ⟨c, hc⟩ := hc
        exact ⟨c, hc.symm⟩
      · exact ⟨1, (one_mul _).symm⟩
  have hspan' : ∀ y ∈ Submodule.span R (Set.range h), ∃ n c, y = c * g n := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hhg k
      exact ⟨k, c, hc⟩
    | zero => exact ⟨0, 0, (zero_mul _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, c, rfl⟩ := hx
      obtain ⟨n, d, rfl⟩ := hy
      obtain ⟨e, he⟩ := mono m n
      obtain ⟨e', he'⟩ := mono n m
      refine ⟨m + n, c * e + d * e', ?_⟩
      rw [he, he', add_comm n m, add_mul, mul_assoc, mul_assoc]
    | smul a x _ hx =>
      obtain ⟨n, c, rfl⟩ := hx
      exact ⟨n, a * c, by rw [smul_eq_mul, mul_assoc]⟩
  refine ⟨g, fun n => ?_, step, fun n => ?_, fun y hy => hspan' y (hspan hy)⟩
  · obtain ⟨k, hk⟩ := hgh n
    rw [hk]; exact hmem k
  · obtain ⟨c, hc⟩ := mono 0 n
    rw [zero_add, g0] at hc
    exact ⟨c, hc⟩

/-- **`pd I ≤ 1` for a countably generated left ideal of a left chain domain.** -/
theorem hasProjectiveDimensionLE_one_of_countableGen [NoZeroDivisors R]
    (hcomp : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b)) (I : Ideal R)
    (h : ℕ → R) (hmem : ∀ n, h n ∈ I) (h0 : h 0 ≠ 0)
    (hspan : I ≤ Submodule.span R (Set.range h)) :
    HasProjectiveDimensionLE (ModuleCat.of R I) 1 := by
  obtain ⟨g, hgI, hstep, hh0, hcov⟩ := exists_chain hcomp I h hmem hspan
  choose r hr using hstep
  refine hasProjectiveDimensionLE_one_of_chain I g hgI (fun n hn => h0 ?_) r hr hcov
  obtain ⟨c, hc⟩ := hh0 n
  rw [hc, hn, mul_zero]

/-- **Left chain domains with countably generated left ideals have left global dimension
`≤ 2`** (Osofsky / Jensen, countably generated case). -/
theorem globalDimension_le_two_of_chain [NoZeroDivisors R]
    (hcomp : ∀ a b : R, (∃ c, c * b = a) ∨ (∃ c, c * a = b))
    (hgen : ∀ I : Ideal R, I ≠ ⊥ → ∃ h : ℕ → R, (∀ n, h n ∈ I) ∧ h 0 ≠ 0 ∧
      I ≤ Submodule.span R (Set.range h)) :
    ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R I) 1 := by
  intro I
  by_cases hI : I = ⊥
  · subst hI
    have : Module.Projective R (⊥ : Ideal R) :=
      Module.Projective.of_free (R := R) (P := (⊥ : Ideal R))
    exact hasProjectiveDimensionLE_one_of_projective _
  · obtain ⟨h, hmem, h0, hspan⟩ := hgen I hI
    exact hasProjectiveDimensionLE_one_of_countableGen hcomp I h hmem h0 hspan

end ChainCountable

end DartLean
