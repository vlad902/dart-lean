module

public import DartLean.RingProperties.P_113.Def
public import Mathlib.SetTheory.Ordinal.Rank

@[expose] public section

universe u

/-! # Motzkin's transfinite characterisation of Euclidean domains

T. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), §4, characterises the
Euclidean domains among the commutative domains by a transfinite construction: set

```
A₀ = {0},  A_{α+1} = A_α ∪ {b | every residue class mod b meets A_α},  A_λ = ⋃_{α<λ} A_α
```

(here packaged into the single monotone family `stage`), and `A` is Euclidean iff `⋃_α A_α = A`.
See also P. Samuel, *About Euclidean rings*, J. Algebra **19** (1971), and P. L. Clark,
*A note on Euclidean order types*, Order **31** (2014), arXiv:1208.0977.

The point of this reformulation is that the defining clause quantifies over all `x` and asks only
for the *existence* of a quotient `q`, so the resulting "Euclidean order type" `rank`
automatically satisfies `rank a ≤ rank (a * b)` (`Motzkin.stage_of_mul`), which is exactly the
`mul_left_not_lt` axiom of `EuclideanDomain` and is the step a naive "minimal representative"
construction cannot supply. It also transports along ring maps with unit-multiplication slack,
which gives the localization theorem (`Motzkin.nonempty_isEuclideanDomain_localization`) cheaply.
-/

namespace DartLean.Motzkin

open scoped Classical in
/-- `stage A α` is the `α`-th layer of Motzkin's transfinite filtration of a commutative ring `A`:
`b ∈ stage A α` iff `b = 0`, or for every `x` there is a quotient `q` such that the remainder
`x - q * b` already lies in some strictly earlier layer. -/
def stage (A : Type u) [CommRing A] (α : Ordinal.{u}) : Set A :=
  {b | b = 0 ∨ ∀ x : A, ∃ q : A, ∃ β : Ordinal.{u}, ∃ _ : β < α, x - q * b ∈ stage A β}
termination_by α
decreasing_by assumption

variable {A : Type u} [CommRing A]

theorem mem_stage_iff {α : Ordinal.{u}} {b : A} :
    b ∈ stage A α ↔
      b = 0 ∨ ∀ x : A, ∃ q : A, ∃ β : Ordinal.{u}, ∃ _ : β < α, x - q * b ∈ stage A β := by
  rw [stage]; exact Iff.rfl

theorem zero_mem_stage (α : Ordinal.{u}) : (0 : A) ∈ stage A α :=
  mem_stage_iff.mpr (Or.inl rfl)

theorem stage_mono {α β : Ordinal.{u}} (h : α ≤ β) : stage A α ⊆ stage A β := by
  intro b hb
  rw [mem_stage_iff] at hb ⊢
  rcases hb with h0 | hb
  · exact Or.inl h0
  · refine Or.inr fun x => ?_
    obtain ⟨q, γ, hγ, hmem⟩ := hb x
    exact ⟨q, γ, lt_of_lt_of_le hγ h, hmem⟩

/-- Each layer is stable under multiplication by a unit. -/
theorem stage_mul_unit {α : Ordinal.{u}} {b v : A} (hv : IsUnit v) (hb : b ∈ stage A α) :
    b * v ∈ stage A α := by
  obtain ⟨u, rfl⟩ := hv
  rw [mem_stage_iff] at hb ⊢
  rcases hb with h0 | hb
  · exact Or.inl (by rw [h0, zero_mul])
  · refine Or.inr fun x => ?_
    obtain ⟨q, β, hβ, hmem⟩ := hb x
    refine ⟨q * ↑u⁻¹, β, hβ, ?_⟩
    have hrw : q * (↑u⁻¹ : A) * (b * ↑u) = q * b := by
      have hu : (↑u⁻¹ : A) * (↑u : A) = 1 := u.inv_mul
      calc q * (↑u⁻¹ : A) * (b * ↑u) = q * b * ((↑u⁻¹ : A) * ↑u) := by ring
        _ = q * b := by rw [hu, mul_one]
    rw [hrw]
    exact hmem

/-- Motzkin's key divisor property: each layer is closed under passing from `a * b` to `a`.
This is what makes the resulting rank satisfy `EuclideanDomain`'s `mul_left_not_lt`. -/
theorem stage_of_mul [IsDomain A] {α : Ordinal.{u}} {a b : A} (hb : b ≠ 0)
    (h : a * b ∈ stage A α) : a ∈ stage A α := by
  rw [mem_stage_iff] at h ⊢
  rcases h with h0 | h
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    · exact absurd h1 hb
  · refine Or.inr fun x => ?_
    obtain ⟨q, β, hβ, hmem⟩ := h x
    refine ⟨q * b, β, hβ, ?_⟩
    rw [show x - q * b * a = x - q * (a * b) by ring]
    exact hmem

/-! ### A Euclidean domain is exhausted by the filtration -/

theorem exists_mem_stage (h : IsEuclideanDomain A) (b : A) : ∃ α : Ordinal.{u}, b ∈ stage A α := by
  have : WellFounded h.r := h.r_wellFounded
  suffices H : ∀ b : A, b ∈ stage A (WellFounded.rank h.r b) from ⟨_, H b⟩
  intro b
  refine h.r_wellFounded.induction (C := fun b => b ∈ stage A (WellFounded.rank h.r b)) b
    (fun b ih => ?_)
  rw [mem_stage_iff]
  by_cases hb : b = 0
  · exact Or.inl hb
  refine Or.inr fun x => ⟨h.quotient x b, WellFounded.rank h.r (h.remainder x b),
    WellFounded.rank_lt_of_rel (h.remainder_lt x hb), ?_⟩
  have hx : x - h.quotient x b * b = h.remainder x b := by
    linear_combination -h.quotient_mul_add_remainder_eq x b
  rw [hx]
  exact ih _ (h.remainder_lt x hb)

/-! ### Conversely, an exhausted domain is Euclidean -/

/-- The Motzkin rank (= Euclidean order type) of `b`: the least layer containing it. -/
noncomputable def rank (A : Type u) [CommRing A] (b : A) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | b ∈ stage A α}

theorem rank_le {α : Ordinal.{u}} {b : A} (h : b ∈ stage A α) : rank A b ≤ α :=
  csInf_le (OrderBot.bddBelow _) h

/-- `Exhausted A` says the Motzkin filtration of `A` covers `A`. -/
def Exhausted (A : Type u) [CommRing A] : Prop := ∀ b : A, ∃ α : Ordinal.{u}, b ∈ stage A α

theorem mem_stage_rank (hex : Exhausted A) (b : A) : b ∈ stage A (rank A b) := by
  obtain ⟨α, hα⟩ := hex b; exact csInf_mem (s := {α | b ∈ stage A α}) ⟨α, hα⟩

theorem exists_quot (hex : Exhausted A) (x : A) {b : A} (hb : b ≠ 0) :
    ∃ q : A, ∃ β : Ordinal.{u}, β < rank A b ∧ x - q * b ∈ stage A β := by
  have hm := mem_stage_rank hex b
  rw [mem_stage_iff] at hm
  rcases hm with h0 | hm
  · exact absurd h0 hb
  · obtain ⟨q, β, hβ, hmem⟩ := hm x
    exact ⟨q, β, hβ, hmem⟩

open scoped Classical in
/-- The quotient function produced by Motzkin's filtration. -/
noncomputable def quot (hex : Exhausted A) (x b : A) : A :=
  if hb : b = 0 then 0 else (exists_quot hex x hb).choose

/-- The remainder function produced by Motzkin's filtration. -/
noncomputable def rem (hex : Exhausted A) (x b : A) : A := x - quot hex x b * b

open scoped Classical in
theorem quot_zero (hex : Exhausted A) (x : A) : quot hex x 0 = 0 := by simp [quot]

open scoped Classical in
theorem rank_rem_lt (hex : Exhausted A) (x : A) {b : A} (hb : b ≠ 0) :
    rank A (rem hex x b) < rank A b := by
  have hq : quot hex x b = (exists_quot hex x hb).choose := by simp [quot, hb]
  obtain ⟨β, hβ, hmem⟩ := (exists_quot hex x hb).choose_spec
  refine lt_of_le_of_lt (rank_le ?_) hβ
  rw [rem, hq]
  exact hmem

/-- **Motzkin's theorem** (the hard direction): a commutative domain exhausted by the Motzkin
filtration is a Euclidean domain, with Euclidean "norm" the ordinal-valued `rank`. -/
@[instance_reducible]
noncomputable def isEuclideanDomain [IsDomain A] (hex : Exhausted A) : IsEuclideanDomain A where
  nontrivial := inferInstance
  quotient := quot hex
  remainder := rem hex
  quotient_zero a := quot_zero hex a
  quotient_mul_add_remainder_eq a b := by rw [rem]; ring
  r u v := rank A u < rank A v
  r_wellFounded := InvImage.wf _ Ordinal.lt_wf
  remainder_lt a _ hb := rank_rem_lt hex a hb
  mul_left_not_lt a b hb := by
    simp only [not_lt]
    exact rank_le (stage_of_mul hb (mem_stage_rank hex (a * b)))

theorem nonempty_isEuclideanDomain [IsDomain A] (hex : Exhausted A) :
    Nonempty (IsEuclideanDomain A) :=
  ⟨isEuclideanDomain hex⟩

/-! ### Finite rank: `ℕ`-valued Euclidean functions -/

/-- If `δ : A → ℕ` bounds the Euclidean relation, then `b` lies in the `δ b`-th layer. -/
theorem mem_stage_natCast (h : IsEuclideanDomain A) (δ : A → ℕ)
    (hδ : ∀ x y, h.r x y → δ x < δ y) (b : A) : b ∈ stage A (δ b : Ordinal.{u}) := by
  induction hn : δ b using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rw [mem_stage_iff]
    by_cases hb : b = 0
    · exact Or.inl hb
    refine Or.inr fun x => ⟨h.quotient x b, δ (h.remainder x b), ?_, ?_⟩
    · rw [← hn]; exact_mod_cast hδ _ _ (h.remainder_lt x hb)
    · have hx : x - h.quotient x b * b = h.remainder x b := by
        linear_combination -h.quotient_mul_add_remainder_eq x b
      rw [hx]
      exact ih _ (hn ▸ hδ _ _ (h.remainder_lt x hb)) _ rfl

/-! ### Transport along a localization -/

section Localization

/-- Every element of a localization is `algebraMap` of something, times a unit. -/
theorem exists_algebraMap_mul_unit {R : Type u} [CommRing R] (S : Submonoid R) (L : Type u)
    [CommRing L] [Algebra R L] [IsLocalization S L] (z : L) :
    ∃ (x : R) (v : L), IsUnit v ∧ z = algebraMap R L x * v := by
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.surj (M := S) z
  obtain ⟨u, hu⟩ := IsLocalization.map_units L s
  refine ⟨x, ↑u⁻¹, (u⁻¹).isUnit, ?_⟩
  rw [← hxs, ← hu, mul_assoc, u.mul_inv, mul_one]

theorem stage_algebraMap {R : Type u} [CommRing R] (S : Submonoid R) (L : Type u)
    [CommRing L] [Algebra R L] [IsLocalization S L] :
    ∀ (α : Ordinal.{u}) {a : R}, a ∈ stage R α → algebraMap R L a ∈ stage L α := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro a ha
    rw [mem_stage_iff] at ha ⊢
    rcases ha with h0 | ha
    · exact Or.inl (by rw [h0, map_zero])
    refine Or.inr fun z => ?_
    obtain ⟨x, v, hv, hz⟩ := exists_algebraMap_mul_unit S L z
    obtain ⟨q, β, hβ, hmem⟩ := ha x
    refine ⟨algebraMap R L q * v, β, hβ, ?_⟩
    have hrw : z - algebraMap R L q * v * algebraMap R L a
        = algebraMap R L (x - q * a) * v := by
      rw [hz, map_sub, map_mul]; ring
    rw [hrw]
    exact stage_mul_unit hv (ih β hβ hmem)

theorem exhausted_localization {R : Type u} [CommRing R] (S : Submonoid R) (L : Type u)
    [CommRing L] [Algebra R L] [IsLocalization S L] (h : IsEuclideanDomain R) :
    Exhausted L := by
  intro z
  obtain ⟨x, v, hv, hz⟩ := exists_algebraMap_mul_unit S L z
  obtain ⟨α, hα⟩ := exists_mem_stage h x
  exact ⟨α, hz ▸ stage_mul_unit hv (stage_algebraMap S L α hα)⟩

/-- **A localization of a Euclidean domain is a Euclidean domain** (Motzkin 1949, §4; Samuel 1971,
Prop. 7; Clark, *A note on Euclidean order types*, Thm. 18). The `Nontrivial L` hypothesis is
exactly what rules out `0 ∈ S`. -/
theorem nonempty_isEuclideanDomain_localization {R : Type u} [CommRing R] (S : Submonoid R)
    (L : Type u) [CommRing L] [Algebra R L] [IsLocalization S L] [Nontrivial L]
    (h : IsEuclideanDomain R) : Nonempty (IsEuclideanDomain L) := by
  have : IsDomain R := @EuclideanDomain.instIsDomain R h.toEuclideanDomain
  have h0 : (0 : R) ∉ S := fun h0mem =>
    not_subsingleton L ((IsLocalization.subsingleton_iff (M := S) (S := L)).mpr h0mem)
  have hle : S ≤ nonZeroDivisors R := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hz => h0 (hz ▸ hs)
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hle
  exact nonempty_isEuclideanDomain (exhausted_localization S L h)

/-- **A localization of an `ℕ`-valued Euclidean domain is an `ℕ`-valued Euclidean domain**: the
Motzkin rank of `algebraMap x * v` is at most `δ x < ω`. -/
theorem exists_nat_isEuclideanDomain_localization {R : Type u} [CommRing R] (S : Submonoid R)
    (L : Type u) [CommRing L] [Algebra R L] [IsLocalization S L] [Nontrivial L]
    (h : IsEuclideanDomain R) (δ : R → ℕ) (hδ : ∀ x y, h.r x y → δ x < δ y) :
    ∃ h' : IsEuclideanDomain L, ∃ δ' : L → ℕ, ∀ x y, h'.r x y → δ' x < δ' y := by
  have : IsDomain R := @EuclideanDomain.instIsDomain R h.toEuclideanDomain
  have h0 : (0 : R) ∉ S := fun h0mem =>
    not_subsingleton L ((IsLocalization.subsingleton_iff (M := S) (S := L)).mpr h0mem)
  have hle : S ≤ nonZeroDivisors R := by
    intro s hs
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hz => h0 (hz ▸ hs)
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hle
  have hfin : ∀ z : L, ∃ n : ℕ, rank L z = n := by
    intro z
    obtain ⟨x, v, hv, hz⟩ := exists_algebraMap_mul_unit S L z
    have hmem : z ∈ stage L (δ x : Ordinal.{u}) :=
      hz ▸ stage_mul_unit hv (stage_algebraMap S L _ (mem_stage_natCast h δ hδ x))
    exact Ordinal.lt_omega0.mp ((rank_le hmem).trans_lt (Ordinal.natCast_lt_omega0 _))
  choose δ' hδ' using hfin
  refine ⟨isEuclideanDomain (exhausted_localization S L h), δ', fun x y hxy => ?_⟩
  have hxy' : rank L x < rank L y := hxy
  rw [hδ', hδ'] at hxy'
  exact_mod_cast hxy'

end Localization

end DartLean.Motzkin
