module

public import DartLean.Slop.Dimension.BadRelationFlatDimension
public import DartLean.Slop.Valuation.Kaplansky

@[expose] public section

universe u

open CategoryTheory

namespace DartLean

/-! # Osofsky: a commutative chain ring with zero divisors has infinite (weak) global dimension

B. L. Osofsky, *Global dimension of commutative rings with linearly ordered ideals*,
J. London Math. Soc. **44** (1969) 183–185, **Theorem**, together with the remark *Added in proof*
(C. U. Jensen) that the same holds for the **weak** global dimension.

`OsofskyChain.weakGlobalDim_eq_top`: if `R` is a commutative ring whose ideals are linearly
ordered (Mathlib's `PreValuationRing`), `R` is nontrivial and not a domain, then
`weakGlobalDim R = ⊤`; hence also `globalDimension R = ⊤` (`globalDimension_eq_top`).

## Route

We follow Osofsky's paper, run in the flat setting of Jensen's remark, and feed it to
`BadRelation.BadChain` (`DartLean/Slop/Dimension/BadRelationFlatDimension.lean`): it suffices to produce a
class of modules each of which has a *bad relation* (`a • m = 0`, `m ∉ (0 : a) M`) and is the
quotient of a free module by a member of the class.  No form of Kaplansky's theorem is needed.

1. Localize at the regular elements: `T = Q(R)` (`Kaplansky.TQ`) is again a chain ring in which
   every nonunit is a zero divisor; `BadChain` is stated for an `R`-algebra `T` so that the
   modules may be `T`-modules while the conclusion is about `R`.
2. **Case A** (Osofsky's Lemma 2): some nonzero nonunit `a` has a principal annihilator
   `(0 : a) = b T`.  Then `(0 : b) = a T` (`ann_eq_span_of_ann_eq_span`), and the modules
   `T ⧸ a T`, `T ⧸ b T` alternate as syzygies: `0 → T ⧸ bT → T → T ⧸ aT → 0`.  The relation
   `a • 1̄ = 0` in `T ⧸ a T` is bad.
3. **Case B** (Osofsky's Lemma 4 + Theorem): no nonzero nonunit has a principal annihilator.
   The class consists of submodules `M` of free modules `N` admitting `y ∈ N`, `x ∈ M`
   unimodular (some coordinate a unit), `u₀ = u₁ j` (`j` a nonunit) with `u₀ y, u₁ y ∈ M`,
   `u₀ y` not a multiple of a unimodular element of `M`, and `u₀ y T ∩ x T` not principal
   (`StateB`).  Such an `M` has the bad relation `r • (u₀ y - u₀ t x) = 0` (`StateB.bad`), and the
   kernel of Osofsky's free cover `F → M` (basis `z₀ ↦ u₀ y`, `z₁ ↦ u₁ y`, `y_x ↦ x`, `w_m ↦ m`)
   is again in the class (`StateB.step`) with `y' = z₀ - u₀ t y_x`, `x' = z₀ - j z₁`.  The base
   module is Osofsky's `M = (z₁ - z₂ y₀) T + z₁ (0 : x₀) ⊆ T²` (`stateB_base`).
-/

namespace OsofskyChain

open BadRelation

section Basic

variable {T : Type u} [CommRing T] [PreValuationRing T] [Nontrivial T]

theorem isUnit_add_of_not_isUnit {a b : T} (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) := by
  by_contra h
  have h' : IsUnit ((a + b) + -b) := by simpa using ha
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h' with h1 | h1
  · exact h h1
  · exact hb (by simpa using h1.neg)

theorem not_isUnit_add {a b : T} (ha : ¬ IsUnit a) (hb : ¬ IsUnit b) : ¬ IsUnit (a + b) :=
  fun h ↦ (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).elim ha hb

omit [PreValuationRing T] [Nontrivial T] in
theorem not_isUnit_mul_left {a : T} (b : T) (ha : ¬ IsUnit a) : ¬ IsUnit (b * a) :=
  fun h ↦ ha (isUnit_of_mul_isUnit_right h)

omit [PreValuationRing T] [Nontrivial T] in
theorem not_isUnit_mul_right {a : T} (b : T) (ha : ¬ IsUnit a) : ¬ IsUnit (a * b) :=
  fun h ↦ ha (isUnit_of_mul_isUnit_left h)

omit [Nontrivial T] in
/-- If `p r = 0` but `q r ≠ 0` then `p = q h` with `h` a nonunit. -/
theorem exists_eq_mul_of_mul_eq_zero {p q r : T} (hp : p * r = 0) (hq : q * r ≠ 0) :
    ∃ h, p = q * h ∧ ¬ IsUnit h := by
  rcases ValuationRing.dvd_total q p with ⟨h, rfl⟩ | ⟨c, rfl⟩
  · refine ⟨h, rfl, fun hu ↦ hq ?_⟩
    have : q * h * r * ↑hu.unit⁻¹ = 0 := by rw [hp, zero_mul]
    rw [← this]
    linear_combination (-(q * r)) * hu.mul_val_inv
  · exact absurd (by rw [mul_right_comm, hp, zero_mul]) hq

omit [Nontrivial T] in
/-- In a module over a chain ring, every element of `A • ⊤` is `p • w` with `p ∈ A`. -/
theorem exists_smul_of_mem_smul_top {X : Type*} [AddCommGroup X] [Module T X] {A : Ideal T}
    {z : X} (hz : z ∈ A • (⊤ : Submodule T X)) : ∃ p ∈ A, ∃ w : X, z = p • w := by
  refine Submodule.smul_induction_on hz (fun p hp w _ ↦ ⟨p, hp, w, rfl⟩) ?_
  rintro _ _ ⟨p₁, hp₁, w₁, rfl⟩ ⟨p₂, hp₂, w₂, rfl⟩
  rcases ValuationRing.dvd_total p₁ p₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨p₁, hp₁, w₁ + c • w₂, by rw [smul_add, mul_smul]⟩
  · exact ⟨p₂, hp₂, c • w₁ + w₂, by rw [smul_add, mul_smul]⟩

end Basic

/-! ## Case A: a principal annihilator (Osofsky, Lemma 2) -/

section CaseA

variable {T : Type u} [CommRing T] [PreValuationRing T] [Nontrivial T]

/-- **Osofsky, Lemma 2 (first step).**  If `a ≠ 0` and `(0 : a) = b T` with `b ≠ 0`, then
`(0 : b) = a T`. -/
theorem ann_eq_span_of_ann_eq_span {a b : T} (ha : a ≠ 0) (hb0 : b ≠ 0)
    (hab : ann a = Ideal.span {b}) : ann b = Ideal.span {a} := by
  have hba : b * a = 0 := mem_ann.mp (hab ▸ Ideal.mem_span_singleton_self b)
  ext z
  rw [mem_ann, Ideal.mem_span_singleton]
  constructor
  · intro hz
    rcases ValuationRing.dvd_total a z with h | ⟨j, rfl⟩
    · exact h
    · -- `a = z j`
      by_cases hj : IsUnit j
      · exact ⟨↑hj.unit⁻¹, by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      exfalso
      -- `j ∉ (0 : z)`, so `(0 : z) ⊆ j T`, and `b ∈ (0 : z)`
      have hzj : j * z ≠ 0 := by rwa [mul_comm]
      obtain ⟨k, hk, -⟩ := exists_eq_mul_of_mul_eq_zero (by rwa [mul_comm] at hz) hzj
      -- `b = j k`, `0 = z b = a k`
      have hak : k * (z * j) = 0 := by
        calc k * (z * j) = z * (j * k) := by ring
          _ = 0 := by rw [← hk, hz]
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hab ▸ mem_ann.mpr hak)
      -- `b = j r b`, so `b (1 - j r) = 0`
      have h1 : b * (1 - j * r) = 0 := by
        have : b = j * (r * b) := by rw [hr]; exact hk
        calc b * (1 - j * r) = b - j * (r * b) := by ring
          _ = 0 := by rw [← this, sub_self]
      have hu : IsUnit (1 - j * r) := by
        have := isUnit_add_of_not_isUnit isUnit_one (show ¬ IsUnit (-(j * r)) from
          fun h ↦ not_isUnit_mul_right r hj (by simpa using h.neg))
        simpa [sub_eq_add_neg] using this
      exact hb0 (by simpa using hu.mul_left_eq_zero.mp h1)
  · rintro ⟨c, rfl⟩
    rw [mul_comm a c, mul_assoc, mul_comm a, hba, mul_zero]

/-- The class of modules of Case A. -/
def PA (M : ModuleCat.{u} T) : Prop :=
  ∃ a b : T, a ≠ 0 ∧ ¬ IsUnit a ∧ b ≠ 0 ∧ ¬ IsUnit b ∧ ann a = Ideal.span {b} ∧
    ann b = Ideal.span {a} ∧ Nonempty (M ≃ₗ[T] T ⧸ Ideal.span {a})

theorem PA.bad {M : ModuleCat.{u} T} (h : PA M) : HasBadRelation T M := by
  obtain ⟨a, b, -, ha, -, hb, hab, -, ⟨e⟩⟩ := h
  refine HasBadRelation.of_linearEquiv ?_ e.symm
  refine ⟨a, Submodule.Quotient.mk 1, ?_, fun hmem ↦ ?_⟩
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self a)
  · obtain ⟨p, hp, w, hw⟩ := exists_smul_of_mem_smul_top hmem
    obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hw
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hw
    rw [hab] at hp
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hp
    have hm : IsUnit (1 - b * d * w' + b * d * w') := by simp
    refine not_isUnit_add ?_ (not_isUnit_mul_right _ (not_isUnit_mul_right _ hb)) hm
    rw [smul_eq_mul] at hc
    rw [← hc]
    exact not_isUnit_mul_left c ha

omit [PreValuationRing T] [Nontrivial T] in
theorem PA.step {M : ModuleCat.{u} T} (h : PA M) :
    ∃ (K F : ModuleCat.{u} T) (_ : Module.Flat T F) (i : K →ₗ[T] F) (p : F →ₗ[T] M),
      Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧ PA K := by
  obtain ⟨a, b, ha0, ha, hb0, hb, hab, hba, ⟨e⟩⟩ := h
  let f := LinearMap.toSpanSingleton T T a
  have hker : LinearMap.ker f = Ideal.span {b} := by
    ext r
    rw [LinearMap.mem_ker, ← hab, mem_ann]
    simp [f]
  let i := (Ideal.span {b}).liftQ f hker.ge
  refine ⟨ModuleCat.of T (T ⧸ Ideal.span {b}), ModuleCat.of T T, inferInstanceAs (Module.Flat T T),
    i, e.symm.toLinearMap ∘ₗ (Ideal.span {a}).mkQ, ?_, ?_, ?_,
    ⟨b, a, hb0, hb, ha0, ha, hba, hab, ⟨LinearEquiv.refl _ _⟩⟩⟩
  · exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  · intro y
    change e.symm (Submodule.Quotient.mk y) = 0 ↔ y ∈ Set.range i
    rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨Submodule.Quotient.mk c, (Submodule.liftQ_apply _ _ _).trans (by simp [f])⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨c, ((Submodule.liftQ_apply _ _ _).trans (by simp [f])).symm⟩
  · exact e.symm.surjective.comp (Submodule.mkQ_surjective _)

end CaseA

/-! ## Case B: no principal annihilators (Osofsky, Lemma 4 and Theorem) -/

section CaseB

variable {T : Type u} [CommRing T] [PreValuationRing T] [Nontrivial T]

omit [Nontrivial T] in
/-- From a non-principal `T w ∩ T x`: `r₀ w, r₁ w ∈ T x` with `r₀ w ≠ 0` and `r₀ = r₁ j'`,
`j'` a nonunit. -/
theorem exists_of_inf_ne_span {X : Type*} [AddCommGroup X] [Module T X] {w x : X}
    (hnp : ∀ c : X, Submodule.span T {w} ⊓ Submodule.span T {x} ≠ Submodule.span T {c}) :
    ∃ r₀ r₁ j' : T, r₀ • w ∈ Submodule.span T {x} ∧ r₀ • w ≠ 0 ∧
      r₁ • w ∈ Submodule.span T {x} ∧ r₀ = r₁ * j' ∧ ¬ IsUnit j' := by
  set H := Submodule.span T {w} ⊓ Submodule.span T {x}
  have hH : H ≠ ⊥ := by simpa using hnp 0
  obtain ⟨_, hh₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH
  obtain ⟨r₀, rfl⟩ := Submodule.mem_span_singleton.mp hh₀.1
  have hnle : ¬ H ≤ Submodule.span T {r₀ • w} := fun hle ↦
    hnp (r₀ • w) (le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hh₀))
  obtain ⟨_, hh₁, hn₁⟩ := Set.not_subset.mp hnle
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hh₁.1
  rcases ValuationRing.dvd_total r₁ r₀ with ⟨j', hj'⟩ | ⟨c, hc⟩
  · refine ⟨r₀, r₁, j', hh₀.2, hne₀, hh₁.2, hj', fun hu ↦ hn₁ ?_⟩
    refine Submodule.mem_span_singleton.mpr ⟨↑hu.unit⁻¹, ?_⟩
    rw [smul_smul, hj', mul_comm r₁, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  · exact absurd (Submodule.mem_span_singleton.mpr ⟨c, by rw [smul_smul, mul_comm, ← hc]⟩) hn₁

variable {ι : Type u}

/-- `v` has a unit coordinate. -/
def Unimod (v : ι →₀ T) : Prop := ∃ i, IsUnit (v i)

/-- `w` is a multiple of a unimodular element of `M` (Osofsky's `⋃ xR`, `x` regular in `M`). -/
def InU (M : Submodule T (ι →₀ T)) (w : ι →₀ T) : Prop :=
  ∃ x ∈ M, Unimod x ∧ ∃ c : T, w = c • x

/-- Osofsky's conditions (i)–(iii) of Lemma 4, in the form used here. -/
def StateB (M : Submodule T (ι →₀ T)) : Prop :=
  ∃ (y x : ι →₀ T) (u₀ u₁ j : T), x ∈ M ∧ Unimod x ∧ u₀ = u₁ * j ∧ ¬ IsUnit j ∧ u₀ • y ∈ M ∧
    u₁ • y ∈ M ∧ ¬ InU M (u₀ • y) ∧
    ∀ c, Submodule.span T {u₀ • y} ⊓ Submodule.span T {x} ≠ Submodule.span T {c}

omit [PreValuationRing T] [Nontrivial T] in
theorem coef_eq {x y : ι →₀ T} {i : ι} (hxi : IsUnit (x i)) {t : T} (ht : y i = x i * t)
    {u₀ r s : T} (hrs : r • u₀ • y = s • x) : s = u₀ * t * r := by
  have h := congrArg (· i) hrs
  simp only [Finsupp.smul_apply, smul_eq_mul, ht] at h
  refine hxi.mul_right_cancel ?_
  linear_combination -h

/-- **The heart of Osofsky's Lemma 4.**  If `r u₀ y = s x ≠ 0` (`x ∈ M` unimodular at `i`,
`y i = x i t`) and `u₀ y` is not a multiple of a unimodular element of `M`, then
`u₀ y - u₀ t x ∉ (0 : r) M`. -/
theorem key {M : Submodule T (ι →₀ T)} {x y : ι →₀ T} {i : ι} (hxM : x ∈ M) (hxi : IsUnit (x i))
    {t : T} (ht : y i = x i * t) {u₀ r s : T} (hU : ¬ InU M (u₀ • y))
    (hrs : r • u₀ • y = s • x) (hne : r • u₀ • y ≠ 0) :
    ∀ m' ∈ M, ∀ p : T, p * r = 0 → u₀ • y - (u₀ * t) • x ≠ p • m' := by
  have hs := coef_eq hxi ht hrs
  have hρr : u₀ * t * r ≠ 0 := fun h ↦ hne (by rw [hrs, hs, h, zero_smul])
  intro m' hm' p hp heq
  obtain ⟨h, rfl, hh⟩ := exists_eq_mul_of_mul_eq_zero hp hρr
  refine hU ⟨x + h • m', M.add_mem hxM (M.smul_mem h hm'), ⟨i, ?_⟩, u₀ * t, ?_⟩
  · simpa using isUnit_add_of_not_isUnit hxi (not_isUnit_mul_right (m' i) hh)
  · rw [smul_add, smul_smul, ← heq]
    abel

theorem StateB.bad {M : Submodule T (ι →₀ T)} (h : StateB M) : HasBadRelation T M := by
  obtain ⟨y, x, u₀, u₁, j, hxM, ⟨i, hxi⟩, -, -, hy₀, -, hU, hnp⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, y i = x i * t :=
    ⟨↑hxi.unit⁻¹ * y i, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  obtain ⟨r₀, -, -, hr₀, hne, -, -, -⟩ := exists_of_inf_ne_span hnp
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hr₀
  have hs' := coef_eq hxi ht hs.symm
  refine ⟨r₀, ⟨u₀ • y - (u₀ * t) • x, M.sub_mem hy₀ (M.smul_mem _ hxM)⟩, ?_, fun hmem ↦ ?_⟩
  · ext1
    change r₀ • (u₀ • y - (u₀ * t) • x) = 0
    rw [smul_sub, ← hs, smul_smul, hs', mul_comm r₀, sub_self]
  · obtain ⟨p, hp, w, hw⟩ := exists_smul_of_mem_smul_top hmem
    exact key hxM hxi ht hU hs.symm hne (w : ι →₀ T) w.property p (mem_ann.mp hp)
      (congrArg Subtype.val hw)

omit [Nontrivial T] in
/-- A vector killed by `r` is `p • q` with `p r = 0`. -/
theorem exists_smul_of_smul_eq_zero {r : T} {D : ι →₀ T} (h : r • D = 0) :
    ∃ p q, p * r = 0 ∧ D = p • q := by
  have hmem : D ∈ ann r • (⊤ : Submodule T (ι →₀ T)) := by
    rw [← Finsupp.sum_single D]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem_smul (mem_ann.mpr ?_) Submodule.mem_top
    have := congrArg (· k) h
    simpa [mul_comm] using this
  obtain ⟨p, hp, q, rfl⟩ := exists_smul_of_mem_smul_top hmem
  exact ⟨p, q, mem_ann.mp hp, rfl⟩

omit [PreValuationRing T] [Nontrivial T] in
/-- If `x k = 1` and `a • x ∈ T w ↔ a ∈ A` with `A` not principal, `T w ∩ T x` is not principal. -/
theorem inf_ne_span {w x : ι →₀ T} {k : ι} (hk : x k = 1) {A : Ideal T}
    (hA : ∀ a : T, a • x ∈ Submodule.span T {w} ↔ a ∈ A) (hnp : ∀ c, A ≠ Ideal.span {c}) :
    ∀ c, Submodule.span T {w} ⊓ Submodule.span T {x} ≠ Submodule.span T {c} := by
  intro c hc
  have hcmem : c ∈ Submodule.span T {w} ⊓ Submodule.span T {x} :=
    hc ▸ Submodule.mem_span_singleton_self c
  obtain ⟨ac, rfl⟩ := Submodule.mem_span_singleton.mp hcmem.2
  apply hnp ac
  ext a
  constructor
  · intro ha
    have : a • x ∈ Submodule.span T {w} ⊓ Submodule.span T {x} :=
      ⟨(hA a).mpr ha, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)⟩
    rw [hc] at this
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp this
    have := congrArg (· k) hd
    simp only [Finsupp.smul_apply, smul_eq_mul, hk, mul_one] at this
    exact Ideal.mem_span_singleton'.mpr ⟨d, this⟩
  · intro ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    exact A.mul_mem_left d ((hA ac).mp hcmem.1)

/-- **Osofsky, Lemma 4**: the kernel of Osofsky's free cover of a module satisfying (i)–(iii)
satisfies (i)–(iii) again.  The index set of the free module is `Option (Option (Option M))`:
`none ↦ u₀ y` (`z₀`), `some none ↦ u₁ y` (`z₁`), `some (some none) ↦ x` (`y_x`),
`some (some (some m)) ↦ m`. -/
theorem StateB.step (hB : ∀ r : T, r ≠ 0 → ¬ IsUnit r → ∀ c, ann r ≠ Ideal.span {c})
    {M : Submodule T (ι →₀ T)} (h : StateB M) :
    ∃ p : (Option (Option (Option M)) →₀ T) →ₗ[T] M, Function.Surjective p ∧
      StateB (LinearMap.ker p) := by
  obtain ⟨y, x, u₀, u₁, j, hxM, ⟨i, hxi⟩, hu, hj, hy₀, hy₁, hU, hnp⟩ := h
  obtain ⟨t, ht⟩ : ∃ t, y i = x i * t :=
    ⟨↑hxi.unit⁻¹ * y i, by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  obtain ⟨r₀, r₁, j', hr₀, hne, hr₁, hrj, hj'⟩ := exists_of_inf_ne_span hnp
  obtain ⟨s₀, hs₀⟩ := Submodule.mem_span_singleton.mp hr₀
  obtain ⟨s₁, hs₁⟩ := Submodule.mem_span_singleton.mp hr₁
  have hs₀' := coef_eq hxi ht hs₀.symm
  have hs₁' := coef_eq hxi ht hs₁.symm
  let g : Option (Option (Option M)) → ι →₀ T := fun k ↦
    Option.elim k (u₀ • y) fun k ↦ Option.elim k (u₁ • y) fun k ↦ Option.elim k x fun m ↦ m
  have hg : ∀ k, g k ∈ M := by
    rintro (_ | _ | _ | m)
    exacts [hy₀, hy₁, hxM, m.property]
  let v := Finsupp.linearCombination T g
  have hv : ∀ f, v f ∈ M := fun f ↦ by
    have : v f ∈ LinearMap.range v := LinearMap.mem_range_self v f
    rw [Finsupp.range_linearCombination] at this
    exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hg k) this
  let p := v.codRestrict M hv
  have hker : ∀ f, f ∈ LinearMap.ker p ↔ v f = 0 := fun f ↦ by
    rw [LinearMap.ker_codRestrict, LinearMap.mem_ker]
  refine ⟨p, fun m ↦ ⟨Finsupp.single (some (some (some m))) 1, Subtype.ext ?_⟩, ?_⟩
  · simp [p, v, g]
  set z₀ : Option (Option (Option M)) →₀ T := Finsupp.single none 1
  set z₁ : Option (Option (Option M)) →₀ T := Finsupp.single (some none) 1
  set yx : Option (Option (Option M)) →₀ T := Finsupp.single (some (some none)) 1
  have vz₀ : v z₀ = u₀ • y := by simp [z₀, v, g]
  have vz₁ : v z₁ = u₁ • y := by simp [z₁, v, g]
  have vyx : v yx = x := by simp [yx, v, g]
  set Y := z₀ - (u₀ * t) • yx
  have vY : v Y = u₀ • y - (u₀ * t) • x := by simp [Y, vz₀, vyx]
  have hr₀u₀ : r₀ * u₀ ≠ 0 := fun h0 ↦ hne (by rw [smul_smul, h0, zero_smul])
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_smul, smul_zero])
  have hj0 : j ≠ 0 := by rintro rfl; exact hu₀ (by rw [hu, mul_zero])
  refine ⟨Y, z₀ - j • z₁, r₀, r₁, j', ?_, ⟨none, by simp [z₀, z₁]⟩, hrj, hj', ?_, ?_, ?_, ?_⟩
  · rw [hker, map_sub, map_smul, vz₀, vz₁, smul_smul, hu, mul_comm, sub_self]
  · rw [hker, map_smul, vY, smul_sub, ← hs₀, smul_smul, hs₀', mul_comm r₀, sub_self]
  · rw [hker, map_smul, vY, smul_sub, ← hs₁, smul_smul, hs₁', mul_comm r₁, sub_self]
  · rintro ⟨x'', hx''K, ⟨i', hi'⟩, c, hc⟩
    set e := Y i' * ↑hi'.unit⁻¹
    have hce : c = r₀ * e := by
      have := congrArg (· i') hc
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      rw [← mul_assoc, this, mul_assoc, IsUnit.mul_val_inv, mul_one]
    have hD : r₀ • (e • x'' - Y) = 0 := by
      rw [smul_sub, smul_smul, ← hce, ← hc, sub_self]
    obtain ⟨q', q, hq', hD'⟩ := exists_smul_of_smul_eq_zero hD
    have hvD := congrArg v hD'
    rw [map_sub, map_smul, (hker x'').mp hx''K, smul_zero, zero_sub, vY, map_smul] at hvD
    refine key hxM hxi ht hU hs₀.symm hne (-(v q)) (M.neg_mem (hv q)) q' hq' ?_
    rw [smul_neg, ← hvD, neg_neg]
  · refine inf_ne_span (k := none) (by simp [z₀, z₁]) (A := ann j) (fun a ↦ ?_) (hB j hj0 hj)
    rw [mem_ann]
    constructor
    · intro hmem
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
      have := congrArg (· (some none)) hd
      simpa [Y, z₀, z₁, yx] using this.symm
    · intro ha
      have hau : a * u₀ = 0 := by rw [hu, mul_comm u₁, ← mul_assoc, ha, zero_mul]
      obtain ⟨k, hk, -⟩ := exists_eq_mul_of_mul_eq_zero hau hr₀u₀
      refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
      have e1 : k * r₀ = a := by rw [hk, mul_comm]
      have e3 : a * (u₀ * t) = 0 := by rw [← mul_assoc, hau, zero_mul]
      calc k • r₀ • Y = (k * r₀) • z₀ - (k * r₀ * (u₀ * t)) • yx := by
            rw [smul_smul, smul_sub, smul_smul]
        _ = a • (z₀ - j • z₁) := by
            rw [e1, e3, zero_smul, sub_zero, smul_sub, smul_smul, ha, zero_smul, sub_zero]

/-! ### The starting module -/

omit [Nontrivial T] in
/-- Osofsky, Lemma 1: `I = {x | x² = 0}` has `I² = 0`. -/
theorem mul_eq_zero_of_sq {a b : T} (ha : a * a = 0) (hb : b * b = 0) : a * b = 0 := by
  rcases ValuationRing.dvd_total a b with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · linear_combination c * ha
  · linear_combination c * hb

omit [Nontrivial T] in
/-- Osofsky, Lemma 1: if `y² ≠ 0` and `z y = 0` then `z² = 0`. -/
theorem sq_eq_zero_of_mul_eq_zero {y z : T} (hy : y * y ≠ 0) (hzy : z * y = 0) : z * z = 0 := by
  rcases ValuationRing.dvd_total y z with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · linear_combination c * hzy
  · exact absurd (by linear_combination c * hzy) hy

omit [Nontrivial T] in
/-- In Case B there are `x₀ ≠ 0`, `u₀` with `x₀² = u₀² = 0` and a nonunit `y₀` with `y₀ u₀ ≠ 0`
(Osofsky: `x ∈ I`, `y ∈ J`, `yI ≠ 0`, "by Lemma 1 and the corollary to Lemma 2"). -/
theorem exists_base (hB : ∀ r : T, r ≠ 0 → ¬ IsUnit r → ∀ c, ann r ≠ Ideal.span {c})
    {t : T} (ht0 : t ≠ 0) (ht : t * t = 0) :
    ∃ y₀ u₀ : T, ¬ IsUnit y₀ ∧ u₀ * u₀ = 0 ∧ y₀ * u₀ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hI : ∀ y : T, ¬ IsUnit y → ∀ u : T, u * u = 0 → y * u = 0 := fun y hy u hu ↦ hcon y u hy hu
  have htu : ¬ IsUnit t := fun h ↦ ht0 (h.mul_left_eq_zero.mp ht)
  have hspan : ∀ z : T, z * z = 0 → z ∈ Ideal.span {t} := by
    intro z hz
    rw [Ideal.mem_span_singleton]
    rcases ValuationRing.dvd_total t z with h | ⟨c, hc⟩
    · exact h
    · by_cases hcu : IsUnit c
      · exact ⟨↑hcu.unit⁻¹, by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      · exact absurd (by rw [hc, mul_comm]; exact hI c hcu z hz) ht0
  by_cases hex : ∃ y : T, ¬ IsUnit y ∧ y * y ≠ 0
  · obtain ⟨y, hyu, hyy⟩ := hex
    refine hB y (fun h ↦ hyy (by rw [h, mul_zero])) hyu t (Ideal.ext fun z ↦ ?_)
    rw [mem_ann]
    refine ⟨fun hz ↦ hspan z (sq_eq_zero_of_mul_eq_zero hyy hz), fun hz ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [mul_comm, ← mul_assoc, hI y hyu t ht, zero_mul]
  · push Not at hex
    refine hB t ht0 htu t (Ideal.ext fun z ↦ ?_)
    rw [mem_ann]
    refine ⟨fun hz ↦ hspan z (hex z fun h ↦ ht0 (h.mul_right_eq_zero.mp hz)), fun hz ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [mul_right_comm, ht, zero_mul]

/-- **Osofsky's starting module** `M = (z₁ - z₂ y₀) T + z₁ (0 : x₀) ⊆ T²` satisfies (i)–(iii). -/
theorem stateB_base (hB : ∀ r : T, r ≠ 0 → ¬ IsUnit r → ∀ c, ann r ≠ Ideal.span {c})
    {x₀ y₀ u₀ : T} (hx₀ : x₀ ≠ 0) (hx₀sq : x₀ * x₀ = 0) (hy₀ : ¬ IsUnit y₀)
    (hu₀sq : u₀ * u₀ = 0) (hyu : y₀ * u₀ ≠ 0) :
    ∃ M : Submodule T (Option PUnit.{u + 1} →₀ T), StateB M := by
  set z₁ : Option PUnit.{u + 1} →₀ T := Finsupp.single none 1
  set z₂ : Option PUnit.{u + 1} →₀ T := Finsupp.single (some PUnit.unit) 1
  set X := z₁ - y₀ • z₂
  let φ : T × ann x₀ →ₗ[T] Option PUnit.{u + 1} →₀ T :=
    (LinearMap.toSpanSingleton T _ X).coprod ((LinearMap.toSpanSingleton T _ z₁).comp (ann x₀).subtype)
  have hφ : ∀ a b (hb : b ∈ ann x₀), φ (a, ⟨b, hb⟩) = a • X + b • z₁ := fun _ _ _ ↦ rfl
  have hφn : ∀ a b (hb : b ∈ ann x₀), φ (a, ⟨b, hb⟩) none = a + b := fun a b hb ↦ by
    simp [hφ, X, z₁, z₂]
  have hφs : ∀ a b (hb : b ∈ ann x₀), φ (a, ⟨b, hb⟩) (some PUnit.unit) = -(a * y₀) :=
    fun a b hb ↦ by simp [hφ, X, z₁, z₂]
  have hy0 : y₀ ≠ 0 := fun h ↦ hyu (by rw [h, zero_mul])
  have hx₀u : ¬ IsUnit x₀ := fun h ↦ hx₀ (h.mul_left_eq_zero.mp hx₀sq)
  have hu₀ann : u₀ ∈ ann x₀ := mem_ann.mpr (mul_eq_zero_of_sq hu₀sq hx₀sq)
  have hle : Ideal.span {u₀} ≤ ann x₀ := (Ideal.span_singleton_le_iff_mem _).mpr hu₀ann
  obtain ⟨u₁, hu₁, hu₁n⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle (hB x₀ hx₀ hx₀u u₀).symm)
  rcases ValuationRing.dvd_total u₀ u₁ with hd | ⟨j, hj⟩
  · exact absurd (Ideal.mem_span_singleton.mpr hd) hu₁n
  have hju : ¬ IsUnit j := fun h ↦ hu₁n (Ideal.mem_span_singleton.mpr
    ⟨↑h.unit⁻¹, by rw [hj, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩)
  refine ⟨LinearMap.range φ, z₁, X, u₀, u₁, j, ⟨(1, 0), ?_⟩, ⟨none, by simp [X, z₁, z₂]⟩, hj, hju,
    ⟨(0, ⟨u₀, hu₀ann⟩), ?_⟩, ⟨(0, ⟨u₁, hu₁⟩), ?_⟩, ?_, ?_⟩
  · simp [φ]
  · simp [hφ]
  · simp [hφ]
  · rintro ⟨_, ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩, ⟨i', hi'⟩, c, hc⟩
    have hbu : ¬ IsUnit b := fun h ↦ hx₀ (h.mul_right_eq_zero.mp (mem_ann.mp hb))
    have hcn := congrArg (· none) hc
    have hcs := congrArg (· (some PUnit.unit)) hc
    simp only [Finsupp.smul_apply, smul_eq_mul, hφn, hφs] at hcn hcs
    simp only [z₁, Finsupp.single_apply, reduceCtorEq, ite_false, mul_zero, ite_true, mul_one]
      at hcn hcs
    rcases i' with _ | ⟨⟨⟩⟩
    · rw [hφn] at hi'
      have hau : IsUnit a := by
        by_contra ha
        exact not_isUnit_add ha hbu hi'
      have hcy : c * y₀ = 0 := by
        have : c * (a * y₀) = 0 := by simpa using hcs.symm
        have : a * (c * y₀) = 0 := by rw [← this]; ring
        exact hau.mul_right_eq_zero.mp this
      exact hyu (by rw [hcn, ← mul_assoc, mul_comm y₀ c, hcy, zero_mul])
    · rw [hφs] at hi'
      exact hy₀ (isUnit_of_mul_isUnit_right (by simpa using hi'.neg))
  · refine inf_ne_span (k := none) (by simp [X, z₁, z₂]) (A := ann y₀) (fun a ↦ ?_)
      (hB y₀ hy0 hy₀)
    rw [mem_ann]
    constructor
    · intro hmem
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
      have := congrArg (· (some PUnit.unit)) hd
      simpa [X, z₁, z₂] using this.symm
    · intro ha
      obtain ⟨k, hk, -⟩ := exists_eq_mul_of_mul_eq_zero ha (by rwa [mul_comm])
      refine Submodule.mem_span_singleton.mpr ⟨k, ?_⟩
      rw [smul_smul, mul_comm k, ← hk, smul_sub, smul_smul, ha, zero_smul, sub_zero]

/-! ### Assembly over a chain ring in which every nonunit is a zero divisor -/

/-- The class of modules of Case B. -/
def PB (M : ModuleCat.{u} T) : Prop :=
  ∃ (ι : Type u) (N : Submodule T (ι →₀ T)), StateB N ∧ Nonempty (M ≃ₗ[T] N)

/-- **Osofsky's dichotomy**: over a nontrivial chain ring `T` in which every nonunit is a zero
divisor and which has a nonzero nilpotent, there is a class of modules as required by
`BadRelation.BadChain`. -/
theorem exists_chain (hZ : ∀ x : T, IsUnit x ∨ ∃ y, y ≠ 0 ∧ x * y = 0)
    {t : T} (ht0 : t ≠ 0) (ht : t * t = 0) :
    ∃ P : ModuleCat.{u} T → Prop, (∃ M, P M) ∧ (∀ M, P M → HasBadRelation T M) ∧
      ∀ M, P M → ∃ (K F : ModuleCat.{u} T) (_ : Module.Flat T F) (i : K →ₗ[T] F)
        (p : F →ₗ[T] M), Function.Injective i ∧ Function.Exact i p ∧ Function.Surjective p ∧
          P K := by
  by_cases hA : ∃ a b : T, a ≠ 0 ∧ ¬ IsUnit a ∧ ann a = Ideal.span {b}
  · obtain ⟨a, b, ha0, ha, hab⟩ := hA
    obtain ⟨z, hz0, hz⟩ := (hZ a).resolve_left ha
    have hb0 : b ≠ 0 := by
      rintro rfl
      have : z ∈ ann a := mem_ann.mpr (by rw [mul_comm, hz])
      rw [hab, Ideal.span_singleton_eq_bot.mpr rfl] at this
      exact hz0 ((Submodule.mem_bot T).mp this)
    have hbu : ¬ IsUnit b := fun h ↦ ha0 (by
      have : (1 : T) ∈ ann a := by rw [hab, Ideal.span_singleton_eq_top.mpr h]; trivial
      simpa using mem_ann.mp this)
    exact ⟨PA, ⟨ModuleCat.of T (T ⧸ Ideal.span {a}), a, b, ha0, ha, hb0, hbu, hab,
      ann_eq_span_of_ann_eq_span ha0 hb0 hab, ⟨LinearEquiv.refl _ _⟩⟩,
      fun _ h ↦ h.bad, fun _ h ↦ h.step⟩
  · have hB : ∀ r : T, r ≠ 0 → ¬ IsUnit r → ∀ c, ann r ≠ Ideal.span {c} :=
      fun r hr hru c h ↦ hA ⟨r, c, hr, hru, h⟩
    obtain ⟨y₀, u₀, hy₀, hu₀, hyu⟩ := exists_base hB ht0 ht
    obtain ⟨M, hM⟩ := stateB_base hB ht0 ht hy₀ hu₀ hyu
    refine ⟨PB, ⟨ModuleCat.of T M, _, M, hM, ⟨LinearEquiv.refl _ _⟩⟩, ?_, ?_⟩
    · rintro _ ⟨ι, N, hN, ⟨e⟩⟩
      exact hN.bad.of_linearEquiv e.symm
    · rintro _ ⟨ι, N, hN, ⟨e⟩⟩
      obtain ⟨p, hp, hK⟩ := hN.step hB
      refine ⟨ModuleCat.of T (LinearMap.ker p), ModuleCat.of T (Option (Option (Option N)) →₀ T),
        inferInstanceAs (Module.Flat T (Option (Option (Option N)) →₀ T)),
        (LinearMap.ker p).subtype, e.symm.toLinearMap ∘ₗ p, Subtype.val_injective, ?_,
        e.symm.surjective.comp hp, _, LinearMap.ker p, hK, ⟨LinearEquiv.refl _ _⟩⟩
      intro f
      change e.symm (p f) = 0 ↔ f ∈ Set.range (LinearMap.ker p).subtype
      rw [LinearEquiv.map_eq_zero_iff]
      exact ⟨fun h ↦ ⟨⟨f, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.property⟩

end CaseB

/-! ## The theorem -/

/-- **Osofsky (1969), Theorem, with Jensen's remark**: a nontrivial commutative ring with linearly
ordered ideals which is not a domain has infinite weak global dimension. -/
theorem weakGlobalDim_eq_top (R : Type u) [CommRing R] [PreValuationRing R] [Nontrivial R]
    (hR : ¬ IsDomain R) : weakGlobalDim R = ⊤ := by
  have hzd : ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
    by_contra h
    push Not at h
    have : NoZeroDivisors R := ⟨fun {a b} hab ↦ by
      by_contra hne
      push Not at hne
      exact h a b hne.1 hne.2 hab⟩
    exact hR (NoZeroDivisors.to_isDomain R)
  obtain ⟨a, b, ha, hb, hab⟩ := hzd
  let T := Kaplansky.TQ R
  have : Nontrivial T := (Kaplansky.algebraMap_injective (S := R)).nontrivial
  have hT : ¬ ∀ x y : T, x * y = 0 → x = 0 ∨ y = 0 := fun h ↦ by
    rcases h (algebraMap R T a) (algebraMap R T b) (by rw [← map_mul, hab, map_zero]) with h | h
    · exact ha (Kaplansky.algebraMap_injective (by rw [h, map_zero]))
    · exact hb (Kaplansky.algebraMap_injective (by rw [h, map_zero]))
  obtain ⟨t, ht0, ht⟩ := Kaplansky.exists_sq_eq_zero hT
  obtain ⟨P, ⟨M, hM⟩, hbad, hstep⟩ := exists_chain (T := T) Kaplansky.isUnit_or_zeroDivisor ht0 ht
  have hP : BadChain R T P := ⟨fun x ↦ by
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨r, s, IsLocalization.map_units T s, h⟩, hbad, hstep⟩
  exact hP.weakGlobalDim_eq_top hM

/-- **Osofsky (1969), Theorem**: a nontrivial commutative ring with linearly ordered ideals which
is not a domain has infinite global dimension. -/
theorem globalDimension_eq_top (R : Type u) [CommRing R] [PreValuationRing R] [Nontrivial R]
    (hR : ¬ IsDomain R) : globalDimension.{u} R = ⊤ :=
  top_le_iff.mp ((weakGlobalDim_eq_top R hR).symm.le.trans (weakGlobalDim_le_globalDimension R))

end OsofskyChain

end DartLean
