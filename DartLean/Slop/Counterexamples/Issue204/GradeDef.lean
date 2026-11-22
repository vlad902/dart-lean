module

public import DartLean.Slop.Counterexamples.Issue204.StandardBasis

@[expose] public section

/-! # `R_205`, Cohn 1961 §6: the grade `v` on `A`, as Cohn defines it

Cohn p. 545: "With each basic product `[u]` we associate a non-negative integer, its grade
`v([u]) = l(u) − 1` … If `p` is the element of the standard basis given by (41), we put
`v(p) = Σ v([uᵢ])`, and finally for the general element `f = Σ p α_p` of `A` we define
`v(f) = min{v(p) | α_p ≠ 0}`."

* `RegWord.grade`, `StdIdx.grade`: `v([u]) = l(u) − 1` and `v(p) = Σ v([uᵢ])`.
* **`cohnGrade₀ F : A F → WithTop ℤ`**: the minimum over the support of the standard-basis
  expansion (`⊤` on `0`, the empty minimum).
* Easy facts: `cohnGrade₀_eq_top_iff` (`v f = ⊤ ↔ f = 0`), `min_le_cohnGrade₀_add`,
  `cohnGrade₀_neg`, `cohnGrade₀_sub_le`, `cohnGrade₀_one` (`v 1 = 0`), `cohnGrade₀_nonneg`,
  `cohnGrade₀_stdMono`, `cohnGrade₀_bp` (`v([u]) = l(u) − 1`), `cohnGrade₀_a`, `cohnGrade₀_smul`.

The multiplicativity `v(xy) = v x + v y` is **false** for this grade:
`GradeCounterexample.cohnGrade₀_mul_lt` gives `v([[b₁b₀]b₀]·a) = 1 < 2`.
-/

namespace DartLean.R_205.Grade

open DartLean.Lyndon DartLean.R_205

/-- Cohn's grade of a basic product, `v([u]) = l(u) − 1`. -/
def RegWord.grade (u : RegWord) : ℕ := u.val.length - 1

/-- Cohn's grade of a standard monomial, `v(u₁⋯u_r) = Σ v([uᵢ])`. -/
def StdIdx.grade (s : StdIdx) : ℕ := (s.val.map RegWord.grade).sum

@[simp] theorem StdIdx.grade_nil : StdIdx.nil.grade = 0 := rfl

@[simp] theorem StdIdx.grade_single (u : RegWord) : (StdIdx.single u).grade = u.grade := by
  simp [StdIdx.grade, StdIdx.single]

@[simp] theorem RegWord.grade_a : RegWord.a.grade = 0 := rfl

variable (F : Type*) [CommRing F]

/-- **Cohn's grade** on `A` (p. 545): `v(f) = min{v(p) | α_p ≠ 0}` for `f = Σ p α_p` in the standard
basis; `v(0) = ⊤`. -/
noncomputable def cohnGrade₀ (x : A F) : WithTop ℤ :=
  ((stdBasis F).repr x).support.inf fun s => ((s.grade : ℤ) : WithTop ℤ)

variable {F}

theorem le_cohnGrade₀_iff {x : A F} {n : WithTop ℤ} :
    n ≤ cohnGrade₀ F x ↔ ∀ s, (stdBasis F).repr x s ≠ 0 → n ≤ ((s.grade : ℤ) : WithTop ℤ) := by
  simp [cohnGrade₀, Finset.le_inf_iff]

theorem cohnGrade₀_le {x : A F} {s : StdIdx} (hs : (stdBasis F).repr x s ≠ 0) :
    cohnGrade₀ F x ≤ ((s.grade : ℤ) : WithTop ℤ) :=
  Finset.inf_le (Finsupp.mem_support_iff.2 hs)

@[simp] theorem cohnGrade₀_zero : cohnGrade₀ F 0 = ⊤ := by simp [cohnGrade₀]

theorem cohnGrade₀_eq_top_iff {x : A F} : cohnGrade₀ F x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have : ((stdBasis F).repr x) ≠ 0 := by simpa using hx
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 this
    have := cohnGrade₀_le (Finsupp.mem_support_iff.1 hs)
    rw [h, top_le_iff] at this
    exact WithTop.coe_ne_top this
  · rintro rfl; exact cohnGrade₀_zero

theorem cohnGrade₀_nonneg (x : A F) : 0 ≤ cohnGrade₀ F x :=
  le_cohnGrade₀_iff.2 fun s _ => by exact_mod_cast Nat.cast_nonneg s.grade

theorem min_le_cohnGrade₀_add (x y : A F) :
    min (cohnGrade₀ F x) (cohnGrade₀ F y) ≤ cohnGrade₀ F (x + y) := by
  refine le_cohnGrade₀_iff.2 fun s hs => ?_
  rw [map_add, Finsupp.add_apply] at hs
  by_cases hx : (stdBasis F).repr x s = 0
  · rw [hx, zero_add] at hs
    exact (min_le_right _ _).trans (cohnGrade₀_le hs)
  · exact (min_le_left _ _).trans (cohnGrade₀_le hx)

@[simp] theorem cohnGrade₀_neg (x : A F) : cohnGrade₀ F (-x) = cohnGrade₀ F x := by
  simp [cohnGrade₀]

theorem min_le_cohnGrade₀_sub (x y : A F) :
    min (cohnGrade₀ F x) (cohnGrade₀ F y) ≤ cohnGrade₀ F (x - y) := by
  simpa [sub_eq_add_neg] using min_le_cohnGrade₀_add x (-y)

theorem le_cohnGrade₀_smul (c : F) (x : A F) : cohnGrade₀ F x ≤ cohnGrade₀ F (c • x) := by
  refine le_cohnGrade₀_iff.2 fun s hs => cohnGrade₀_le ?_
  rw [map_smul, Finsupp.smul_apply] at hs
  exact right_ne_zero_of_mul hs

theorem cohnGrade₀_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (x : A K) :
    cohnGrade₀ K (c • x) = cohnGrade₀ K x := by
  refine le_antisymm ?_ (le_cohnGrade₀_smul c x)
  simpa [smul_smul, inv_mul_cancel₀ hc] using le_cohnGrade₀_smul c⁻¹ (c • x)

/-- The grade of a standard monomial is its grade: `v(p) = Σ v([uᵢ])`. -/
theorem cohnGrade₀_stdMono [Nontrivial F] (s : StdIdx) :
    cohnGrade₀ F (stdMono F s) = ((s.grade : ℤ) : WithTop ℤ) := by
  classical
  rw [cohnGrade₀, ← stdBasis_apply, Module.Basis.repr_self]
  simp

/-- `v([u]) = l(u) − 1`. -/
theorem cohnGrade₀_bp [Nontrivial F] (u : RegWord) :
    cohnGrade₀ F (bp F u) = ((u.val.length - 1 : ℕ) : ℤ) := by
  rw [← stdMono_single, cohnGrade₀_stdMono, StdIdx.grade_single]
  rfl

@[simp] theorem cohnGrade₀_one [Nontrivial F] : cohnGrade₀ F (1 : A F) = 0 := by
  rw [← stdMono_nil, cohnGrade₀_stdMono, StdIdx.grade_nil]
  rfl

@[simp] theorem cohnGrade₀_a [Nontrivial F] : cohnGrade₀ F (a F) = 0 := by
  rw [← bp_a, cohnGrade₀_bp]
  rfl

end DartLean.R_205.Grade
