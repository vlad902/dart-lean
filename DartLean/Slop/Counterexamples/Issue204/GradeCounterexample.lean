module

public import DartLean.Slop.Counterexamples.Issue204.GradeDef
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

/-! # `R_205`: Cohn's grade, as literally defined, is **not** a valuation

Cohn 1961 p. 545 asserts that the grade `v` (`cohnGrade₀`) defines a filtration `(Aₙ)` of `A` and
is a valuation, with associated graded ring `F[U₁][a; S]` (relations `ua = a·uS`, `uv = vu`).
This file refutes the filtration property with an explicit element:

  `u = [[b₁b₀]b₀] = b₁b₀b₀ − 2b₀b₁b₀ + b₀b₀b₁`  (a basic product, `v(u) = 2`), `v(a) = 0`,

but `v(u·a) = 1`: the standard-basis expansion of `u·a` (16 standard monomials, found by computer
and verified here by `noncomm_ring`) contains `[b₁a][b₁][b₁]` with coefficient `1`, which has grade
`1 + 0 + 0 = 1`. Hence `v(u·a) < v(u) + v(a)` (`cohnGrade₀_mul_lt`), and no `AddValuation` agrees with
`cohnGrade₀` (`not_exists_addValuation_eq_cohnGrade₀`), over any nontrivial commutative ring `F`.

Conceptually: `u·a = a·uS + uD` with `xD = xa − a·xS`, and `D` is an `S`-*twisted* derivation of
`C = F⟨bⱼDⁱ⟩`, so it does not map Lie elements to Lie elements; `uD` has PBW-degree `3` in `C`,
i.e. grade `4 − 3 = 1 < v(u)`.
-/

namespace DartLean.R_205.Grade.Counterexample

open DartLean.Lyndon DartLean.R_205

/-! ### Decision procedures for explicit words and bracketings -/

/-- Boolean test for the Lyndon property. -/
def lyndonB (w : List Letter) : Bool :=
  !w.isEmpty && (List.range w.length).all fun k => k == 0 || decide (w < w.drop k ++ w.take k)

theorem isLyndon_of_lyndonB {w : List Letter} (h : lyndonB w = true) : IsLyndon w := by
  simp only [lyndonB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1, fun u v hu hv huv => ?_⟩
  subst huv
  have hu0 : u.length ≠ 0 := by simpa using hu
  have hv0 : v.length ≠ 0 := by simpa using hv
  rcases h.2 u.length (by simp; omega) with h' | h'
  · exact absurd h' hu0
  · simpa using h'

/-- Boolean test for Širšov's basic bracketings. -/
def basicB : FreeMagma Letter → Bool
  | .of _ => true
  | .mul s t => lyndonB (word s ++ word t) && basicB s && basicB t &&
      (match s with
        | .of _ => true
        | .mul _ s₂ => decide (word t ≤ word s₂))

theorem isBasic_of_basicB : ∀ {t : FreeMagma Letter}, basicB t = true → IsBasic t
  | .of _, _ => trivial
  | .mul s t, h => by
    simp only [basicB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨isLyndon_of_lyndonB h1, isBasic_of_basicB h2, isBasic_of_basicB h3, ?_⟩
    rintro s₁ s₂ rfl
    simpa using h4

theorem bp_eq_interp {F : Type*} [CommRing F] (T : FreeMagma Letter) (hT : basicB T = true)
    (h : IsRegular (word T)) : bp F ⟨word T, h⟩ = interp F T := by
  rw [bp, ← RegWord.eq_tree (isCohnBasic_iff.2 (isBasic_of_basicB hT)) rfl]

/-! ### Unfolding `interp` on explicit bracketings -/

variable {F : Type*} [CommRing F]

theorem interp_mul_b (s : FreeMagma Letter) (j : ℕ) :
    interp F (s * .of (Letter.b j)) =
      interp F s * b F j - b F j * interp F s :=
  interp_mul_of_ne (fun h => by cases h)

theorem interp_mul_mul (s t₁ t₂ : FreeMagma Letter) :
    interp F (s * (t₁ * t₂)) = interp F s * interp F (t₁ * t₂) - interp F (t₁ * t₂) * interp F s :=
  interp_mul_of_ne (fun h => by cases h)

/-! ### The explicit data -/

local notation "𝐚" => FreeMagma.of Letter.a
local notation "𝐛" j => FreeMagma.of (Letter.b j)

/-- Build a regular word from a bracketing checked by `basicB`. -/
def rw' (T : FreeMagma Letter) (hT : basicB T = true) : RegWord :=
  ⟨word T, isRegular_iff_isLyndon.2 (isBasic_of_basicB hT).isLyndon⟩

theorem bp_rw' (T : FreeMagma Letter) (hT : basicB T = true) :
    bp F (rw' T hT) = interp F T := bp_eq_interp T hT _

-- the bracketings (computed by Širšov's standard factorization)
abbrev T_u : FreeMagma Letter := ((𝐛 1) * (𝐛 0)) * (𝐛 0)
abbrev T1 : FreeMagma Letter := (𝐛 1) * ((𝐛 0) * ((𝐛 0) * 𝐚))
abbrev T2 : FreeMagma Letter := ((𝐛 1) * ((𝐛 0) * 𝐚)) * (𝐛 0)
abbrev T_b1b0a : FreeMagma Letter := (𝐛 1) * ((𝐛 0) * 𝐚)
abbrev T_b0b0a : FreeMagma Letter := (𝐛 0) * ((𝐛 0) * 𝐚)
abbrev T_b0a : FreeMagma Letter := (𝐛 0) * 𝐚
abbrev T_b1a : FreeMagma Letter := (𝐛 1) * 𝐚
abbrev T_b2b1 : FreeMagma Letter := (𝐛 2) * (𝐛 1)
abbrev T_b1b0 : FreeMagma Letter := (𝐛 1) * (𝐛 0)
abbrev T_b2b1b1 : FreeMagma Letter := ((𝐛 2) * (𝐛 1)) * (𝐛 1)


/-- A standard-monomial index from a list checked to be ascending. -/
def mkStd (l : List RegWord) (h : (l.map Subtype.val).Pairwise (· ≥ ·)) : StdIdx :=
  ⟨l, (List.pairwise_map.1 h).imp fun h => cohnLE_iff.2 h⟩

def R_u : RegWord := rw' T_u (by decide)
def R1 : RegWord := rw' T1 (by decide)
def R2 : RegWord := rw' T2 (by decide)
def R_b1b0a : RegWord := rw' T_b1b0a (by decide)
def R_b0b0a : RegWord := rw' T_b0b0a (by decide)
def R_b0a : RegWord := rw' T_b0a (by decide)
def R_b1a : RegWord := rw' T_b1a (by decide)
def R_b2b1 : RegWord := rw' T_b2b1 (by decide)
def R_b1b0 : RegWord := rw' T_b1b0 (by decide)
def R_b2b1b1 : RegWord := rw' T_b2b1b1 (by decide)
/-- A one-letter regular word. -/
def R_l (l : Letter) : RegWord := ⟨[l], isRegular_singleton l⟩

theorem bp_R_l (l : Letter) : bp F (R_l l) = gen F l := by
  rw [bp, ← RegWord.eq_tree (u := R_l l) (show IsCohnBasic (FreeMagma.of l) from trivial) rfl]
  rfl

abbrev R_a : RegWord := R_l Letter.a
abbrev R_b0 : RegWord := R_l (Letter.b 0)
abbrev R_b1 : RegWord := R_l (Letter.b 1)
abbrev R_b2 : RegWord := R_l (Letter.b 2)

def s1 : StdIdx := mkStd [R1] (by decide)
def s2 : StdIdx := mkStd [R_b1b0a, R_b1] (by decide)
def s3 : StdIdx := mkStd [R2] (by decide)
def s4 : StdIdx := mkStd [R_b1a, R_b1, R_b1] (by decide)
def s5 : StdIdx := mkStd [R_b0, R_b1b0a] (by decide)
def s6 : StdIdx := mkStd [R_b0, R_b1a, R_b1] (by decide)
def s7 : StdIdx := mkStd [R_b0, R_b0, R_b1a] (by decide)
def s8 : StdIdx := mkStd [R_b0b0a, R_b2] (by decide)
def s9 : StdIdx := mkStd [R_b0b0a, R_b1] (by decide)
def s10 : StdIdx := mkStd [R_b0a, R_b2b1] (by decide)
def s11 : StdIdx := mkStd [R_b0a, R_b1, R_b2] (by decide)
def s12 : StdIdx := mkStd [R_b0a, R_b1, R_b1] (by decide)
def s13 : StdIdx := mkStd [R_b0a, R_b1b0] (by decide)
def s14 : StdIdx := mkStd [R_b0a, R_b0, R_b2] (by decide)
def s15 : StdIdx := mkStd [R_b0a, R_b0, R_b1] (by decide)
def s16 : StdIdx := mkStd [R_a, R_b2b1b1] (by decide)

/-- The standard-basis expansion of `[[b₁b₀]b₀]·a`. -/
theorem key_identity : bp F R_u * a F =
    stdMono F s1 + stdMono F s2 + stdMono F s3 + stdMono F s4 - stdMono F s5 - stdMono F s6 -
      stdMono F s6 + stdMono F s7 + stdMono F s8 - stdMono F s9 - stdMono F s10 - stdMono F s10 -
      stdMono F s11 + stdMono F s12 + stdMono F s13 + stdMono F s14 - stdMono F s15 +
      stdMono F s16 := by
  simp only [stdMono, mkStd, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16,
    R_u, R1, R2, R_b1b0a, R_b0b0a, R_b0a, R_b1a, R_b2b1, R_b1b0, R_b2b1b1,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, bp_rw', bp_R_l, interp_of,
    gen_a, gen_b, interp_mul_a, interp_mul_b, interp_mul_mul,
    σA_b, Nat.reduceAdd, T_u, T1, T2, T_b1b0a, T_b0b0a, T_b0a, T_b1a, T_b2b1, T_b1b0, T_b2b1b1]
  noncomm_ring

theorem repr_s4 : (stdBasis F).repr (bp F R_u * a F) s4 = 1 := by
  have h1 : s1 ≠ s4 := by decide
  have h2 : s2 ≠ s4 := by decide
  have h3 : s3 ≠ s4 := by decide
  have h5 : s5 ≠ s4 := by decide
  have h6 : s6 ≠ s4 := by decide
  have h7 : s7 ≠ s4 := by decide
  have h8 : s8 ≠ s4 := by decide
  have h9 : s9 ≠ s4 := by decide
  have h10 : s10 ≠ s4 := by decide
  have h11 : s11 ≠ s4 := by decide
  have h12 : s12 ≠ s4 := by decide
  have h13 : s13 ≠ s4 := by decide
  have h14 : s14 ≠ s4 := by decide
  have h15 : s15 ≠ s4 := by decide
  have h16 : s16 ≠ s4 := by decide
  rw [key_identity]
  simp only [← stdBasis_apply, map_add, map_sub, Module.Basis.repr_self, Finsupp.add_apply,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, h1, h2, h3, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16]
  simp

theorem grade_s4 : s4.grade = 1 := by decide

/-- `v([[b₁b₀]b₀]) = 2`. -/
theorem cohnGrade₀_R_u [Nontrivial F] : cohnGrade₀ F (bp F R_u) = 2 := by
  rw [cohnGrade₀_bp]; rfl

/-- `v([[b₁b₀]b₀]·a) ≤ 1`. -/
theorem cohnGrade₀_R_u_mul_a_le [Nontrivial F] : cohnGrade₀ F (bp F R_u * a F) ≤ 1 := by
  have := cohnGrade₀_le (F := F) (x := bp F R_u * a F) (s := s4) (by rw [repr_s4]; exact one_ne_zero)
  rwa [grade_s4] at this

/-- **Cohn's grade is not multiplicative (not even a filtration)**: `v(u·a) < v(u) + v(a)` for
`u = [[b₁b₀]b₀]`. -/
theorem cohnGrade₀_mul_lt [Nontrivial F] :
    cohnGrade₀ F (bp F R_u * a F) < cohnGrade₀ F (bp F R_u) + cohnGrade₀ F (a F) := by
  rw [cohnGrade₀_R_u, cohnGrade₀_a, add_zero]
  exact lt_of_le_of_lt cohnGrade₀_R_u_mul_a_le (by decide)

/-- Hence no `AddValuation` on `A` agrees with Cohn's grade: the target
`cohnGrade : AddValuation (A F) (WithTop ℤ)` of the (since deleted) 1961-route `Interface.lean` cannot be "Cohn's grade, defined
exactly as Cohn defines it". -/
theorem not_exists_addValuation_eq_cohnGrade₀ [Nontrivial F] :
    ¬ ∃ v : AddValuation (A F) (WithTop ℤ), ∀ x, v x = cohnGrade₀ F x := by
  rintro ⟨v, hv⟩
  have h := v.map_mul (bp F R_u) (a F)
  rw [hv, hv, hv] at h
  exact (ne_of_lt cohnGrade₀_mul_lt) h

end DartLean.R_205.Grade.Counterexample
