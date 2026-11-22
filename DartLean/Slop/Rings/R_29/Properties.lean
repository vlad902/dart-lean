module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_29.Def
public import DartLean.Slop.Triangular.TriangularCommCorners
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_40.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_29.Symmetry
public import DartLean.Slop.RingProperties.P_95.Meta
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.Matrix.CompressibleInjective

@[expose] public section

/-! # `R_29`: ring-property facts

Proofs of `P_m` facts about `R_29` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000034` (2-primal) for `RING_000029`** (Osofsky's 32-element ring), DART's
`has_on_left = true`, with reason *"the prime radical is `[[(2), (2)], [0, (2)]]` and that is
nilpotent"*.  The generic triangular argument gives the stronger statement that every prime
two-sided ideal is completely prime. -/
@[dart_ring_property]
theorem P_34_R_29 : P_34 R_29 :=
  Triangular.P_34 (A := ZMod 4) (B := ZMod 4) (N := R_29N) (fun _ _ => mul_comm _ _)
    (fun _ _ => mul_comm _ _)

end

section

/-- `RING_000029` (Osofsky's `32`-element ring `[[ℤ/(4), (2)], [0, ℤ/(4)]]`) is **directly irreducible** (`PROP_000038`): its only central idempotents are `0`
and `1`.  For a triangular ring `[[A, N], [0, B]]` with `N ≠ 0` this only needs the corner rings
`A`, `B` to have trivial idempotents — see `Triangular.central_isIdempotentElem_eq`. -/
@[dart_ring_property]
theorem P_38_R_29 : P_38 R_29 := by
  dsimp [P_38]
  exact fun p hp hc =>
    Triangular.central_isIdempotentElem_eq (A := ZMod 4) (B := ZMod 4) (N := R_29N)
      (fun a ha => zmod_four_isIdempotentElem_eq a ha) (fun b hb => zmod_four_isIdempotentElem_eq b hb) p hp hc

end

section

/-- `RING_000029` (Osofsky's `32`-element ring `[[ℤ/(4), (2)], [0, ℤ/(4)]]`) is **not Abelian** (`PROP_000040`): the diagonal idempotent
`e = [[1, 0], [0, 0]]` does not commute with a nonzero off-diagonal entry `[[0, n], [0, 0]]`. -/
@[dart_ring_property]
theorem not_P_40_R_29 : ¬ P_40 R_29 := by
  dsimp [P_40]
  intro h
  obtain ⟨f, hf, x, hx⟩ :=
    Triangular.exists_not_commute_isIdempotentElem (A := ZMod 4) (B := ZMod 4) (N := R_29N)
  exact hx (h f hf x)

end

section

/-- `RING_000029` is **finite** (`PROP_000043`): it has `4 · 4 · 2 = 32` elements. -/
@[dart_ring_property]
theorem P_43_R_29 : P_43 R_29 := by
  dsimp [P_43]
  infer_instance

end

section

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_000029`.  It is
immediate from `PROP_000043`: the ring is finite, and a finite ring is left Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_29 : P_63.left R_29 := inferInstanceAs (IsArtinianRing R_29)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_29ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_29 : P_63.right R_29 := by
  have : Finite R_29ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_29ᵐᵒᵖ)

end

section

/-! ### `RING_000029` is a Kasch ring on both sides

DART records `PROP_000081` for Osofsky's `32`-element ring as `has_on_left = has_on_right = true`,
both directly input, citing Lam, *Lectures on Modules and Rings*, p. 285.

The criterion used is the annihilator one (`p81_left_of_forall_isMaximal_ann`, Nicholson–Yousif
Prop. 1.44): every maximal left ideal must have nonzero right annihilator.

`R_29` has exactly two maximal left ideals, `m₁ = {x | x₁₁ ∈ (2)}` and `m₂ = {x | x₂₂ ∈ (2)}` —
they are the preimages of the two maximal ideals of `R/J ≅ 𝔽₂ × 𝔽₂`.  The argument below does not
need that classification, only the containment: a maximal left ideal `m` contains `J(R)`, hence all
off-diagonal matrices, so if it contained an element with odd `(1,1)` entry *and* one with odd
`(2,2)` entry it would contain `[[1,0],[0,0]]` and `[[0,0],[0,1]]`, hence `1`.  Therefore
`m ⊆ m₁` or `m ⊆ m₂`, and the corresponding annihilators are `[[0,1],[0,0]]` and `[[0,0],[0,2]]`.

The right cell is DART's *"(symmetry)"*: `R_29 ≅ R_29ᵐᵒᵖ` (`R_29_left_iff_right`).
-/

namespace R_29

theorem diagA_mul (c a b : ZMod 4) (n : ZMod 2) :
    mk c 0 0 * mk a b n = mk (c * a) 0 (R_29cast c * n) := by
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨rfl, by ring, by simp⟩

theorem diagB_mul (d a b : ZMod 4) (n : ZMod 2) :
    mk 0 d 0 * mk a b n = mk 0 (d * b) 0 := by
  rw [mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨by ring, rfl, ?_⟩
  have h : R_29cast 0 = 0 := by decide
  rw [h, zero_mul, zero_mul, add_zero]

theorem mul_offOne (a b : ZMod 4) (n : ZMod 2) :
    mk a b n * mk 0 0 1 = mk 0 0 (R_29cast a) := by
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨by ring, by ring, by simp⟩

theorem mul_diagTwo (a b : ZMod 4) (n : ZMod 2) :
    mk a b n * mk 0 2 0 = mk 0 (2 * b) 0 := by
  rw [mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
  have h : R_29cast 2 = 0 := by decide
  rw [h, mul_zero, mul_zero, add_zero]

end R_29

/-- **Every maximal left ideal of `R_29` is contained in one of the two ideals `{x | x₁₁ even}`,
`{x | x₂₂ even}`.** -/
theorem R_29_maximal_le (m : Ideal R_29) (hm : m.IsMaximal) :
    (∀ x ∈ m, R_29cast x.fst.1 = 0) ∨ (∀ x ∈ m, R_29cast x.fst.2 = 0) := by
  have hsq : ∀ a : ZMod 4, R_29cast a ≠ 0 → a * a = 1 := by decide
  have hsplit : ∀ t : ZMod 2, R_29.mk 1 0 t - R_29.mk 0 0 t = R_29.mk 1 0 0 := by
    intro t
    rw [sub_eq_iff_eq_add, R_29.mk_add_mk]
    exact R_29.mk_eq_mk_iff.mpr ⟨by ring, by ring, by ring⟩
  have hJ : ∀ t : ZMod 2, R_29.mk 0 0 t ∈ m := fun t =>
    Ring.jacobson_le_of_isMaximal m (Triangular.off_mem_jacobson (A := ZMod 4) (B := ZMod 4)
      (R_29N.of t))
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hxm, hx⟩, ⟨y, hym, hy⟩⟩ := hc
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
  obtain ⟨a', b', n', rfl⟩ := R_29.exists_mk y
  rw [R_29.fst_mk] at hx hy
  -- `[[1,0],[0,0]] ∈ m`
  have h1 : R_29.mk 1 0 0 ∈ m := by
    have hin : R_29.mk a 0 0 * R_29.mk a b n ∈ m := m.mul_mem_left _ hxm
    rw [R_29.diagA_mul, hsq a hx] at hin
    have hsub := m.sub_mem hin (hJ (R_29cast a * n))
    rwa [hsplit] at hsub
  -- `[[0,0],[0,1]] ∈ m`
  have h2 : R_29.mk 0 1 0 ∈ m := by
    have hin : R_29.mk 0 b' 0 * R_29.mk a' b' n' ∈ m := m.mul_mem_left _ hym
    rwa [R_29.diagB_mul, hsq b' hy] at hin
  have hone : (1 : R_29) ∈ m := by
    have := m.add_mem h1 h2
    rwa [R_29.mk_add_mk, show (1 : ZMod 4) + 0 = 1 from by ring,
      show (0 : ZMod 4) + 1 = 1 from by ring, show (0 : ZMod 2) + 0 = 0 from by ring,
      R_29.mk_one] at this
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

/-- **`PROP_000081` (Kasch) holds for `RING_000029` on the left.** -/
@[dart_ring_property]
theorem P_81_left_R_29 : P_81.left R_29 := by
  refine p81_left_of_forall_isMaximal_ann fun m hm => ?_
  rcases R_29_maximal_le m hm with h | h
  · refine ⟨R_29.mk 0 0 1, ?_, fun x hx => ?_⟩
    · intro hc
      rw [← R_29.mk_zero] at hc
      exact absurd (R_29.mk_eq_mk_iff.mp hc).2.2 (by decide)
    · obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
      rw [R_29.mul_offOne]
      have := h _ hx
      rw [R_29.fst_mk] at this
      rw [this, R_29.mk_zero]
  · refine ⟨R_29.mk 0 2 0, ?_, fun x hx => ?_⟩
    · intro hc
      rw [← R_29.mk_zero] at hc
      exact absurd (R_29.mk_eq_mk_iff.mp hc).2.1 (by decide)
    · obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
      rw [R_29.mul_diagTwo]
      have hb := h _ hx
      rw [R_29.fst_mk] at hb
      have hzero : ∀ c : ZMod 4, R_29cast c = 0 → 2 * c = 0 := by decide
      rw [hzero b hb, R_29.mk_zero]

/-- **`PROP_000081` (Kasch) holds for `RING_000029` on the right.** -/
@[dart_ring_property]
theorem P_81_right_R_29 : P_81.right R_29 :=
  (R_29_left_iff_right P_81).mp P_81_left_R_29

end

section

/-! ### `RING_000029` is not principally injective on either side

DART records `PROP_000095` for Osofsky's `32`-element ring as `has_on_left = has_on_right = false`,
both directly input, citing Lam, *Exercises in Classical Ring Theory*, p. 212–213.

A ring is left P-injective iff `l(r(a)) = Ra` for every `a`; equivalently, every `R`-linear
`f : Ra → R` is right multiplication by a ring element.  Here `a = [[0,1],[0,0]]` fails it:

* `Ra = {0, a}` (a two-element left ideal — `R` acts on it through the `(1,1)` entry mod `2`);
* the assignment `a ↦ [[2,0],[0,0]]` is `R`-linear on `Ra` (`R_29.pinj`), because
  `2·(r₁₁ mod 2) = 2 r₁₁` in `ℤ/(4)`;
* but `aR = {0, a}` too, so `[[2,0],[0,0]] ∉ aR` and the map is not right multiplication by
  anything — `a · d = [[0, d₂₂ mod 2],[0,0]]` always has zero `(1,1)` entry.

The right cell is DART's *"(symmetry)"* — `R_29 ≅ R_29ᵐᵒᵖ` (`R_29_left_iff_right`).
-/

/-- The section `ℤ/(2) → ℤ/(4)` of reduction, `t ↦ t.val`. -/
def zlift (t : ZMod 2) : ZMod 4 := (t.val : ZMod 4)

namespace R_29

theorem entry_add (p q : R_29) : (p + q).entry = p.entry + q.entry := by
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [mk_add_mk, entry_mk, entry_mk, entry_mk]

theorem mul_offOne' (a b : ZMod 4) (n : ZMod 2) :
    mk 0 0 1 * mk a b n = mk 0 0 (R_29cast b) := by
  rw [mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
  have h : R_29cast 0 = 0 := by decide
  rw [h, zero_mul, one_mul, zero_add]

theorem offMul (a b : ZMod 4) (n t : ZMod 2) :
    mk a b n * mk 0 0 t = mk 0 0 (R_29cast a * t) := by
  rw [mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
  have h : R_29cast 0 = 0 := by decide
  rw [h, mul_zero, add_zero]

/-- Every element of `R · [[0,1],[0,0]]` is off-diagonal. -/
theorem eq_off_of_mem_span {x : R_29} (hx : x ∈ Ideal.span ({mk 0 0 1} : Set R_29)) :
    x = mk 0 0 x.entry := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul] at hc
  obtain ⟨a, b, n, rfl⟩ := exists_mk c
  rw [offMul, mul_one] at hc
  rw [← hc, entry_mk]

theorem fst_snd_eq_zero_of_mem_span {x : R_29} (hx : x ∈ Ideal.span ({mk 0 0 1} : Set R_29)) :
    x.fst.2 = 0 := by
  conv_lhs => rw [eq_off_of_mem_span hx]
  rw [fst_mk]

/-- The `R_29`-linear map `R · [[0,1],[0,0]] → R_29` sending `[[0,1],[0,0]] ↦ [[2,0],[0,0]]`. -/
def pinj : (Ideal.span ({mk 0 0 1} : Set R_29)) →ₗ[R_29] R_29 where
  toFun x := mk (2 * zlift (x : R_29).entry) 0 0
  map_add' x y := by
    have h : ((x + y : Ideal.span ({mk 0 0 1} : Set R_29)) : R_29) = (x : R_29) + y := rfl
    have hz : ∀ s t : ZMod 2, 2 * zlift (s + t) = 2 * zlift s + 2 * zlift t := by decide
    rw [h, entry_add, hz, mk_add_mk, add_zero, add_zero]
  map_smul' r x := by
    have hmul : ((r • x : Ideal.span ({mk 0 0 1} : Set R_29)) : R_29) = r * (x : R_29) := rfl
    have hx := eq_off_of_mem_span x.property
    obtain ⟨a, b, n, hr⟩ := exists_mk r
    have hentry : (r * (x : R_29)).entry = R_29cast r.fst.1 * (x : R_29).entry := by
      conv_lhs => rw [hr, hx]
      rw [offMul, entry_mk, hr, fst_mk]
    have hkey : ∀ (a : ZMod 4) (t : ZMod 2), 2 * zlift (R_29cast a * t) = a * (2 * zlift t) := by
      decide
    change mk (2 * zlift ((r • x : Ideal.span ({mk 0 0 1} : Set R_29)) : R_29).entry) 0 0
      = r * mk (2 * zlift (x : R_29).entry) 0 0
    rw [hmul, hentry, hkey, hr, mk_mul_mk, fst_mk]
    refine mk_eq_mk_iff.mpr ⟨rfl, by ring, ?_⟩
    have h : R_29cast 0 = 0 := by decide
    rw [h, mul_zero, mul_zero, add_zero]

end R_29

/-- **`PROP_000095` (principally injective) fails for `RING_000029` on the left.** -/
@[dart_ring_property]
theorem not_P_95_left_R_29 : ¬ P_95.left R_29 := by
  intro h
  obtain ⟨g, hg⟩ := h (R_29.mk 0 0 1) R_29.pinj
  have ha : R_29.mk 0 0 1 ∈ Ideal.span ({R_29.mk 0 0 1} : Set R_29) := Ideal.subset_span rfl
  have hval := hg _ ha
  rw [IdealHomExtension.apply_eq_mul] at hval
  obtain ⟨d₁, d₂, dn, hd⟩ := R_29.exists_mk (g 1)
  rw [hd, R_29.mul_offOne'] at hval
  have hrhs : R_29.pinj ⟨R_29.mk 0 0 1, ha⟩ = R_29.mk 2 0 0 := by
    change R_29.mk (2 * zlift (R_29.mk 0 0 1).entry) 0 0 = R_29.mk 2 0 0
    rw [R_29.entry_mk]
    exact R_29.mk_eq_mk_iff.mpr ⟨by decide, rfl, rfl⟩
  rw [hrhs] at hval
  exact absurd (R_29.mk_eq_mk_iff.mp hval).1 (by decide)

/-- **`PROP_000095` (principally injective) fails for `RING_000029` on the right.** -/
@[dart_ring_property]
theorem not_P_95_right_R_29 : ¬ P_95.right R_29 :=
  fun hr => not_P_95_left_R_29 ((R_29_left_iff_right P_95).mpr hr)

end

section

/-! ### `RING_000029` is compressible

DART records `PROP_000144` for Osofsky's `32`-element ring as `has_on_left = true`, with the
reason *"routine computation"*.  `P_144` asks that `Z(eRe) = e Z(R) e` for every idempotent `e`.

`R_29` has exactly six idempotents: `0`, `1`, `[[1,n],[0,0]]` and `[[0,n],[0,1]]` for `n ∈ ℤ/(2)`
(`R_29_isIdempotentElem_cases`).  For `e = 0` and `e = 1` both sides are `{0}` and `Z(R)`.  For the
remaining four, the corner `eRe` is a *commutative* four-element ring — `{[[a,ā n],[0,0]]}`
respectively `{[[0, n b̄],[0,b]]}`, indexed by the corresponding corner entry of `ℤ/(4)` — so
`Z(eRe) = eRe`; and every one of those elements is already `e z e` for the central element
`z = [[a,0],[0,a]]` (resp. `[[b,0],[0,b]]`), whose two diagonal entries agree, so
`e Z(R) e = eRe` too.
-/

namespace R_29

theorem isIdempotentElem_iff {a b : ZMod 4} {n : ZMod 2} :
    IsIdempotentElem (mk a b n) ↔
      a * a = a ∧ b * b = b ∧ R_29cast a * n + n * R_29cast b = n := by
  rw [show IsIdempotentElem (mk a b n) ↔ mk a b n * mk a b n = mk a b n from Iff.rfl,
    mk_mul_mk, mk_eq_mk_iff]

/-- `[[a,0],[0,a]]` is central in `R_29` for every `a`. -/
theorem mem_center_diag (a : ZMod 4) : mk a a 0 ∈ Set.center R_29 := by
  rw [Semigroup.mem_center_iff]
  intro g
  obtain ⟨a', b', n', rfl⟩ := exists_mk g
  rw [mk_mul_mk, mk_mul_mk]
  refine mk_eq_mk_iff.mpr ⟨mul_comm _ _, mul_comm _ _, ?_⟩
  rw [mul_zero, zero_add, zero_mul, add_zero]
  exact mul_comm _ _

end R_29

/-- The six idempotents of `R_29`. -/
theorem R_29_isIdempotentElem_cases {a b : ZMod 4} {n : ZMod 2}
    (h : IsIdempotentElem (R_29.mk a b n)) :
    (a = 0 ∧ b = 0 ∧ n = 0) ∨ (a = 1 ∧ b = 1 ∧ n = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  have hd : ∀ (a b : ZMod 4) (n : ZMod 2),
      (a * a = a ∧ b * b = b ∧ R_29cast a * n + n * R_29cast b = n) →
      (a = 0 ∧ b = 0 ∧ n = 0) ∨ (a = 1 ∧ b = 1 ∧ n = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
    decide
  exact hd a b n (R_29.isIdempotentElem_iff.mp h)

theorem cornerCenter_one_eq_centerCorner {R : Type*} [Ring R] : cornerCenter (1 : R) = centerCorner (1 : R) := by
  have hr : (Set.range fun r : R => (1 : R) * r * 1) = Set.univ := by
    ext x; exact ⟨fun _ => trivial, fun _ => ⟨x, by simp⟩⟩
  ext x
  rw [cornerCenter, centerCorner, Set.mem_ofPred_eq, hr]
  constructor
  · rintro ⟨-, hc⟩
    exact ⟨x, Semigroup.mem_center_iff.mpr fun g => (hc g (Set.mem_univ g)).symm, by simp⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Set.mem_univ _, fun y _ => ?_⟩
    change (1 : R) * z * 1 * y = y * ((1 : R) * z * 1)
    rw [one_mul, mul_one]
    exact (Semigroup.mem_center_iff.mp hz y).symm

@[dart_ring_property]
theorem P_144_R_29 : P_144 R_29 := by
  intro e he
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk e
  have hzero : R_29cast (0 : ZMod 4) = 0 := by decide
  have hone : R_29cast (1 : ZMod 4) = 1 := by decide
  rcases R_29_isIdempotentElem_cases he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · rw [R_29.mk_zero]; exact DartLean.cornerCenter_zero
  · rw [R_29.mk_one]; exact cornerCenter_one_eq_centerCorner
  · -- `e = [[1, n], [0, 0]]`
    have hcorner : ∀ (a' b' : ZMod 4) (n' : ZMod 2),
        R_29.mk 1 0 n * R_29.mk a' b' n' * R_29.mk 1 0 n
          = R_29.mk a' 0 (R_29cast a' * n) := by
      intro a' b' n'
      rw [R_29.mk_mul_mk, R_29.mk_mul_mk]
      refine R_29.mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
      simp only [hzero, mul_zero, add_zero, one_mul]
    have hmem : ∀ x : R_29, (x ∈ Set.range fun r : R_29 => R_29.mk 1 0 n * r * R_29.mk 1 0 n)
        ↔ ∃ c : ZMod 4, x = R_29.mk c 0 (R_29cast c * n) := by
      intro x
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨a', b', n', rfl⟩ := R_29.exists_mk r
        have hr' : R_29.mk 1 0 n * R_29.mk a' b' n' * R_29.mk 1 0 n = x := hr
        exact ⟨a', by rw [← hr', hcorner]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨R_29.mk c 0 0, hcorner c 0 0⟩
    have hcomm : ∀ c c' : ZMod 4,
        R_29.mk c 0 (R_29cast c * n) * R_29.mk c' 0 (R_29cast c' * n)
          = R_29.mk c' 0 (R_29cast c' * n) * R_29.mk c 0 (R_29cast c * n) := by
      intro c c'
      rw [R_29.mk_mul_mk, R_29.mk_mul_mk]
      refine R_29.mk_eq_mk_iff.mpr ⟨mul_comm _ _, by ring, ?_⟩
      simp only [hzero, mul_zero, add_zero]
      ring
    ext x
    rw [cornerCenter, centerCorner, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxr, -⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      exact ⟨R_29.mk c c 0, R_29.mem_center_diag c, hcorner c c 0⟩
    · rintro ⟨z, -, hzx⟩
      have hxr : x ∈ Set.range fun r : R_29 => R_29.mk 1 0 n * r * R_29.mk 1 0 n := ⟨z, hzx⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      refine ⟨hxr, fun y hy => ?_⟩
      obtain ⟨c', rfl⟩ := (hmem y).mp hy
      exact hcomm c c'
  · -- `e = [[0, n], [0, 1]]`
    have hcorner : ∀ (a' b' : ZMod 4) (n' : ZMod 2),
        R_29.mk 0 1 n * R_29.mk a' b' n' * R_29.mk 0 1 n
          = R_29.mk 0 b' (n * R_29cast b') := by
      intro a' b' n'
      rw [R_29.mk_mul_mk, R_29.mk_mul_mk]
      refine R_29.mk_eq_mk_iff.mpr ⟨by ring, by ring, ?_⟩
      simp only [hzero, hone, zero_mul, zero_add, mul_one]
    have hmem : ∀ x : R_29, (x ∈ Set.range fun r : R_29 => R_29.mk 0 1 n * r * R_29.mk 0 1 n)
        ↔ ∃ c : ZMod 4, x = R_29.mk 0 c (n * R_29cast c) := by
      intro x
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨a', b', n', rfl⟩ := R_29.exists_mk r
        have hr' : R_29.mk 0 1 n * R_29.mk a' b' n' * R_29.mk 0 1 n = x := hr
        exact ⟨b', by rw [← hr', hcorner]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨R_29.mk 0 c 0, hcorner 0 c 0⟩
    have hcomm : ∀ c c' : ZMod 4,
        R_29.mk 0 c (n * R_29cast c) * R_29.mk 0 c' (n * R_29cast c')
          = R_29.mk 0 c' (n * R_29cast c') * R_29.mk 0 c (n * R_29cast c) := by
      intro c c'
      rw [R_29.mk_mul_mk, R_29.mk_mul_mk]
      refine R_29.mk_eq_mk_iff.mpr ⟨by ring, mul_comm _ _, ?_⟩
      simp only [hzero, zero_mul, zero_add]
      ring
    ext x
    rw [cornerCenter, centerCorner, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxr, -⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      exact ⟨R_29.mk c c 0, R_29.mem_center_diag c, hcorner c c 0⟩
    · rintro ⟨z, -, hzx⟩
      have hxr : x ∈ Set.range fun r : R_29 => R_29.mk 0 1 n * r * R_29.mk 0 1 n := ⟨z, hzx⟩
      obtain ⟨c, rfl⟩ := (hmem x).mp hxr
      refine ⟨hxr, fun y hy => ?_⟩
      obtain ⟨c', rfl⟩ := (hmem y).mp hy
      exact hcomm c c'

end

end DartLean
