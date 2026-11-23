module

public import DartLean.Slop.RingProperties.P_144.Def
public import DartLean.Slop.Rings.R_170.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.RingProperties.P_43.Def
public import DartLean.Slop.Rings.R_170.Subsets
public import DartLean.Slop.Triangular.TriangularCommCorners

@[expose] public section

/-! # `R_170`: ring-property facts

Proofs of `P_m` facts about `R_170` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- DART records `PROP_000038` (directly irreducible) as **true** for `RING_000170`.

Commuting with `c170 0 1 0 0` forces `a = r`, and commuting with `c170 1 0 0 0` forces
`p = s = 0`; so the only central elements are `c170 a 0 a 0`, i.e. `0` and `1`. -/
@[dart_ring_property]
theorem P_38_R_170 : P_38 R_170 := by
  intro x hidem hcentral
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  have h1 := hcentral (c170 0 1 0 0)
  have h2 := hcentral (c170 1 0 0 0)
  rw [c170_mul, c170_mul, c170_eq_iff] at h1 h2
  have har : a = r := by simpa using h1.2.1
  have hp : p = 0 := by
    have := h2.2.1
    simp at this
    simpa using this.symm
  have hs : s = 0 := by
    have := h2.2.2.2
    simpa using this
  subst hp; subst hs; subst har
  rcases DartLean.SemiArtinianCompletion.zmod2_cases a with rfl | rfl
  · exact Or.inl c170_zero.symm
  · exact Or.inr c170_one.symm

end

section

namespace R_170

/-- Commutators of `R_170` lie in its Jacobson radical: the two ring maps `α`, `ρ` onto `𝔽₂`
kill every commutator, and `J(R_170) = ker α ∩ ker ρ`. -/
theorem commutator_mem_jacobson (x y : R_170) :
    x * y - y * x ∈ Ring.jacobson R_170 := by
  rw [mem_jacobson_iff]
  constructor
  · rw [map_sub, map_mul, map_mul]; ring
  · rw [map_sub, map_mul, map_mul]; ring

end R_170

end

section

namespace R_170

/-! ### `RING_000170` is compressible

`PROP_000144` asks that `Z(eRe) = e Z(R) e` for every idempotent `e`.

For `R_170` the centre is as small as possible, `Z(R_170) = {0, 1}` (testing against `P` forces
`a = r`, testing against `A` forces `p = s = 0`), so the right-hand side is always `{0, e}`.
And the left-hand side is `{0, e}` too, for a simple reason: the ten idempotents of `R_170` are
`0`, `1`, and eight **primitive** ones (`a + r = 1`), and for a primitive `e` the corner `eR_170e`
already has only the two elements `0` and `e`.  For `e = 1` the corner is `R_170` and its centre
is `Z(R_170) = {0, 1}`; for `e = 0` both sides are `{0}`. -/

end R_170

end

section

namespace R_170

/-! ### `RING_000170` (the basic ring of Nakayama's QF ring) is involutive

DART's recorded reason for `PROP_000163` is *"map that swaps `p` for `s` in the description"*,
i.e.

`[[a,p,0,0],[0,r,0,0],[0,0,r,s],[0,0,0,a]] ↦ [[a,s,0,0],[0,r,0,0],[0,0,r,p],[0,0,0,a]]`.

In the parametrization `c170 a p r s` of `R_170/Def.lean` the multiplication is
`c170 a p r s * c170 a' p' r' s' = c170 (a a') (a p' + p r') (r r') (r s' + s a')`, and swapping
`p ↔ s` exchanges the two off-diagonal formulas, so the map is anti-multiplicative.  (Read
blockwise: `R_170` is the pullback `{(M, N) ∈ T₂(𝔽₂)² : N = M` with the diagonal reversed`}`, and
this map is `(M, N) ↦ (F N, F M)` for `F` the antidiagonal reflection of `T₂(𝔽₂)`.) -/

/-- The four parameters of an element of `R_170`, chosen by `c170_surjective`. -/
noncomputable def prm (x : R_170) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  Classical.choose (p := fun v : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 =>
      x = c170 v.1 v.2.1 v.2.2.1 v.2.2.2)
    (by obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x; exact ⟨(a, p, r, s), rfl⟩)

theorem c170_prm (x : R_170) : c170 (prm x).1 (prm x).2.1 (prm x).2.2.1 (prm x).2.2.2 = x :=
  (Classical.choose_spec (p := fun v : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 =>
      x = c170 v.1 v.2.1 v.2.2.1 v.2.2.2)
    (by obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x; exact ⟨(a, p, r, s), rfl⟩)).symm

theorem prm_c170 (a p r s : ZMod 2) : prm (c170 a p r s) = (a, p, r, s) := by
  have h := c170_prm (c170 a p r s)
  rw [c170_eq_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- DART's involution: swap the two off-diagonal entries `p` and `s`. -/
noncomputable def flip (x : R_170) : R_170 :=
  c170 (prm x).1 (prm x).2.2.2 (prm x).2.2.1 (prm x).2.1

@[simp] theorem flip_c170 (a p r s : ZMod 2) : flip (c170 a p r s) = c170 a s r p := by
  rw [flip, prm_c170]

/-- **`p ↔ s` is an involutive anti-automorphism of `RING_000170`.** -/
@[instance_reducible]
noncomputable def starRing : StarRing R_170 where
  star := flip
  star_involutive x := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    rw [flip_c170, flip_c170]
  star_mul x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_mul, flip_c170, flip_c170, flip_c170, c170_mul, c170_eq_iff]
    refine ⟨mul_comm _ _, ?_, mul_comm _ _, ?_⟩ <;> ring
  star_add x y := by
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
    rw [c170_add, flip_c170, flip_c170, flip_c170, c170_add]

end R_170

/-- **`PROP_000163` ("involutive") for `RING_000170`**, the basic ring of Nakayama's QF ring. -/
@[dart_ring_property]
theorem P_163_R_170 : P_163 R_170 := ⟨R_170.starRing⟩

end

end DartLean
