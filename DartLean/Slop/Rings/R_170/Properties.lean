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

/-- DART records `PROP_000043` (finite) as **true** for `RING_000170`: it has `16` elements
(`R_170_natCard_eq`). -/
@[dart_ring_property]
theorem P_43_R_170 : P_43 R_170 := inferInstanceAs (Finite R_170)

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

/-- **`PROP_000096` (quasi-duo) for `RING_000170`**, on the left. -/
@[dart_ring_property]
theorem P_96_left_R_170 : P_96.left R_170 :=
  DartLean.P_96_of_commutator_mem_jacobson commutator_mem_jacobson

/-- **`PROP_000096` (quasi-duo) for `RING_000170`**, on the right. -/
@[dart_ring_property]
theorem P_96_right_R_170 : P_96.right R_170 :=
  P_96.well_defined revEquiv P_96_left_R_170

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

theorem center_R_170 : Set.center R_170 = {0, 1} := by
  ext x
  obtain ⟨a, p, r, s, rfl⟩ := c170_surjective x
  rw [Semigroup.mem_center_iff]
  constructor
  · intro hx
    have h1 := hx (c170 0 1 0 0)
    have h2 := hx (c170 1 0 0 0)
    rw [c170_mul, c170_mul, c170_eq_iff] at h1 h2
    have key : ∀ a p r s : ZMod 2,
        (0 * a = a * 0 ∧ 0 * p + 1 * r = a * 1 + p * 0 ∧ 0 * r = r * 0 ∧
          0 * s + 0 * a = r * 0 + s * 0) →
        (1 * a = a * 1 ∧ 1 * p + 0 * r = a * 0 + p * 0 ∧ 0 * r = r * 0 ∧
          0 * s + 0 * a = r * 0 + s * 1) →
        (a = 0 ∧ p = 0 ∧ r = 0 ∧ s = 0) ∨ (a = 1 ∧ p = 0 ∧ r = 1 ∧ s = 0) := by decide
    rcases key a p r s h1 h2 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl c170_zero.symm
    · exact Or.inr c170_one.symm
  · rintro (h | h) <;> rw [h] <;> intro g <;> simp

/-- For a **primitive** idempotent `e` (one with `a + r = 1`) the corner `eR_170e` is `{0, e}`. -/
theorem corner_of_primitive {a p r s : ZMod 2} (h : a + r = 1) (y : R_170) :
    c170 a p r s * y * c170 a p r s = 0 ∨
      c170 a p r s * y * c170 a p r s = c170 a p r s := by
  obtain ⟨a', p', r', s', rfl⟩ := c170_surjective y
  rw [c170_mul, c170_mul, c170_zero, c170_eq_iff, c170_eq_iff]
  have key : ∀ a p r s a' p' r' s' : ZMod 2, a + r = 1 →
      ((a * a' * a = 0 ∧ a * a' * p + (a * p' + p * r') * r = 0 ∧ r * r' * r = 0 ∧
        r * r' * s + (r * s' + s * a') * a = 0) ∨
       (a * a' * a = a ∧ a * a' * p + (a * p' + p * r') * r = p ∧ r * r' * r = r ∧
        r * r' * s + (r * s' + s * a') * a = s)) := by decide
  exact key a p r s a' p' r' s' h

theorem cornerCenter_eq {e : R_170} (he : IsIdempotentElem e) : cornerCenter e = {0, e} := by
  have hmem : ∀ x : R_170, x ∈ cornerCenter e ↔
      (x ∈ Set.range (fun r : R_170 => e * r * e) ∧
        ∀ y ∈ Set.range (fun r : R_170 => e * r * e), x * y = y * x) := fun _ => Iff.rfl
  refine Set.eq_of_subset_of_subset (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨⟨y, hy⟩, hcomm⟩ := hx
    obtain ⟨a, p, r, s, rfl⟩ := c170_surjective e
    have hy' : c170 a p r s * y * c170 a p r s = x := hy
    rcases (zmod2_c170_idem_iff a p r s).mp (c170_isIdempotentElem_iff.mp he) with hprim | hps
    · rcases corner_of_primitive hprim y with h0 | h1
      · exact Or.inl (hy' ▸ h0)
      · exact Or.inr (hy' ▸ h1)
    · obtain ⟨rfl, rfl⟩ := hps
      rcases DartLean.SemiArtinianCompletion.zmod2_cases a with rfl | rfl <;> rcases DartLean.SemiArtinianCompletion.zmod2_cases r with rfl | rfl
      · -- `e = 0`
        left
        rw [← hy', show (c170 0 0 0 0 : R_170) = 0 from c170_zero.symm, zero_mul, mul_zero]
      · -- `e = c170 0 0 1 0` is primitive
        rcases corner_of_primitive (a := 0) (p := 0) (r := 1) (s := 0) (by decide) y with h0 | h1
        · exact Or.inl (hy' ▸ h0)
        · exact Or.inr (hy' ▸ h1)
      · -- `e = c170 1 0 0 0` is primitive
        rcases corner_of_primitive (a := 1) (p := 0) (r := 0) (s := 0) (by decide) y with h0 | h1
        · exact Or.inl (hy' ▸ h0)
        · exact Or.inr (hy' ▸ h1)
      · -- `e = 1`: the corner is all of `R_170`, and its centre is `Z(R_170) = {0, 1}`
        have he1 : (c170 1 0 1 0 : R_170) = 1 := c170_one.symm
        have hxc : x ∈ Set.center R_170 := by
          rw [Semigroup.mem_center_iff]
          intro g
          refine (hcomm g ⟨g, ?_⟩).symm
          change c170 1 0 1 0 * g * c170 1 0 1 0 = g
          rw [he1, one_mul, mul_one]
        rw [center_R_170] at hxc
        rcases hxc with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [he1]; exact Set.mem_singleton_iff.mp h)
  · have h0 : (0 : R_170) ∈ cornerCenter e := ⟨⟨0, by simp⟩, by simp⟩
    have he' : e ∈ cornerCenter e := by
      refine ⟨⟨e, ?_⟩, ?_⟩
      · change e * e * e = e
        rw [he.eq, he.eq]
      · rintro _ ⟨z, rfl⟩
        change e * (e * z * e) = (e * z * e) * e
        calc e * (e * z * e) = (e * e) * z * e := by noncomm_ring
          _ = e * z * e := by rw [he.eq]
          _ = e * z * (e * e) := by rw [he.eq]
          _ = (e * z * e) * e := by noncomm_ring
    rcases hx with h | h
    · rw [h]; exact h0
    · rw [h]; exact he'

theorem centerCorner_eq {e : R_170} (he : IsIdempotentElem e) : centerCorner e = {0, e} := by
  rw [centerCorner, center_R_170]
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, (rfl | rfl), rfl⟩
    · exact Or.inl (by rw [mul_zero, zero_mul])
    · exact Or.inr (by rw [mul_one, he.eq])
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, by rw [mul_zero, zero_mul]⟩
    · exact ⟨1, Or.inr rfl, by rw [mul_one, he.eq]⟩

/-- **`PROP_000144` (compressible) for `RING_000170`.** -/
@[dart_ring_property]
theorem P_144_R_170 : P_144 R_170 := fun _e he =>
  (cornerCenter_eq he).trans (centerCorner_eq he).symm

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
