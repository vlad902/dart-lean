module

public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.RingProperties.P_19.Meta
public import DartLean.Slop.Rings.R_72.Basic19
public import Mathlib.Algebra.Algebra.ZMod
public import TauCeti.RingTheory.Idempotents.Corner.Basic

@[expose] public section

namespace DartLean

namespace R_72

/-! # `RING_000072` is quasi-Frobenius (`PROP_000019`)

DART records `PROP_000019` as **true** for `RING_000072` (Lam, *Lectures on Modules and Rings*,
p. 429): Nakayama's `9`-dimensional `𝔽₂`-algebra is QF but **not** Frobenius.  Because it is not
Frobenius there is no nondegenerate associative form on `R_72` itself, so `FrobeniusAlgebra`'s
criterion cannot be applied directly.

The route taken here is Morita reduction to the **basic algebra**.  `f = e₁ + g` (the `(1,1)`
matrix unit of the `M₂(𝔽₂)` block plus the idempotent of the scalar block) is a full idempotent,
and the corner `Λ = f R f` is the `4`-dimensional algebra with basis `e₁, g, α, β`
(`α` = the `p` slot, `β` = the `s` slot) and multiplication

`(a, p, r, s)·(a', p', r', s') = (a a', a p' + p r', r r', r s' + s a')`,

i.e. the Nakayama algebra `kQ / rad²` of the two-arrow quiver `1 ⇄ 2`.  That algebra **is**
Frobenius, with form `λ (a, p, r, s) = p + s`: the matrix of `(x, y) ↦ λ (x y)` in the basis
`e₁, g, α, β` is a permutation matrix.  So `P_19 Λ` follows from `FrobeniusAlgebra.P_19_of_form`,
and `Corner.corner_isMoritaEquivalent` + `MP_1_P_19` transports it back to `R_72`.

The two dead ends checked first: `Dieudonne.P_19_of_isSimpleModule_socle` does not apply
(`soc(_R R_72)` is `4`-dimensional, `≅ S₁ ⊕ S₂ ⊕ S₂`), and the dimension shortcut for `P_91` is
genuinely false here (`L = soc(Re₁)` has `dim L = 1`, `dim r(L) = 7`, `1 + 7 ≠ 9`) — as it must be
for a QF ring that is not Frobenius. -/

/-- The basic algebra `Λ = f R_72 f`. -/
abbrev Λ72 : Type := f72_idem.Corner

/-- The element of `Λ` with coordinates `(a, p, r, s)`. -/
def l72 (a p r s : ZMod 2) : Λ72 :=
  ⟨e72 a 0 0 0 p 0 r s 0, mem_corner_f72.mpr ⟨a, p, r, s, rfl⟩⟩

theorem l72_val (a p r s : ZMod 2) :
    (l72 a p r s).val = e72 a 0 0 0 p 0 r s 0 := rfl

theorem l72_surjective (x : Λ72) : ∃ a p r s, x = l72 a p r s := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨a, p, r, s, rfl⟩ := mem_corner_f72.mp hy
  exact ⟨a, p, r, s, rfl⟩

theorem l72_mul (a p r s a' p' r' s' : ZMod 2) :
    l72 a p r s * l72 a' p' r' s' = l72 (a * a') (a * p' + p * r') (r * r') (r * s' + s * a') := by
  refine Subtype.ext ?_
  change e72 a 0 0 0 p 0 r s 0 * e72 a' 0 0 0 p' 0 r' s' 0 = _
  rw [e72_mul_e72, l72_val]
  simp

theorem l72_add (a p r s a' p' r' s' : ZMod 2) :
    l72 a p r s + l72 a' p' r' s' = l72 (a + a') (p + p') (r + r') (s + s') := by
  refine Subtype.ext ?_
  change e72 a 0 0 0 p 0 r s 0 + e72 a' 0 0 0 p' 0 r' s' 0 = _
  rw [e72_add, l72_val]
  simp

theorem l72_one : (1 : Λ72) = l72 1 0 1 0 := rfl

theorem l72_zero : (0 : Λ72) = l72 0 0 0 0 := Subtype.ext e72_zero

theorem l72_eq_zero_iff {a p r s : ZMod 2} :
    l72 a p r s = 0 ↔ a = 0 ∧ p = 0 ∧ r = 0 ∧ s = 0 := by
  rw [l72_zero]
  constructor
  · intro h
    obtain ⟨ha, -, -, -, hp, -, hr, hs, -⟩ := e72_inj (congrArg Subtype.val h)
    exact ⟨ha, hp, hr, hs⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-! ### The `ZMod 2`-algebra structure on `Λ` -/

theorem l72_natCast (n : ℕ) : (n : Λ72) = l72 (n : ZMod 2) 0 (n : ZMod 2) 0 := by
  induction n with
  | zero => simpa using l72_zero
  | succ k ih =>
      rw [Nat.cast_succ, ih, l72_one, l72_add]
      push_cast
      norm_num

instance : CharP Λ72 2 where
  cast_eq_zero_iff n := by
    rw [l72_natCast, l72_eq_zero_iff]
    simp [ZMod.natCast_eq_zero_iff]

noncomputable instance : Algebra (ZMod 2) Λ72 := ZMod.algebra' Λ72 2 (dvd_refl 2)

instance : Finite Λ72 := inferInstanceAs (Finite {x : ↥S_72 // x ∈ Subsemigroup.corner f72})

instance : Module.Finite (ZMod 2) Λ72 := Module.Finite.of_finite

/-! ### The Frobenius form -/

/-- The Frobenius form `λ (a, p, r, s) = p + s` of the basic algebra, as an additive map. -/
def lamHom72 : Λ72 →+ ZMod 2 where
  toFun x := x.val.val 0 2 + x.val.val 3 4
  map_zero' := by
    change (0 : Λ72).val.val 0 2 + (0 : Λ72).val.val 3 4 = 0
    rw [show (0 : Λ72) = l72 0 0 0 0 from l72_zero]
    simp [l72_val]
  map_add' x y := by
    obtain ⟨a, p, r, s, rfl⟩ := l72_surjective x
    obtain ⟨a', p', r', s', rfl⟩ := l72_surjective y
    change (l72 a p r s + l72 a' p' r' s').val.val 0 2 + (l72 a p r s + l72 a' p' r' s').val.val 3 4
        = (l72 a p r s).val.val 0 2 + (l72 a p r s).val.val 3 4
          + ((l72 a' p' r' s').val.val 0 2 + (l72 a' p' r' s').val.val 3 4)
    rw [l72_add]
    simp only [l72_val, e72_coord_p, e72_coord_s]
    ring

/-- The Frobenius form as a `ZMod 2`-linear map. -/
noncomputable def lam72 : Λ72 →ₗ[ZMod 2] ZMod 2 := lamHom72.toZModLinearMap 2

theorem lam72_l72 (a p r s : ZMod 2) : lam72 (l72 a p r s) = p + s := by
  change (l72 a p r s).val.val 0 2 + (l72 a p r s).val.val 3 4 = _
  simp [l72_val]

theorem lam72_nondegenerate (c : Λ72) (h : ∀ b : Λ72, lam72 (b * c) = 0) : c = 0 := by
  obtain ⟨a, p, r, s, rfl⟩ := l72_surjective c
  have hp := h (l72 1 0 0 0)
  have hr := h (l72 0 1 0 0)
  have hs := h (l72 0 0 1 0)
  have ha := h (l72 0 0 0 1)
  rw [l72_mul, lam72_l72] at hp hr hs ha
  rw [l72_eq_zero_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using ha
  · simpa using hp
  · simpa using hr
  · simpa using hs

/-- **The basic algebra of `RING_000072` is a Frobenius algebra**, hence quasi-Frobenius. -/
theorem P_19_Λ72 : P_19 Λ72 :=
  FrobeniusAlgebra.P_19_of_form (k := ZMod 2) lam72 lam72_nondegenerate

/-! ### Fullness of `f` and the Morita transport -/

theorem f72_full : TwoSidedIdeal.span ({f72} : Set ↥S_72) = ⊤ := by
  set I := TwoSidedIdeal.span ({f72} : Set ↥S_72) with hI
  have hf : f72 ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton _)
  have he1 : e72 1 0 0 0 0 0 0 0 0 ∈ I := by
    have := TwoSidedIdeal.mul_mem_right I _ (e72 1 0 0 0 0 0 0 0 0) hf
    rwa [show f72 * e72 1 0 0 0 0 0 0 0 0 = e72 1 0 0 0 0 0 0 0 0 from f72_mul ..] at this
  have hg : e72 0 0 0 0 0 0 1 0 0 ∈ I := by
    have := TwoSidedIdeal.mul_mem_right I _ (e72 0 0 0 0 0 0 1 0 0) hf
    rwa [show f72 * e72 0 0 0 0 0 0 1 0 0 = e72 0 0 0 0 0 0 1 0 0 from f72_mul ..] at this
  have he2 : e72 0 0 0 1 0 0 0 0 0 ∈ I := by
    have h1 := TwoSidedIdeal.mul_mem_left I (e72 0 0 1 0 0 0 0 0 0) _ he1
    have h2 := TwoSidedIdeal.mul_mem_right I _ (e72 0 1 0 0 0 0 0 0 0) h1
    rw [e72_mul_e72, e72_mul_e72] at h2
    simpa using h2
  have hone : (1 : ↥S_72) ∈ I := by
    have := TwoSidedIdeal.add_mem I (TwoSidedIdeal.add_mem I he1 he2) hg
    rw [e72_add, e72_add] at this
    rw [e72_one]
    simpa using this
  refine eq_top_iff.mpr fun x _ => ?_
  simpa using TwoSidedIdeal.mul_mem_left I x _ hone

end R_72

attribute [-instance] IsIdempotentElem.Corner.instAlgebra in
/-- **`PROP_000019` (quasi-Frobenius) holds for `RING_000072`** — Nakayama's `9`-dimensional
`𝔽₂`-algebra that is QF but not Frobenius (Lam, *Lectures on Modules and Rings*, p. 429).  See
`DartLean.R72QF` for the proof. -/
@[dart_ring_property]
theorem P_19_R_72 : P_19 R_72 :=
  MP_1_P_19 (Corner.corner_isMoritaEquivalent R_72.f72_idem R_72.f72_full).symm R_72.P_19_Λ72

end DartLean
