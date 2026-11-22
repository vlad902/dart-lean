module

public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.RingProperties.P_38.Def
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Framework.ZMod
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

/-! # A connected algebra with a disconnected corner: the path algebra of `1 → 2 ← 3`

`A := 𝔽₂Q` for the quiver `Q = 1 → 2 ← 3`, realized as the matrix pattern ring

`[[a, 0, 0], [x, b, y], [0, 0, c]]`,   `a b c x y : 𝔽₂`,

so `(a, b, c, x, y) · (a', b', c', x', y') = (aa', bb', cc', x a' + b x', b y' + y c')`.

* `A` is directly irreducible (`P_38_A`): a central element commutes with `e₁`, `e₃`, `α`, `β`,
  hence is a scalar.
* For the (non-full) idempotent `e = e₁ + e₃`, the corner `eAe = 𝔽₂ e₁ ⊕ 𝔽₂ e₃ ≅ 𝔽₂ × 𝔽₂` has the
  central idempotent `e₁ ∉ {0, e}` (`not_P_38_corner`).

This refutes `MP_7 P_38`; see `not_MP_7_P_38`
(`DartLean/Slop/RingProperties/P_38/MetaRefutations.lean`). -/

namespace DartLean

namespace PathAlgebraA3Witness

/-- `[[a, 0, 0], [x, b, y], [0, 0, c]]` over `𝔽₂`. -/
@[ext]
structure A where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  x : ZMod 2
  y : ZMod 2

namespace A

instance : Zero A := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One A := ⟨⟨1, 1, 1, 0, 0⟩⟩
instance : Add A := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.x + q.x, p.y + q.y⟩⟩
instance : Neg A := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.x, -p.y⟩⟩
instance : Sub A := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.x - q.x, p.y - q.y⟩⟩
instance : Mul A :=
  ⟨fun p q => ⟨p.a * q.a, p.b * q.b, p.c * q.c, p.x * q.a + p.b * q.x, p.b * q.y + p.y * q.c⟩⟩

@[simp] theorem zero_a : (0 : A).a = 0 := rfl
@[simp] theorem zero_b : (0 : A).b = 0 := rfl
@[simp] theorem zero_c : (0 : A).c = 0 := rfl
@[simp] theorem zero_x : (0 : A).x = 0 := rfl
@[simp] theorem zero_y : (0 : A).y = 0 := rfl
@[simp] theorem one_a : (1 : A).a = 1 := rfl
@[simp] theorem one_b : (1 : A).b = 1 := rfl
@[simp] theorem one_c : (1 : A).c = 1 := rfl
@[simp] theorem one_x : (1 : A).x = 0 := rfl
@[simp] theorem one_y : (1 : A).y = 0 := rfl
@[simp] theorem add_a (p q : A) : (p + q).a = p.a + q.a := rfl
@[simp] theorem add_b (p q : A) : (p + q).b = p.b + q.b := rfl
@[simp] theorem add_c (p q : A) : (p + q).c = p.c + q.c := rfl
@[simp] theorem add_x (p q : A) : (p + q).x = p.x + q.x := rfl
@[simp] theorem add_y (p q : A) : (p + q).y = p.y + q.y := rfl
@[simp] theorem neg_a (p : A) : (-p).a = -p.a := rfl
@[simp] theorem neg_b (p : A) : (-p).b = -p.b := rfl
@[simp] theorem neg_c (p : A) : (-p).c = -p.c := rfl
@[simp] theorem neg_x (p : A) : (-p).x = -p.x := rfl
@[simp] theorem neg_y (p : A) : (-p).y = -p.y := rfl
@[simp] theorem sub_a (p q : A) : (p - q).a = p.a - q.a := rfl
@[simp] theorem sub_b (p q : A) : (p - q).b = p.b - q.b := rfl
@[simp] theorem sub_c (p q : A) : (p - q).c = p.c - q.c := rfl
@[simp] theorem sub_x (p q : A) : (p - q).x = p.x - q.x := rfl
@[simp] theorem sub_y (p q : A) : (p - q).y = p.y - q.y := rfl
@[simp] theorem mul_a (p q : A) : (p * q).a = p.a * q.a := rfl
@[simp] theorem mul_b (p q : A) : (p * q).b = p.b * q.b := rfl
@[simp] theorem mul_c (p q : A) : (p * q).c = p.c * q.c := rfl
@[simp] theorem mul_x (p q : A) : (p * q).x = p.x * q.a + p.b * q.x := rfl
@[simp] theorem mul_y (p q : A) : (p * q).y = p.b * q.y + p.y * q.c := rfl

instance : Ring A where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

end A

open A

/-- **`𝔽₂Q` is directly irreducible** (the quiver `1 → 2 ← 3` is connected). -/
theorem P_38_A : P_38.left A := by
  intro e he hc
  have hx : e.x = 0 := by simpa using congrArg A.x (hc ⟨1, 0, 0, 0, 0⟩)
  have hy : e.y = 0 := by simpa using congrArg A.y (hc ⟨0, 0, 1, 0, 0⟩)
  have hab : e.b = e.a := by simpa using congrArg A.x (hc ⟨0, 0, 0, 1, 0⟩)
  have hbc : e.b = e.c := by simpa using congrArg A.y (hc ⟨0, 0, 0, 0, 1⟩)
  rcases DartLean.SemiArtinianCompletion.zmod2_cases e.a with h | h
  · left; ext <;> simp [hx, hy, h, hab, ← hbc]
  · right; ext <;> simp [hx, hy, h, hab, ← hbc]

/-- `e = e₁ + e₃`. -/
def e : A := ⟨1, 0, 1, 0, 0⟩

theorem he : IsIdempotentElem e := by ext <;> simp [e]

theorem corner_mul_val (p q : he.Corner) : (p * q).val = p.val * q.val := rfl

/-- `e₁`, as an element of the corner `eAe`. -/
def f : he.Corner := ⟨⟨1, 0, 0, 0, 0⟩, ⟨⟨1, 0, 0, 0, 0⟩, by ext <;> simp [e]⟩⟩

/-- **The corner `eAe ≅ 𝔽₂ × 𝔽₂` is not directly irreducible.** -/
theorem not_P_38_corner : ¬ P_38.left he.Corner := fun h => by
  have hf : IsIdempotentElem f := Subtype.ext (by rw [corner_mul_val]; ext <;> simp [f])
  have hc : ∀ r : he.Corner, f * r = r * f := by
    intro r
    obtain ⟨s, hs⟩ := r.property
    change e * s * e = r.val at hs
    apply Subtype.ext
    rw [corner_mul_val, corner_mul_val, ← hs]
    ext <;> simp [f, e]
  rcases h f hf hc with h0 | h1
  · have := congrArg (fun r : he.Corner => (r.val : A).a) h0
    simp [f] at this
  · have := congrArg (fun r : he.Corner => (r.val : A).c) h1
    change (0 : ZMod 2) = 1 at this
    exact absurd this (by decide)

theorem cornerOf : CornerOf he.Corner A := ⟨e, he, ⟨RingEquiv.refl _⟩⟩

end PathAlgebraA3Witness

end DartLean
