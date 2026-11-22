module

public import DartLean.Slop.Rings.R_72.Def
public import Mathlib.RingTheory.Idempotents

@[expose] public section

namespace DartLean

namespace R_72

/-- `f = e₁ + g`, the sum of the `(1,1)` matrix unit of the `M₂(𝔽₂)` block and the idempotent of
the scalar block.  It is a **full** idempotent, and `f R_72 f` is the basic algebra of
`RING_000072`. -/
def f72 : ↥S_72 := e72 1 0 0 0 0 0 1 0 0

/-- `f · x` kills the second matrix column and the `q` slot. -/
theorem f72_mul (a b c d p q r s t : ZMod 2) :
    f72 * e72 a b c d p q r s t = e72 a b 0 0 p 0 r s t := by
  change e72 1 0 0 0 0 0 1 0 0 * _ = _
  rw [e72_mul_e72]
  simp

/-- `x · f` kills the second matrix row and the `t` slot. -/
theorem mul_f72 (a b c d p q r s t : ZMod 2) :
    e72 a b c d p q r s t * f72 = e72 a 0 c 0 p q r s 0 := by
  change _ * e72 1 0 0 0 0 0 1 0 0 = _
  rw [e72_mul_e72]
  simp

theorem f72_idem : IsIdempotentElem f72 := f72_mul 1 0 0 0 0 0 1 0 0

/-! ### Reading off the nine coordinates -/

@[simp] theorem e72_coord_a (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 0 0 = a := by simp [e72, m72]
@[simp] theorem e72_coord_b (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 0 1 = b := by simp [e72, m72]
@[simp] theorem e72_coord_c (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 1 0 = c := by simp [e72, m72]
@[simp] theorem e72_coord_d (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 1 1 = d := by simp [e72, m72]
@[simp] theorem e72_coord_p (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 0 2 = p := by simp [e72, m72]
@[simp] theorem e72_coord_q (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 1 2 = q := by simp [e72, m72]
@[simp] theorem e72_coord_r (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 2 2 = r := by simp [e72, m72]
@[simp] theorem e72_coord_s (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 3 4 = s := by simp [e72, m72]
@[simp] theorem e72_coord_t (a b c d p q r s t : ZMod 2) :
    (e72 a b c d p q r s t).val 3 5 = t := by simp [e72, m72]

/-- The nine parameters are determined by the element. -/
theorem e72_inj {a b c d p q r s t a' b' c' d' p' q' r' s' t' : ZMod 2}
    (h : e72 a b c d p q r s t = e72 a' b' c' d' p' q' r' s' t') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t' :=
  ⟨by simpa using congrArg (fun z : ↥S_72 => z.val 0 0) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 0 1) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 1 0) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 1 1) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 0 2) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 1 2) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 2 2) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 3 4) h,
   by simpa using congrArg (fun z : ↥S_72 => z.val 3 5) h⟩

/-! ### The corner `f R f` -/

theorem mem_corner_f72 {x : ↥S_72} :
    x ∈ Subsemigroup.corner f72 ↔ ∃ a p r s : ZMod 2, x = e72 a 0 0 0 p 0 r s 0 := by
  rw [Subsemigroup.mem_corner_iff f72_idem]
  obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
  constructor
  · rintro ⟨h1, h2⟩
    rw [f72_mul] at h1
    rw [mul_f72] at h2
    obtain ⟨-, -, hc, hd, -, hq, -, -, -⟩ := e72_inj h1
    obtain ⟨-, hb, -, -, -, -, -, -, ht⟩ := e72_inj h2
    exact ⟨a, p, r, s, by rw [← hb, ← hc, ← hd, ← hq, ← ht]⟩
  · rintro ⟨a', p', r', s', h⟩
    obtain ⟨-, hb, hc, hd, -, hq, -, -, ht⟩ := e72_inj h
    subst hb; subst hc; subst hd; subst hq; subst ht
    exact ⟨f72_mul .., mul_f72 ..⟩

end R_72

end DartLean
