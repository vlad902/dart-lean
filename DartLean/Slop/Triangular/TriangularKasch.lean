module

public import DartLean.Slop.Triangular.TriangularSocle
public import DartLean.Slop.RingProperties.P_81.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Triangular rings are never Kasch

`RING_000019 = [[ℤ, ℚ], [0, ℚ]]` and `RING_000020 = [[ℚ, k], [0, k]]` both carry DART's
`PROP_000081` (Kasch) as `has_on_left = has_on_right = false`, with the same reason on all four
cells: a maximal one-sided ideal with zero annihilator on the other side.  That reason is the
annihilator criterion `P81.forall_isMaximal_ann_of_p81` (Nicholson–Yousif, *Quasi-Frobenius
Rings*, Prop. 1.44), and the ideals in question are always pullbacks of maximal ideals of the two
corners, so both cells are proved here once and for all.

* `Triangular.not_P_81_left_of_isMaximal` — for any maximal ideal `m` of `B`, the left ideal
  `{x | x₂₂ ∈ m}` (DART's *"matrices with zero bottom row"* when `m = ⊥`) has zero right
  annihilator, provided the right `B`-action on `N` is faithful.
* `Triangular.not_P_81_right_of_isMaximal` — the mirror statement, for a maximal ideal of `A` and
  a faithful left `A`-action.  (For `RING_000019` the relevant `m` is `(2) ⊆ ℤ` — `ℤ` is not a
  division ring, so `⊥` is not available there; that is exactly DART's
  *"`[[(2), ℚ], [0, ℚ]]`"*.)
-/

namespace Triangular

variable {A B N : Type u} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- The `(2,2)`-entry of a triangular ring, as a ring homomorphism. -/
def sndRingHom : Triangular A B N →+* B where
  toFun x := x.fst.2
  map_one' := rfl
  map_mul' x y := by rw [TrivSqZeroExt.fst_mul]; rfl
  map_zero' := rfl
  map_add' x y := by rw [TrivSqZeroExt.fst_add]; rfl

theorem sndRingHom_surjective : Function.Surjective (sndRingHom (A := A) (B := B) (N := N)) :=
  fun b => ⟨mk 0 b 0, by rw [sndRingHom]; exact congrArg Prod.snd (fst_mk 0 b 0)⟩

/-- The `(1,1)`-entry of a triangular ring, read on the *opposite* ring, as a ring homomorphism to
`A` itself.  This needs `A` commutative — which is the only case DART's rings use. -/
def fstOpRingHom (hA : ∀ a a' : A, a * a' = a' * a) :
    (Triangular A B N)ᵐᵒᵖ →+* A where
  toFun X := X.unop.fst.1
  map_one' := rfl
  map_mul' X Y := by
    change (Y.unop * X.unop).fst.1 = _
    rw [TrivSqZeroExt.fst_mul]
    exact hA _ _
  map_zero' := rfl
  map_add' X Y := by
    change (X.unop + Y.unop).fst.1 = _
    rw [TrivSqZeroExt.fst_add]
    rfl

theorem fstOpRingHom_surjective (hA : ∀ a a' : A, a * a' = a' * a) :
    Function.Surjective (fstOpRingHom (B := B) (N := N) hA) :=
  fun a => ⟨MulOpposite.op (mk a 0 0), congrArg Prod.fst (fst_mk a (0 : B) (0 : N))⟩

/-- `[[1, 0], [0, 0]] * [[a, n], [0, b]] = [[a, n], [0, 0]]`. -/
theorem e_mul (p : Triangular A B N) : e * p = mk p.fst.1 0 p.snd.val := by
  conv_lhs => rw [← mk_fst_snd p]
  rw [e, mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨one_mul _, zero_mul _, by simp⟩

/-- `[[a, n], [0, b]] * [[0, 1], [0, 1]]`-style computation: right multiplication by the
complementary idempotent `[[0, 0], [0, 1]]`. -/
theorem mul_f (p : Triangular A B N) : p * mk 0 1 0 = mk 0 p.fst.2 p.snd.val := by
  conv_lhs => rw [← mk_fst_snd p]
  rw [mk_mul_mk]
  exact mk_eq_mk_iff.mpr ⟨mul_zero _, mul_one _, by simp⟩

/-- **A triangular ring is never left Kasch** (given a maximal ideal of the lower corner and a
faithful right action on the off-diagonal bimodule): the left ideal `{x | x₂₂ ∈ m}` has zero
right annihilator. -/
theorem not_P_81_left_of_isMaximal {m : Ideal B} (hm : m.IsMaximal)
    (hfaith : ∀ b : B, (∀ n : N, (MulOpposite.op b : Bᵐᵒᵖ) • n = 0) → b = 0) :
    ¬ P_81.left (Triangular A B N) := by
  intro h
  have hmax : (m.comap (sndRingHom (A := A) (B := B) (N := N))).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ sndRingHom_surjective
  obtain ⟨s, hs0, hann⟩ := P81.forall_isMaximal_ann_of_p81 h _ hmax
  refine hs0 ?_
  -- The idempotent `[[1,0],[0,0]]` is in the ideal, and kills the `(1,1)` and `(1,2)` entries.
  have he : (e : Triangular A B N) ∈ m.comap (sndRingHom (A := A) (B := B) (N := N)) := by
    change (e : Triangular A B N).fst.2 ∈ m
    rw [e, fst_mk]
    exact m.zero_mem
  have h1 : mk s.fst.1 (0 : B) s.snd.val = mk (0 : A) (0 : B) (0 : N) := by
    rw [← e_mul s, mk_zero_zero_zero]
    exact hann _ he
  obtain ⟨ha, -, hn⟩ := mk_eq_mk_iff.mp h1
  -- Every off-diagonal matrix is in the ideal, and kills the `(2,2)` entry.
  have hb : s.fst.2 = 0 := by
    refine hfaith _ fun n => ?_
    have hoff : (off n : Triangular A B N) ∈ m.comap (sndRingHom (A := A) (B := B) (N := N)) := by
      change (off n : Triangular A B N).fst.2 ∈ m
      rw [off, fst_mk]
      exact m.zero_mem
    have h2 := hann _ hoff
    rw [off_mul] at h2
    exact off_eq_zero_iff.mp h2
  conv_lhs => rw [← mk_fst_snd s]
  rw [ha, hb, hn]
  exact mk_zero_zero_zero

/-- **A triangular ring is never right Kasch** (given a maximal ideal of the upper corner and a
faithful left action on the off-diagonal bimodule). -/
theorem not_P_81_right_of_isMaximal (hA : ∀ a a' : A, a * a' = a' * a) {m : Ideal A}
    (hm : m.IsMaximal) (hfaith : ∀ a : A, (∀ n : N, a • n = 0) → a = 0) :
    ¬ P_81.right (Triangular A B N) := by
  intro h
  have hmax : (m.comap (fstOpRingHom (B := B) (N := N) hA)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ (fstOpRingHom_surjective hA)
  obtain ⟨S, hS0, hann⟩ := P81.forall_isMaximal_ann_of_p81 h _ hmax
  refine hS0 ?_
  set s : Triangular A B N := S.unop with hs
  have hann' : ∀ x : Triangular A B N, x.fst.1 ∈ m → s * x = 0 := by
    intro x hx
    have hmem : (MulOpposite.op x : (Triangular A B N)ᵐᵒᵖ)
        ∈ m.comap (fstOpRingHom (B := B) (N := N) hA) := hx
    have := hann _ hmem
    exact MulOpposite.op_injective (by rw [MulOpposite.op_zero, ← this]; rfl)
  have hf : mk (0 : A) s.fst.2 s.snd.val = mk (0 : A) (0 : B) (0 : N) := by
    rw [← mul_f s, mk_zero_zero_zero]
    exact hann' _ (by rw [fst_mk]; exact m.zero_mem)
  obtain ⟨-, hb, hn⟩ := mk_eq_mk_iff.mp hf
  have ha : s.fst.1 = 0 := by
    refine hfaith _ fun n => ?_
    have h2 := hann' (off n) (by rw [off, fst_mk]; exact m.zero_mem)
    rw [mul_off] at h2
    exact off_eq_zero_iff.mp h2
  refine MulOpposite.unop_injective ?_
  change s = 0
  conv_lhs => rw [← mk_fst_snd s]
  rw [ha, hb, hn]
  exact mk_zero_zero_zero

end Triangular

end DartLean
