module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_48.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100191` — a semiprimitive `I_0` ring is nonsingular on both sides

**Citation** (`T_100191/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Remark 15.5(2), p. 134.

**Strengthening.**  The proof shows more: in every `I_0` ring the left singular ideal lies in the
Jacobson radical (`singular_le_jacobson_of_P_48`), with no semiprimitivity assumption.  The
DaRT row (`J = 0` and `I_0` ⟹ nonsingular on both sides) is the case `J = 0`.

Proof: if `l(x)` is essential and `x ∉ J`, then `R x ⊄ J`, so `R x` contains a nonzero
idempotent `e`.  The singular ideal is closed under left multiplication, so `l(e)` is essential;
but `l(e) ∩ R e = 0` (`r e · e = r e`), and `R e ≠ 0`. -/

variable {R : Type u} [Ring R]

/-- **In an `I_0` ring, `Z(_R R) ⊆ J(R)`.** -/
theorem singular_le_jacobson_of_P_48 (h48 : P_48 R) {x : R}
    (hx : IsEssential (leftAnnihilator {x})) : x ∈ Ring.jacobson R := by
  by_contra hxJ
  have hnle : ¬ Ideal.span ({x} : Set R) ≤ Ring.jacobson R := fun hle =>
    hxJ (hle (Ideal.subset_span rfl))
  obtain ⟨e, heI, he, hne⟩ := h48 _ hnle
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp heI
  have hess := isEssential_leftAnnihilator_mul hx r
  refine hess (Ideal.span {r * x}) (fun hc => hne ?_) ?_
  · have : r * x ∈ Ideal.span ({r * x} : Set R) := Ideal.subset_span rfl
    rwa [hc, Ideal.mem_bot] at this
  · refine eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ => ?_
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy2
    have hy1' : s * (r * x) * (r * x) = 0 := mem_leftAnnihilator_singleton.mp hy1
    rw [Ideal.mem_bot, ← he.eq, ← mul_assoc]
    exact hy1'

/-- Left-handed core: semiprimitive + `I_0` ⟹ left nonsingular. -/
theorem P_73_left_of_P_6_of_P_48 (h6 : P_6 R) (h48 : P_48 R) : P_73.left R := by
  intro x hx
  have := singular_le_jacobson_of_P_48 h48 hx
  change Ring.jacobson R = ⊥ at h6
  rwa [h6, Ideal.mem_bot] at this

/-- **T_100191** (DaRT side codes `0 ∧ 0 ⟹ 1`): *semiprimitive ∧ `I_0` ⟹ nonsingular on both
sides*. -/
@[dart_ring_theorem]
theorem T_100191 : P_6 R ∧ P_48 R → P_73.left R ∧ P_73.right R := by
  rintro ⟨h6, h48⟩
  exact ⟨P_73_left_of_P_6_of_P_48 h6 h48,
    P_73_left_of_P_6_of_P_48 (P_6.symmetric h6) (P_48.symmetric h48)⟩

end DartLean
