module

public import DartLean.Slop.Socle.ReversibleSocleMirror
public import DartLean.RingProperties.P_36.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100914` — symmetric ∧ essential left socle ⟹ essential right socle

Together: a symmetric ring has essential left socle iff it has essential right socle.

**Citation.**  None: this project's own proof.

**Proof.**  Symmetric (`abc = 0 ⟹ acb = 0`) gives reversible (`a = 1`) and `abc = 0 ⟹ bac = 0`
(`a(bc) = 0 ⟹ bca = 0 ⟹ bac = 0`).  Let `x ≠ 0`.  The essential left socle gives `a` with `R(ax)`
a minimal left ideal.  By Lemma Rev (`RevSocle.isRMinElt_of_isMinElt`: in a reversible ring
`l(y) = r(y)` is two-sided and `R/l(y)` is a division ring) `(ax)R` is a minimal right ideal.
Now `xat = 0 ⟺ axt = 0`, so `xa ≠ 0`, and whenever `xat ≠ 0` there is `u` with `axtu = ax`,
i.e. `ax(tu - 1) = 0`, i.e. `xa(tu - 1) = 0`.  So `(xa)R ⊆ xR` is a minimal right ideal. -/

namespace RevSocle

open ContKasch

variable {R : Type u} [Ring R]

/-- In a symmetric ring, `abc = 0 ⟹ bac = 0`. -/
theorem swap_left (h36 : P_36 R) {a b c : R} (h : a * b * c = 0) : b * a * c = 0 := by
  have h35 : ∀ p q : R, p * q = 0 → q * p = 0 := fun p q hpq => by
    simpa using h36 1 p q (by simpa using hpq)
  have : b * c * a = 0 := h35 _ _ (by rw [← mul_assoc]; exact h)
  exact h36 _ _ _ this

/-- **T_100914 (elementwise)**: symmetric ∧ essential left socle ⟹ essential right socle. -/
theorem P_101_right_of_P_36 (h36 : P_36 R) (hL : P_101.left R) : P_101.right R := by
  have h35 : ∀ p q : R, p * q = 0 → q * p = 0 := fun p q hpq => by
    simpa using h36 1 p q (by simpa using hpq)
  rw [P_101_right_iff]
  intro x hx
  obtain ⟨a, ha⟩ := (P_101_left_iff.mp hL) x hx
  have hr := isRMinElt_of_isMinElt h35 ha
  refine ⟨a, fun h0 => ha.1 (h35 _ _ h0), fun t ht => ?_⟩
  obtain ⟨u, hu⟩ := hr.2 t (fun h => ht (swap_left h36 h))
  refine ⟨u, ?_⟩
  have h1 : a * x * (t * u - 1) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hu, sub_self]
  have h2 := swap_left h36 h1
  rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at h2
  exact h2

end RevSocle

variable {R : Type u} [Ring R]

/-- **T_100914** (`LOG.yaml`, DaRT side codes `0:36 ∧ 2:101 ⟹ 3:101`): *symmetric ∧ essential left
socle ⟹ essential right socle*. -/
@[dart_ring_theorem]
theorem T_100914 : P_36 R ∧ P_101.left R → P_101.right R := fun ⟨h36, hL⟩ =>
  RevSocle.P_101_right_of_P_36 h36 hL

/-- The mirror of `T_100914`: *symmetric ∧ essential right socle ⟹ essential left socle*
(`T_100914` for `Rᵐᵒᵖ`; `P_36` is left–right symmetric). -/
theorem T_100914_mirror : P_36 R ∧ P_101.right R → P_101.left R := fun ⟨h36, hR⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_100914 (R := Rᵐᵒᵖ) ⟨P_36.symmetric h36, hR⟩)

/-- `T_100914` and its mirror: in a symmetric ring the left socle is essential iff the right socle
is. -/
theorem T_100914_iff (h36 : P_36 R) : P_101.left R ↔ P_101.right R :=
  ⟨fun h => T_100914 ⟨h36, h⟩, fun h => T_100914_mirror ⟨h36, h⟩⟩

end DartLean
