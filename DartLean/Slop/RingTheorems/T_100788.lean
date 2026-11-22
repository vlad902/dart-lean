module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.RingProperties.P_73.Def

@[expose] public section

/-! # `T_100788` — left duo ∧ left nonsingular ⟹ reduced

**Source.**  R. Mohammadi, A. Moussavi, M. Zahiri, *Some abelian McCoy rings*, J. Korean Math.
Soc. 60 (2023) 1233–1254, Proposition 2.33: right π-duo right nonsingular rings are reduced.  A
right duo ring is right π-duo (Definition 2.25 with `k = 1`), so the mirror of this row is a
special case.

**Proof.**  Let `a² = 0`; we show `l(a)` is an essential left ideal, so `a = 0` by left
nonsingularity.  Let `K` be a nonzero left ideal and `0 ≠ x ∈ K`.  If `x a = 0` then
`x ∈ K ∩ l(a)`.  Otherwise `x a ∈ K` because `K` is two-sided (left duo), and `(x a) a = 0`, so
`0 ≠ x a ∈ K ∩ l(a)`.

The sides must match: `duo (R) ∧ nonsingular (L) ⟹ reduced` is false (DaRT's ring table), and
so is `quasi-duo (L) ∧ nonsingular (L) ⟹ reduced`.  The converse fails (reduced rings need not
be duo).
-/

universe u

namespace DartLean

namespace DuoNonsingular

variable {R : Type u} [Ring R]

/-- **Left duo + left nonsingular ⟹ reduced.** -/
theorem isReduced_of_duo (h84 : ∀ I : Ideal R, I.IsTwoSided) (h73 : IsLeftNonsingular R) :
    IsReduced R := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => h73 a fun K hK => ?_
  rw [pow_two] at ha
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  rw [Submodule.ne_bot_iff]
  by_cases hxa : x * a = 0
  · exact ⟨x, Submodule.mem_inf.2 ⟨mem_leftAnnihilator_singleton.2 hxa, hxK⟩, hx0⟩
  · have := h84 K
    exact ⟨x * a, Submodule.mem_inf.2 ⟨mem_leftAnnihilator_singleton.2
      (by rw [mul_assoc, ha, mul_zero]), Ideal.mul_mem_right a K hxK⟩, hxa⟩

end DuoNonsingular

variable {R : Type u} [Ring R]

/-- **T_100788** (matching `T_100788/LOG.yaml`, side codes `2:84 ∧ 2:73 ⟹ 0:10`):
*left duo ∧ left nonsingular ⟹ reduced.* -/
@[dart_ring_theorem]
theorem T_100788 : P_84.left R ∧ P_73.left R → P_10 R := fun ⟨h84, h73⟩ =>
  DuoNonsingular.isReduced_of_duo h84 h73

/-- **T_100788, mirror** (`3:84 ∧ 3:73 ⟹ 0:10`): *right duo ∧ right nonsingular ⟹ reduced*
(Mohammadi–Moussavi–Zahiri 2023, Proposition 2.33, specialised to right duo rings). -/
theorem T_100788_right : P_84.right R ∧ P_73.right R → P_10 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_10).2 (T_100788 (R := Rᵐᵒᵖ) h)

end DartLean
