module

public import DartLean.RingProperties.P_35.Def
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100761` — reversible ∧ ACC on left annihilators ⟹ ACC on right annihilators

**Proof.**  In a reversible ring (`P_35`: `a b = 0 ⟹ b a = 0`) the conditions `a x = 0` and
`x a = 0` coincide, so for every subset `X` the left annihilator `l(X)` and the right annihilator
`r(X)` are the *same* subset of `R`.  The family of left annihilators and the family of right
annihilators are therefore literally equal, and any chain condition on one is the same chain
condition on the other.  Elementary; a search of DaRT's publications found no source stating it.

**Strengthening.**  The proof gives the equivalences `P_89.left R ↔ P_89.right R`
(`T_100761_iff`) and `P_90.left R ↔ P_90.right R` (`T_100761_iff_P_90`, DCC on annihilators) for
every reversible ring; no `Nontrivial` hypothesis is used.  The DCC version is not a separate
DaRT row: DaRT's base already identifies `89 (L)` with `90 (R)` and `89 (R)` with `90 (L)`.
-/

namespace ReversibleAnnihilator

variable {R : Type u} [Ring R]

/-- In a reversible ring, the `MulOpposite.op`-preimage of a left annihilator of `Rᵐᵒᵖ` is a left
annihilator of `R`. -/
theorem preimage_op_annihilator (hrev : ∀ a b : R, a * b = 0 → b * a = 0) (X : Set Rᵐᵒᵖ) :
    MulOpposite.op ⁻¹' {a : Rᵐᵒᵖ | ∀ x ∈ X, a * x = 0} =
      {b : R | ∀ y ∈ MulOpposite.op ⁻¹' X, b * y = 0} := by
  ext b
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · intro h y hy
    have := h _ hy
    rw [← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff] at this
    exact hrev _ _ this
  · intro h x hx
    have := hrev _ _ (h x.unop (by simpa using hx))
    rw [← MulOpposite.unop_injective.eq_iff, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_zero]
    exact this

/-- **Core of T_100761 (ACC).**  In a reversible ring, ACC on left annihilators gives ACC on the left
annihilators of `Rᵐᵒᵖ`, i.e. on the right annihilators of `R`. -/
theorem P_89_op (hrev : ∀ a b : R, a * b = 0 → b * a = 0) (h : P_89.toPred R) :
    P_89.toPred Rᵐᵒᵖ := by
  intro f hann hmono
  obtain ⟨n, hn⟩ := h (fun n ↦ MulOpposite.op ⁻¹' f n)
    (fun n ↦ by
      obtain ⟨X, hX⟩ := hann n
      exact ⟨_, by rw [hX]; exact preimage_op_annihilator hrev X⟩)
    (fun n ↦ Set.preimage_mono (hmono n))
  refine ⟨n, fun a ha ↦ ?_⟩
  have : a.unop ∈ MulOpposite.op ⁻¹' f n := hn (by simpa using ha)
  simpa using this

/-- **Core of T_100761 (DCC).**  In a reversible ring, DCC on left annihilators gives DCC on right
annihilators. -/
theorem P_90_op (hrev : ∀ a b : R, a * b = 0 → b * a = 0) (h : P_90.toPred R) :
    P_90.toPred Rᵐᵒᵖ := by
  intro f hann hmono
  obtain ⟨n, hn⟩ := h (fun n ↦ MulOpposite.op ⁻¹' f n)
    (fun n ↦ by
      obtain ⟨X, hX⟩ := hann n
      exact ⟨_, by rw [hX]; exact preimage_op_annihilator hrev X⟩)
    (fun n ↦ Set.preimage_mono (hmono n))
  refine ⟨n, fun a ha ↦ ?_⟩
  have : a.unop ∈ MulOpposite.op ⁻¹' f (n + 1) := hn (by simpa using ha)
  simpa using this

theorem rev_op (hrev : P_35 R) : P_35 Rᵐᵒᵖ :=
  (SymmetricRingProperty.symmetric_iff' R P_35).mp hrev

end ReversibleAnnihilator

open ReversibleAnnihilator

variable {R : Type u} [Ring R]

/-- **T_100761, the equivalence**: in a reversible ring, ACC on left annihilators ⟺ ACC on right
annihilators. -/
theorem T_100761_iff (hrev : P_35 R) : P_89.left R ↔ P_89.right R := by
  refine ⟨fun h ↦ P_89_op hrev h, fun h ↦ ?_⟩
  exact P_89.well_defined (RingEquiv.opOp R).symm (P_89_op (rev_op hrev) h)

/-- **T_100761** (matching `T_100761/LOG.yaml`, side codes `0:35 ∧ 2:89 ⟹ 3:89`): *reversible ∧ ACC
annihilator on the left ⟹ ACC annihilator on the right.* -/
@[dart_ring_theorem]
theorem T_100761 : P_35 R ∧ P_89.left R → P_89.right R :=
  fun ⟨hrev, h⟩ ↦ (T_100761_iff hrev).mp h

/-- **T_100761, mirror** (side codes `0:35 ∧ 3:89 ⟹ 2:89`). -/
theorem T_100761_right : P_35 R ∧ P_89.right R → P_89.left R :=
  fun ⟨hrev, h⟩ ↦ (T_100761_iff hrev).mpr h

/-- **T_100761, DCC companion**: in a reversible ring, DCC on left annihilators ⟺ DCC on right
annihilators. -/
theorem T_100761_iff_P_90 (hrev : P_35 R) : P_90.left R ↔ P_90.right R := by
  refine ⟨fun h ↦ P_90_op hrev h, fun h ↦ ?_⟩
  exact P_90.well_defined (RingEquiv.opOp R).symm (P_90_op (rev_op hrev) h)

end DartLean
