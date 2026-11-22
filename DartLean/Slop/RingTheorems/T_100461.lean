module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules

@[expose] public section

universe u

namespace DartLean

open MulOpposite

/-! # `T_100461` — a semiprime ring has equal left and right socles

**Citation** (`T_100461/CITE.yaml`): T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM 131 (DaRT `PUB_000002`), **Lemma (11.9), p. 174** (in a semiprime ring, `R a` minimal left ⟹
`a R` minimal right) and the remark on **p. 175**: *"[the left and right socles] may be different
ideals.  But for semiprime rings `R`, they are equal in view of (11.9)."*

**Statement vs entry:** as proposed; one equation covers both rows. Semiprimeness cannot be dropped: for
upper triangular `n × n` matrices over a field (`n ≥ 2`) the left socle is the first row and the
right socle the last column (T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Example (7.14b)).
Compare `T_100037` (commutative ⟹ equal socles): neither rule subsumes the other, since a
commutative ring need not be semiprime and a semiprime ring need not be commutative.

**Side convention.**  `Ring.socle R` is the left socle `soc(_R R)`; the right socle is
`Ring.socle Rᵐᵒᵖ`, a subset of `Rᵐᵒᵖ`, so a recorded value `s : Set R` appears there as `op '' s`
(as in `T_100037_socle`). -/

variable {R : Type u} [Ring R]

/-- In a semiprime ring the right socle is the image of the left socle under `op`. -/
theorem coe_socle_op_eq_of_semiprime (h : P_11 R) :
    (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = op '' (Ring.socle R : Set R) := by
  ext z
  rw [Set.mem_image]
  exact ⟨fun hz => ⟨unop z, SimpleInjectiveRules.mem_socle_of_op_mem h hz, rfl⟩,
    fun ⟨x, hx, hxz⟩ => hxz ▸ SimpleInjectiveRules.op_mem_socle_op h hx⟩

/-- **T_100461**: in a semiprime ring the right socle, seen in `R`, is the left socle. -/
@[dart_ring_theorem]
theorem T_100461 : P_11 R → op ⁻¹' (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.socle R :=
  fun h => by rw [coe_socle_op_eq_of_semiprime h, Set.preimage_image_eq _ op_injective]

end DartLean
