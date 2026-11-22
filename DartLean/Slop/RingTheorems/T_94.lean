module

public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_82.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- Auxiliary: a length-`n` product of elements of a two-sided ideal `I` lies in `I ^ n`. -/
private theorem T_94.prod_mem_pow (I : Ideal R) [I.IsTwoSided] (f : ℕ → R)
    (hf : ∀ i, f i ∈ I) :
    ∀ n : ℕ, (List.ofFn (fun i : Fin n => f i)).prod ∈ I ^ n := by
  intro n
  induction n generalizing f with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [List.ofFn_succ]
    have h1 : I ^ (n + 1) = I * I ^ n := by
      rw [add_comm, Ideal.IsTwoSided.pow_add, Submodule.pow_one]
    rw [List.prod_cons, h1]
    exact Ideal.mul_mem_mul (hf 0) (ih (fun i => f (i + 1)) (fun i => hf _) )

/-- DART `LOG_000094`: semiprimary ⟹ perfect (on the left and right).

`P_20` is `IsSemiprimaryRing R`: `R ⧸ J(R)` is semisimple and `J(R)` is nilpotent. `P_82.left R` is
Bass's left-perfect: `R ⧸ J(R)` is artinian (semilocal) and `J(R)` is left T-nilpotent.

The semilocal half is `IsSemisimpleRing.isArtinianRing`. For T-nilpotence, if `J(R) ^ m = ⊥` then
*any* product of `m` elements of `J(R)` is already `0` (no descending-chain argument needed), since
a length-`m` product of elements of a two-sided ideal lies in its `m`-th power
(`T_94.prod_mem_pow`); take `n := m` so the `m + 1`-element product demanded by `P_97` lies in
`J(R) ^ (m + 1) = J(R) ^ m * J(R) = ⊥ * J(R) = ⊥`.

DART's conclusion is marked "left and right"
(`side = 1`); the right-handed version `P_82.right R = P_82.left Rᵐᵒᵖ` follows from this same
theorem instantiated at `Rᵐᵒᵖ`, using `P_20.symmetric` to move the hypothesis across. -/
@[dart_ring_theorem]
theorem T_94 : P_20 R → P_82.left R ∧ P_82.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_20, P_82]
  intro h
  have hss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := h.isSemisimpleRing
  refine ⟨inferInstance, ?_⟩
  obtain ⟨m, hm⟩ := h.isNilpotent
  rw [Submodule.zero_eq_bot] at hm
  refine fun f hf => ⟨m, ?_⟩
  have hmem := T_94.prod_mem_pow (Ring.jacobson R) f hf (m + 1)
  rw [Ideal.IsTwoSided.pow_succ, hm] at hmem
  simpa using hmem

end DartLean
