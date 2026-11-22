module

public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_128.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000413`: commutative + rad-nil ⟹ nil radical.

`P_128` ("rad-nil") states `J(R) = Nil(R)` as a set equality; `P_22` ("nil radical") is the single
inclusion `J(R) ⊆ Nil(R)`.  So this is the forward projection of the set equality; the
commutativity hypothesis is not needed beyond the one already bundled inside `P_128`. -/
@[dart_ring_theorem]
theorem T_413 : P_1 R ∧ P_128 R → P_22 R := by
  dsimp [P_1, P_128, P_22]
  rintro ⟨-, h⟩
  obtain ⟨hcomm, hset⟩ := h
  intro x hx
  simpa using (Set.ext_iff.mp hset x).mp hx

/-- The converse of `T_413`, which DaRT does **not** record: commutative + nil radical ⟹ rad-nil.

In a commutative ring `Nil(R) ⊆ J(R)` always holds (a nilpotent lies in every prime ideal, a
fortiori in every maximal ideal), so the single inclusion `P_22` upgrades for free to the set
equality `P_128`.  Since DaRT flags `PROP_000128` `commutative_only`, this means `PROP_000022` and
`PROP_000128` are *equivalent* on the entire domain where `PROP_000128` may be asked — see
`T_413_iff`. -/
theorem T_413_converse : P_1 R ∧ P_22 R → P_128 R := by
  dsimp [P_1, P_22, P_128]
  rintro ⟨hcomm, h⟩
  refine ⟨hcomm, ?_⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  ext x
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨h x, fun hx => ?_⟩
  have hmem : x ∈ Ring.jacobson R := by
    refine Ring.mem_jacobson_iff.mpr fun y => ?_
    obtain ⟨n, hn⟩ := hx
    have hn' : IsNilpotent (-(x * y)) := ⟨n, by rw [neg_pow, mul_pow, hn, zero_mul, mul_zero]⟩
    simpa [sub_neg_eq_add, add_comm] using hn'.isUnit_one_sub
  exact hmem

/-- `PROP_000022` and `PROP_000128` agree on commutative rings.  As `PROP_000128` is flagged
`commutative_only` in DaRT, the two properties are indistinguishable everywhere DaRT allows the
latter to be asked. -/
theorem T_413_iff (hcomm : P_1 R) : P_22 R ↔ P_128 R :=
  ⟨fun h => T_413_converse ⟨hcomm, h⟩, fun h => T_413 ⟨hcomm, h⟩⟩

end DartLean
