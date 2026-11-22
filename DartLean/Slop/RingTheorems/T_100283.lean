module

public import DartLean.Slop.Distributive.DistributiveUniform

@[expose] public section

universe u

namespace DartLean

/-! # `T_100283` — right distributive + ACC on principal right ideals ⟹ finite right uniform dimension

**Citation** (`T_100283/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 5.14 (5) (with Lemma 5.13 (1)).

**Statement vs entry.**  Same as the entry.  The proof works for every ring, so the left mirror
(`DistributiveUniform.P_85_left_of_P_88_left`) holds too and `LOG.yaml` records `symmetric: false` (the entry
said `symmetric: true`).

Proof: see `DartLean/Slop/Distributive/DistributiveUniform.lean` — the partial sums of nonzero elements of an
infinite independent family give a strictly monotone chain contradicting the chain condition. -/

variable {R : Type u} [Ring R]

/-- **T_100283**: `P_104.right ∧ P_88.right ⟹ P_85.right`. -/
@[dart_ring_theorem]
theorem T_100283 : P_104.right R ∧ P_88.right R → P_85.right R :=
  fun ⟨hd, hc⟩ => DistributiveUniform.P_85_left_of_P_88_left (R := Rᵐᵒᵖ) hd hc

end DartLean
