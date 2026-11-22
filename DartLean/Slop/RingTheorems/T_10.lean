module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_86.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000010`: "ring is Noetherian on the right ===> ring is Goldie on the right".

Both `P_64` (Noetherian) and `P_86` (Goldie) are plain `RingProperty`s, so per this repo's
left-handed convention the rule is stated as `P_64.left R → P_86.left R`: a left Noetherian ring is
left Goldie. DART's right-handed sentence is the instantiation at `Rᵐᵒᵖ`.

`P_86.left R` is the conjunction of the two Goldie conditions, both on the left:

* **finite uniform dimension** (`P_85`): there is no `ℕ`-indexed family of nonzero left ideals whose
  sum is direct. In a Noetherian module an independent family has only finitely many nonzero
  members (`Submodule.finite_ne_bot_of_iSupIndep`), while `{n : ℕ | f n ≠ ⊥} = Set.univ` is
  infinite.
* **ACC on left annihilators**: `WellFoundedGT` on the sub-poset of left ideals of the form
  `leftAnnihilator X`. Noetherian gives `WellFoundedGT (Submodule R R)` outright, and
  `Subtype.wellFoundedGT` restricts it to any sub-poset — the annihilator condition is not even
  used. -/
@[dart_ring_theorem]
theorem T_10 : P_64.left R → P_86.left R := by
  dsimp [P_64, P_86, P_85]
  intro h
  have hN : IsNoetherian R R := h
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hne, hind⟩
    have hfin := Submodule.finite_ne_bot_of_iSupIndep hind
    rw [Set.eq_univ_of_forall (s := {i | f i ≠ ⊥}) hne] at hfin
    exact Set.infinite_univ hfin
  · infer_instance

end DartLean
