module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.ChainConditions.GoldieDimension

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is not finite uniform dimension on the left `<==>` has uniform dimension `∞` on the
left."*

**What there is to prove.** Under DaRT's own wording of `DIM_000006` — *"the maximum finite
number of uniform right ideals whose direct sum is an essential right ideal in `R`, or `∞` if no
such maximum exists"* — the rule is definitional, so the mathematical content is entirely in
pinning down what `= ∞` means. `udim R R` (`DartLean/Slop/ChainConditions/GoldieDimension.lean`) is the `ℕ∞`-valued
supremum of the lengths of independent families of nonzero left ideals, so `T_100033` is
`udim_eq_top_iff`. Two more readings of `∞` are proved equivalent to `¬ P_85.left R` below:

* `T_100033_forall_hasIndepChain` — *no maximum*: `R` contains independent families of nonzero
  left ideals of **every** finite length.
* `T_100033_no_essential_uniform_sum` — *no value*: there is no finite direct sum of uniform left
  ideals that is essential in `R` at all, so DaRT's defining phrase denotes nothing finite.
  (`hasFiniteUniformDimension_of_isUniformSum` and `exists_isUniformSum_isEssential`.)

`P_85.left R` is *definitionally* `HasFiniteUniformDimension R R`
(`DartLean/Slop/ChainConditions/UniformDimension.lean`), i.e. "no `ℕ`-indexed independent family of nonzero left
ideals".

**Stated as an equivalence (`variety: 1`).** **Sided on both ends** (`PROP_000085` is
`symmetric: false` and so is `DIM_000006`), hence `symmetric: false`: the right-handed rule is
this statement for `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_100033 : ¬ P_85.left R ↔ udim R R = ⊤ :=
  udim_eq_top_iff.symm

/-- `T_100033` with `udim R R = ⊤` unfolded: `R` has independent families of nonzero left ideals
of every finite length. -/
theorem T_100033_forall_hasIndepChain :
    ¬ P_85.left R ↔ ∀ n : ℕ, HasIndepChain n (⊤ : Submodule R R) := by
  refine ⟨fun h n => ?_, fun h => T_100033.mpr (udim_eq_top_of_forall_hasIndepChain h)⟩
  obtain ⟨f, h0, hi⟩ := not_not.mp h
  exact hasIndepChain_top_of_iSupIndep h0 hi n

/-- The same equivalence against DART's own literal wording of `DIM_000006` (*"the maximum finite
number of uniform right ideals whose direct sum is an essential right ideal in `R`, or `∞` if no
such maximum exists"*): `PROP_000085` fails exactly when **no** finite direct sum of uniform left
ideals is essential in `R`, so the quantity DART describes has no finite value. See `T_100033`. -/
theorem T_100033_no_essential_uniform_sum :
    ¬ P_85.left R ↔ ¬ ∃ (n : ℕ) (E : Submodule R R), IsUniformSum n E ∧ IsEssential E := by
  constructor
  · rintro h ⟨n, E, hE, hess⟩
    exact h (hasFiniteUniformDimension_of_isUniformSum hE hess)
  · intro h hfin
    exact h (exists_isUniformSum_isEssential hfin)

end DartLean
