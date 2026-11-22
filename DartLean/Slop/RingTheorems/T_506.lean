module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_166.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000506`: *"ring is commutative AND ring is domain AND ring is local `===>`
ring is `h`-local domain."*

All four properties (`P_1`, `P_8`, `P_23`, `P_166`) are `SymmetricRingProperty`s and DART records
side code `0` throughout, so no sidedness is involved.

**Proof.** `P_166` unfolds (via `SymmetricRingProperty.ofCommRingProperty`) to
`∃ _ : IsMulCommutative R, IsDomain R ∧ IsHLocal R`. Commutativity is `P_1` and the domain half
is `P_8`, so only `IsHLocal R` has content, and for a local ring both of its clauses collapse
to the fact that there is exactly one maximal ideal:

* every ideal `I` with `⊥ ≠ I ≠ ⊤` is contained in only finitely many maximal ideals — the set
  of maximal ideals over `I` is a subset of the singleton `{maximalIdeal R}`
  (`IsLocalRing.eq_maximalIdeal`);
* every nonzero prime `P` lies below a *unique* maximal ideal — existence is
  `IsLocalRing.le_maximalIdeal` applied to `P.ne_top` (a prime ideal is proper), and uniqueness
  is again `IsLocalRing.eq_maximalIdeal`.

Note the hypotheses `I ≠ ⊥`, `P ≠ ⊥` are not used at all: a commutative local domain satisfies
the (stronger) unrestricted `h`-local conditions. `IsDomain` also gives `Nontrivial`, but
`IsLocalRing` already carries that.
-/
@[dart_ring_theorem]
theorem T_506 : P_1 R ∧ P_8 R ∧ P_23 R → P_166 R := by
  dsimp [P_1, P_8, P_23, P_166]
  rintro ⟨hcomm, hdom, hloc⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hdom, ?_, ?_⟩
  · intro I _ _
    refine Set.Finite.subset (Set.finite_singleton (IsLocalRing.maximalIdeal R)) ?_
    rintro m ⟨hm, -⟩
    exact IsLocalRing.eq_maximalIdeal hm
  · intro P hP _
    refine ⟨IsLocalRing.maximalIdeal R,
      ⟨IsLocalRing.maximalIdeal.isMaximal R, IsLocalRing.le_maximalIdeal hP.ne_top⟩, ?_⟩
    rintro m ⟨hm, -⟩
    exact IsLocalRing.eq_maximalIdeal hm

end DartLean
