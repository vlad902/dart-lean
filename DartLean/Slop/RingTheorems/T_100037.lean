module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

universe u

namespace DartLean

open MulOpposite

section

variable {R : Type u} [CommRing R]

/-! # `T_100037` — a commutative ring's two socles, and its two singular ideals, agree


**Only the *subset* half of the rule set is formalized here.** The other half — propagating a
sided *dimension* value across sides for a commutative ring — is two extra lines in DaRT's
`standardfacts.tmpl` (`ring_dim_deduced(V,3,Z) :- ring_deduced("has",0,1), ring_dim_deduced(V,2,Z).`
and its mirror), a change to the rule *compiler*, not a ring-theory fact; there is nothing to
prove in Lean and nothing to record as a `LOG.yaml` row.

**Why DaRT needs rows at all here.** `standardfacts.tmpl` already crosses sides automatically for
every sided *property* of a commutative ring (the four ground axioms marked `// commutativity`),
and `ring_mirror` generates the mirror of any `ring_deduced`/`module_deduced`/`ring_dim_deduced`
rule by rewriting its side *argument*. A subset's sidedness, though, lives in its *type number*
(`SUBSET_000005` "Right singular ideal" vs `SUBSET_000006` "Left singular ideal",
`SUBSET_000007` "Right socle" vs `SUBSET_000008` "Left socle"), which no regex over the side
field can see — which is why every sided subset rule DaRT already has is a hand-written pair
(`LOG_000487`/`488`, `489`/`490`, `549`/`550`). Hence four hand-written rows, all `symmetric: true`.

**Four rows, four `LOG*.yaml` files — a deliberate choice.** The `T_<n>/LOG.yaml` convention is
one file per DaRT rule row; making `LOG.yaml` a *list* of four records would break that
convention. So the canonical `LOG.yaml` holds row (a) and siblings `LOG_2.yaml`,
`LOG_3.yaml`, `LOG_4.yaml` hold rows (b), (c), (d), all in `T_100037/`:

| file | rule |
|------|------|
| `LOG.yaml`   | commutative ∧ Right socle `X` ⟹ Left socle `X`                     (7) → (8) |
| `LOG_2.yaml` | commutative ∧ Left socle `X` ⟹ Right socle `X`                     (8) → (7) |
| `LOG_3.yaml` | commutative ∧ Right singular ideal `X` ⟹ Left singular ideal `X`   (5) → (6) |
| `LOG_4.yaml` | commutative ∧ Left singular ideal `X` ⟹ Right singular ideal `X`   (6) → (5) |

All four are free-variable value rules in the value `X`, exactly the shape of DaRT's existing
`LOG_000545` (`ring_dim_deduced(X,3,6) :- ..., ring_dim_deduced(X,3,2)`), so they are statable in
DaRT's schema today with no engine change.

**Strengthening.** `T_100037` and `T_100037_3` state the two equations, the right socle (singular
ideal) seen in `R` as `op ⁻¹' _` being the left one, each covering both rows of its pair; `T_100037_socle` and
`T_100037_singularIdeal` are the same for a `CommRing`, as an equivalence in the value. **The
`LOG*.yaml` rows must nevertheless stay `variety: 0` and stay four.** `variety: 1` would make DaRT
build `logic_to_rulelist(concs, hyps)`, i.e. derive *each* hypothesis from the conclusion — letting
"has Left socle `X`" prove "ring is commutative", which is false. (Same trap noted in **T_100036**;
`LOG_000479` is safe with `variety: 1` only because both its hypotheses really do follow from its
conclusion.) So the honest DaRT encoding of the free `⟺` is the two `⟹` rows of each pair, which
is what T_100037 proposed.

**Generalization.** Commutativity is more than the proof needs: what is actually used is that
`RingEquiv.toOpposite` exists, i.e. that `R → Rᵐᵒᵖ`, `x ↦ op x` is a ring *isomorphism*. The
underlying transport lemmas in `DartLean/Slop/Socle/SubsetsOpposite.lean` (`mem_socle_congr`,
`mem_singularIdeal_congr`) are already stated for an arbitrary `φ : R ≃+* S`, so the same content
holds for any ring with an anti-automorphism (e.g. `R_170.revEquiv`) — but DaRT has no column for
"has an anti-automorphism", so the rule rows must stay commutative-hypothesised. Nothing weaker
than "the two sides are isomorphic as rings" can work: `RING_000020`, `RING_000038`,
`RING_000087`, `RING_000142`, `RING_000143` are exactly the rings whose two sides genuinely
disagree on a chiral invariant, and all five are noncommutative.

**Rule shape.** No rule in DaRT's base can conclude a socle or singular-ideal value from the
*other* side's, and the four rows do not subsume each other, since a subset-valued conclusion has
no contrapositive (negation is only defined for `ring_deduced` atoms). The rows treat the free
variable `X` as one opaque value symbol shared between hypothesis and conclusion.

**Side convention.** In this repo, DaRT's "on the right" is `Rᵐᵒᵖ`, so the *right*
socle of `R` is `socle Rᵐᵒᵖ` — a subset of `Rᵐᵒᵖ`, not of `R`. The value `X` therefore transfers
as `op '' X`, which is the only way a set-valued cell can cross sides in this formalization; DaRT
records both cells as subsets of the same printed `R`, and for a commutative ring the two readings
agree because `op` is then a ring isomorphism. -/

/-- **T_100037, rows (a) and (b).** In a commutative ring the recorded left socle and right socle are
the same set (transported along `op`). Reading `←`/`→` gives DaRT's two socle rows. -/
theorem T_100037_socle (s : Set R) :
    (Ring.socle R : Set R) = s ↔ (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = op '' s := by
  rw [coe_socle_op_eq (Ring.socle R : Set R) rfl, Set.image_eq_image op_injective]

/-- **T_100037, rows (c) and (d).** In a commutative ring the recorded left singular ideal and right
singular ideal are the same set (transported along `op`). -/
theorem T_100037_singularIdeal (s : Set R) :
    (singularIdeal R : Set R) = s ↔ (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) = op '' s := by
  rw [coe_singularIdeal_op_eq (singularIdeal R : Set R) rfl, Set.image_eq_image op_injective]

end

section

variable {R : Type u} [Ring R]

/-- **T_100037**, rows `LOG.yaml` and `LOG_2.yaml` (the two directions of one equation): in a
commutative ring (`PROP_000001`) the right socle, seen in `R`, is the left one. -/
@[dart_ring_theorem]
theorem T_100037 : P_1 R → op ⁻¹' (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.socle R := fun h1 =>
  let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
  Set.ext fun _ => op_mem_socle_op_iff

/-- **T_100037**, rows `LOG_3.yaml` and `LOG_4.yaml` (the two directions of one equation): in a
commutative ring (`PROP_000001`) the right singular ideal, seen in `R`, is the left one. -/
@[dart_ring_theorem]
theorem T_100037_3 : P_1 R → op ⁻¹' (singularIdeal Rᵐᵒᵖ : Set Rᵐᵒᵖ) = singularIdeal R :=
  fun h1 =>
    let _ : CommRing R := @IsMulCommutative.instCommRing R _ h1
    Set.ext fun _ => op_mem_singularIdeal_op_iff

end

end DartLean
