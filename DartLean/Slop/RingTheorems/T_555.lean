module

public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_177.Def
public import DartLean.Slop.Socle.SemiArtinian

import TauCeti.RingTheory.Jacobson.MulOpposite
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

open MulOpposite

variable {R : Type u} [Ring R]

/-- DART `LOG_000555`: *"ring is semi-Artinian on the right `===>` ring is T-nilpotent radical on
the left."*

**Handedness (mixed sides).** The hypothesis `PROP_000177` carries DART side code `3`
("on the right") and the conclusion `PROP_000097` side code `2` ("on the left"). `.right :=
toPred Rᵐᵒᵖ` mechanically, so side `3` is `.right` directly and side `2` is `.left` directly (see
the corrected note in `T_417`'s docstring): the faithful transcription is `P_177.right R → P_97.left
R`, proved below as `T_555` from the mirror `T_555_mirror : P_177.left R → P_97.right R`.
`P_97`'s predicate is about products in *index* order `f 0 * f 1 * ⋯ * f n`, whereas the socle
argument produces the *reverse* products `g n * ⋯ * g 0`; `P_97.right R` (= `P_97.left Rᵐᵒᵖ`) is
precisely the reverse-order statement, which is why `T_555_mirror` is proved directly rather than
by a trivial `Rᵐᵒᵖ` substitution of `T_555`.

The mathematics is `exists_reverse_prod_eq_zero_of_semiArtinian`
(`DartLean/Slop/Socle/SemiArtinian.lean`); all that is left here is the `Rᵐᵒᵖ` transport. -/
theorem T_555_mirror : P_177.left R → P_97.right R := by
  dsimp [P_177, P_97, RingProperty.right]
  -- The content of the theorem, stated inside `R` with products in *reverse* index order.
  -- transport to `Rᵐᵒᵖ`: index-order products there are reverse-order products here
  intro hsa f hf
  obtain ⟨n, hn⟩ := exists_reverse_prod_eq_zero_of_semiArtinian hsa (fun i => unop (f i))
    (fun i => TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hf i))
  refine ⟨n, ?_⟩
  have hmap : (List.ofFn fun i : Fin (n + 1) => f i)
      = (List.ofFn fun i : Fin (n + 1) => unop (f i)).map op := by
    rw [List.map_ofFn]; rfl
  have key : ((List.ofFn fun i : Fin (n + 1) => unop (f i)).map op).prod
      = op ((List.ofFn fun i : Fin (n + 1) => unop (f i)).reverse.prod) := by
    rw [MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse]
  rw [hmap, key, hn, op_zero]

/-- DART `LOG_000555` transcribed literally: semi-Artinian **on the right** implies
T-nilpotent-radical **on the left**. -/
@[dart_ring_theorem]
theorem T_555 : P_177.right R → P_97.left R := fun h =>
  (RingProperty.left_iff_right_op R).mpr (T_555_mirror (R := Rᵐᵒᵖ) h)

end DartLean
