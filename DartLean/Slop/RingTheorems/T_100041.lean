module

public import DartLean.Slop.RingTheorems.T_585

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_100041`: `LOG_000585` without its Artinian conjunct
-/

/-- *"ring is commutative AND ring is subdirectly irreducible `===>` ring is simple socle on the
left and right."*

**What it strengthens.**  DART's `LOG_000585` reads *commutative ∧ subdirectly irreducible ∧
Artinian(left or right) ⟹ simple socle(left and right)*; the `PROP_000063` conjunct is never
used.  See `T_585` (`DartLean/Slop/RingTheorems/T_585.lean`) for the recorded rule, whose proof
discards that hypothesis with `rintro ⟨hcomm, hsdi, -⟩`.  This file records the Artinian-free rule
in DART's own rule shape; the mathematical core is
`isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible`, already in `T_585.lean`.

**Sidedness.**  `P_1` (commutative) and `P_178` (subdirectly irreducible) are
`SymmetricRingProperty`s with side code `0`; `P_98` (simple socle) carries side code `1` ("on the
left and right"), formalized as `P_98.left R ∧ P_98.right R`.  The right-hand conjunct comes from
the same core lemma applied to `Rᵐᵒᵖ`, which is again commutative and subdirectly irreducible
(`P_178.symmetric`) — exactly as in `T_585`.

**No strengthening left to take.**  The converse fails: `P_98.left ∧ P_98.right` does not give
`P_178` without a chain condition (a simple socle need not be *contained* in every nonzero ideal
unless the socle is essential — Lam's own equivalence below needs Artinian precisely for that
direction), and it plainly does not give commutativity either.

**Citation.**  T. Y. Lam, *Exercises in Classical Ring Theory*, 2nd ed., Problem Books in
Mathematics, Springer, 2003, **solution to Ex. 12.3D, p. 184**.
The exercise itself reads *"Let `R` be a commutative artinian ring.  Show that `R` is subdirectly
irreducible iff `soc(R)` is a minimal ideal"*, but Lam's printed solution proves the direction we
need **without using artinianness at all**: *"if `R` is subdirectly irreducible with little ideal
`L`, then `L` is the only minimal ideal of `R`.  Hence `soc(R) = L`, and it is minimal."*  That is
verbatim the argument in `isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible`, so
this rule follows from the source without materially reproving it.  ("Little ideal" is Lam's name
for the monolith; Lam, *A First Course in Noncommutative Rings*, §12, p. 192, (12.2) and the
paragraph after it, is where it is introduced and shown to be unique.)

**Why not DART's own citation for `LOG_000585`.**  `CITE_000679` → `PUB_000001` (Lam, *Lectures on
Modules and Rings*, "Remark end of p 419") is footnote 89 on that page: *"among commutative
**artinian** rings, the ones with simple socles are precisely the subdirectly irreducible ones."*
That remark carries the very hypothesis this rule drops, and it is an `⟺`, so it does not
establish the Artinian-free statement; reusing it here would cite a source needing an extra
hypothesis the rule does not have.  The same applies to **Ex. 12.3D** of Lam's *A First Course in
Noncommutative Rings*, §12, which is the exercise form of that same remark and carries `artinian`
too.  Hence the citation above, which is the one place the Artinian-free half is actually
argued. -/
@[dart_ring_theorem]
theorem T_100041 : P_1 R ∧ P_178 R → P_98.left R ∧ P_98.right R := by
  dsimp [P_1, P_178, P_98, RingProperty.left, RingProperty.right]
  rintro ⟨hcomm, hsdi⟩
  refine ⟨isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible hcomm hsdi,
    isSimpleModule_socle_of_isMulCommutative_of_subdirectlyIrreducible ?_ (P_178.symmetric hsdi)⟩
  have := hcomm
  infer_instance

end DartLean
