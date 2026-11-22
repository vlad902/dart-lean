module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_74.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left-handed half of `T_577`: a countable prime von Neumann regular ring is left
primitive.

This is the Fisher–Snider theorem; the proof lives in `DartLean/Slop/Radicals/PrimitiveRing.lean` as
`PrimitiveRing.isPrimitive_of_countable_of_prime_of_vonNeumannRegular`, together with the
reduction "maximal left ideal with zero core ⟹ left primitive" that `T_583` performs by hand. -/
theorem T_577_left [Nontrivial R] (h : P_149 R ∧ P_9 R ∧ P_14 R) : P_74.left R := by
  dsimp [P_149, P_9, P_14, P_74, RingProperty.left] at h ⊢
  obtain ⟨hcount, hprime, hreg⟩ := h
  exact PrimitiveRing.isPrimitive_of_countable_of_prime_of_vonNeumannRegular hprime hreg

/-- DART `LOG_000577`: *"ring is countable AND ring is prime AND ring is von Neumann regular
`===>` ring is primitive on the left and right."*

**Handedness.** `P_149` (countable), `P_9` (prime) and `P_14` (von Neumann regular) are all
`SymmetricRingProperty`s with side code `0`, so the hypothesis carries no sidedness. `P_74`
(primitive) is a plain `RingProperty` — left and right primitivity genuinely differ (Bergman) —
and DART's side code `1` ("on the left and right") is `P_74.left R ∧ P_74.right R`, exactly as in
`T_583`. Since all three hypotheses are symmetric, the right half is the left half applied to
`Rᵐᵒᵖ`, so only `T_577_left` carries mathematical content. (This matches the source, which also
concludes two-sided primitivity from left/right symmetric hypotheses.)

**Reference.** J. W. Fisher and R. L. Snider, *Prime von Neumann regular rings and primitive
group algebras*, Proc. Amer. Math. Soc. **44** (1974), 244–250: Theorem 1.1 with Corollary 1.3
on p. 245 — precisely DART's `CITE_000635`/`PUB_000347`. (Beware: the
*other* Fisher–Snider paper of 1974, *Von Neumann regularity of regular prime factor rings* (Proc. Amer. Math. Soc.), is about Kaplansky's
regularity conjecture and is **not** the reference for this rule.)

**Is countability load-bearing?** Yes — it is the whole point of the rule, which answers a
question of Kaplansky in the countable case. Domanov (*A prime but not primitive regular ring*,
Uspehi Mat. Nauk **32** (1977), 219–220) constructs a prime von Neumann regular ring that is not
primitive; by this theorem it is necessarily uncountable. So `P_149` cannot be dropped.

**Extra hypothesis: `[Nontrivial R]` (DART discrepancy).** As literally formalized the rule is
false for the zero ring: `P_9` is phrased elementwise (`∀ a b, (∀ r, a * r * b = 0) → a = 0 ∨
b = 0`), which the zero ring satisfies vacuously, and it is trivially countable and von Neumann
regular — yet it has no simple module whatsoever, so `P_74` fails. Under the usual ideal-theoretic
definition of a prime ring ("`0` is a prime ideal", prime ideals being proper) the zero ring is
not prime, so this is an artefact of the elementwise phrasing of `P_9`, not an error in DART. The
same `[Nontrivial R]` patch is used by `T_182`, `T_214` and `T_225`, which have the same `P_9`
hypothesis. -/
@[dart_ring_theorem]
theorem T_577 [Nontrivial R] : P_149 R ∧ P_9 R ∧ P_14 R → P_74.left R ∧ P_74.right R := by
  rintro ⟨h149, h9, h14⟩
  refine ⟨T_577_left ⟨h149, h9, h14⟩, ?_⟩
  exact T_577_left (R := Rᵐᵒᵖ)
    ⟨(P_149.symmetric_iff R).mp h149, (P_9.symmetric_iff R).mp h9, (P_14.symmetric_iff R).mp h14⟩

end DartLean
